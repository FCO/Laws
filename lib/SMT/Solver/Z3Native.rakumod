#| Z3 backend through NativeCall (libz3, Z3_eval_smtlib2_string).
#|
#| Same SMT-LIB text and response parsing as the process adapter; the
#| difference is the boundary.  What the process gives and this does not
#| (experiments/m9/NOTES.md §01): crash containment (a Z3 assertion failure
#| takes the verifier down with it) and a hard kill.  Time limits are the
#| solver's own soft limit plus Z3_interrupt from a timer thread after the
#| grace period; a query that ignores the interrupt cannot be stopped.
#| Opt-in (LAWS_BACKEND=z3-native or --backend=z3-native); the process
#| adapter stays the default and the route used for certificates.
use NativeCall;
use SExpression;
use SMT::LIB;
use SMT::Backend;
unit class SMT::Solver::Z3Native does SMT::Backend::Backend;

sub lib-path(--> Str) {
    %*ENV<LAWS_LIBZ3> // ('/opt/homebrew/lib/libz3.dylib', '/usr/local/lib/libz3.dylib', '/usr/lib/libz3.so',
                          '/usr/lib/x86_64-linux-gnu/libz3.so', '/usr/lib/aarch64-linux-gnu/libz3.so').first(*.IO.e) // 'z3'
}
constant LIB = lib-path();

sub Z3_get_full_version(--> Str) is native(LIB) {*}
sub Z3_mk_config(--> Pointer) is native(LIB) {*}
sub Z3_mk_context(Pointer --> Pointer) is native(LIB) {*}
sub Z3_del_config(Pointer) is native(LIB) {*}
sub Z3_del_context(Pointer) is native(LIB) {*}
sub Z3_eval_smtlib2_string(Pointer, Str --> Str) is native(LIB) {*}
sub Z3_set_error_handler(Pointer, Pointer) is native(LIB) {*}
sub Z3_interrupt(Pointer) is native(LIB) {*}

#| Is libz3 loadable here?
our sub available(--> Bool) is export { so (try Z3_get_full_version()) }

has Pointer $!ctx;
has Real $.grace = 2;
has Bool $!dead = False;
has Str $!dead-reason = '';
has Lock $!lock = Lock.new;
has Str $!version;

method start() {
    return if $!ctx;
    $!version = (try Z3_get_full_version()) // die SMT::Backend::SessionError.new(
        :detail("libz3 is not loadable ({LIB})"), :status(SMT::Backend::PROCESS-FAILURE));
    $!version .= subst(/'.0'$/, '') if $!version.comb('.') > 2;
    my $cfg = Z3_mk_config();
    $!ctx = Z3_mk_context($cfg);
    Z3_del_config($cfg);
    Z3_set_error_handler($!ctx, Pointer);   # errors are returned as text
    # responses parse like the process's: one reply per command
    Z3_eval_smtlib2_string($!ctx, '(set-option :print-success true)');
}

method alive(--> Bool) { $!ctx.defined && !$!dead }
method version(--> Str) { $!version // 'unknown' }
method identity(--> Str) { "z3 {self.version} (libz3 via NativeCall)" }

method capabilities(--> SMT::Backend::Capabilities) {
    SMT::Backend::Capabilities.new(
        :backend<z3-native>, :version(self.version),
        :theories(set <Core Ints Reals Arrays UF LIA NIA LRA NRA quantifiers datatypes bitvectors strings>),
        :incremental, :models, :unsat-cores, :!proofs, :timeouts)
}

method timeout-option(Int $ms --> SMT::LIB::Command) { SMT::LIB::SetOption.new(:option<timeout>, :value($ms)) }

method send(SMT::LIB::Command:D $cmd, Real :$timeout --> SMT::Backend::Reply) {
    $!lock.protect: {
        return SMT::Backend::Reply.new(:status(SMT::Backend::PROCESS-FAILURE), :detail("session discarded: $!dead-reason")) if $!dead;
        self.start;
        my $limit = $timeout.defined ?? $timeout + $!grace !! Inf;
        my $fired = False;
        my $ctx = $!ctx;
        my $timer = $limit == Inf ?? Nil !! Promise.in($limit).then({ $fired = True; Z3_interrupt($ctx) });
        my $out = Z3_eval_smtlib2_string($!ctx, $cmd.Str);
        if $fired {
            $!dead = True; $!dead-reason = "no response within {$limit}s";
            return SMT::Backend::Reply.new(:status(SMT::Backend::TIMEOUT), :detail("interrupted after {$limit}s; session discarded"));
        }
        my @nodes = (try parse-sexprs($out // '', :dialect(SMT::LIB::DIALECT))) // [];
        return SMT::Backend::Reply.new(:status(SMT::Backend::ERROR), :detail("unparsable reply: {($out // '').substr(0, 80)}")) unless @nodes;
        my $resp = SMT::LIB::parse-response(@nodes[0], $cmd.response-kind);
        given $resp.kind {
            when 'error'       { return SMT::Backend::Reply.new(:status(SMT::Backend::ERROR), :response($resp), :detail($resp.payload)) }
            when 'unsupported' { return SMT::Backend::Reply.new(:status(SMT::Backend::UNSUPPORTED), :response($resp), :detail("unsupported: {$cmd.Str}")) }
            when 'sat'         { return SMT::Backend::Reply.new(:status(SMT::Backend::SAT), :response($resp)) }
            when 'unsat'       { return SMT::Backend::Reply.new(:status(SMT::Backend::UNSAT), :response($resp)) }
            when 'unknown'     { return SMT::Backend::Reply.new(:status(SMT::Backend::UNKNOWN), :response($resp)) }
        }
        if $cmd.response-kind eq 'none' && $resp.kind ne 'success' {
            $!dead = True; $!dead-reason = 'protocol desynchronisation';
            return SMT::Backend::Reply.new(:status(SMT::Backend::ERROR), :response($resp), :detail('protocol desynchronisation; session discarded'));
        }
        SMT::Backend::Reply.new(:response($resp))
    }
}

method cancel() {
    Z3_interrupt($!ctx) if $!ctx;
    $!dead = True; $!dead-reason = 'cancelled';
}

method stop() {
    $!lock.protect: {
        if $!ctx { Z3_del_context($!ctx); $!ctx = Pointer }
        $!dead = True; $!dead-reason ||= 'stopped';
    }
}
