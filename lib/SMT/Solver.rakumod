#| User-facing persistent solver session.
use SExpression;
use SMT::LIB;
use SMT::Backend;
use SMT::Solver::Z3;
use SMT::Solver::CVC5;
use SMT::Solver::Z3Native;
unit class SMT::Solver;

class NoModelError is Exception {
    has Str $.detail is required;
    method message() { "No model available: $!detail" }
}

class CommandError is Exception {
    has Str $.command is required;
    has SMT::Backend::Reply $.reply is required;
    method message() { "Solver rejected {$!command}: {$!reply.status // 'error'} {$!reply.detail}" }
}

#| Details of the most recent check.
class CheckOutcome {
    has SMT::Backend::Status $.status is required;
    has Str  $.reason = '';      #= reason-unknown or failure detail
    has Duration $.elapsed;
}

has SMT::Backend::Backend $.backend is required;
has Real $.timeout;            #= default per-check timeout (seconds)
has SMT::LIB::Context $.context = SMT::LIB::Context.new;
has CheckOutcome $.last-check;
has Lock::Async $!lock = Lock::Async.new;  # serialises use of the session
has Int $!fresh = 0;

method new(Str :$backend = 'z3', Real :$timeout, *%opts) {
    my $b = do given $backend {
        when 'z3' { SMT::Solver::Z3.new(|%opts) }
        when 'cvc5' { SMT::Solver::CVC5.new(|%opts) }
        when 'z3-native' { SMT::Solver::Z3Native.new(|%opts) }
        default { die SMT::Backend::SessionError.new(:detail("unknown backend '$backend'"), :status(SMT::Backend::UNSUPPORTED)) }
    };
    $b.start;
    self.bless(:backend($b), :$timeout)
}

method capabilities() { $!backend.capabilities }
method identity(--> Str) { $!backend.identity }
method alive(--> Bool) { $!backend.alive }
method stderr(--> Str) { $!backend.stderr }

#| Send a command, updating the local symbol context only on success.
method command(SMT::LIB::Command:D $c, Real :$timeout) {
    $!lock.protect: { self!send($c, :$timeout) }
}

method !send(SMT::LIB::Command:D $c, Real :$timeout) {
    # validate against the local context first (sort errors before submission)
    my $snapshot = $!context;
    my $r = $!backend.send($c, :$timeout);
    if $c.response-kind eq 'check-sat' { return $r }
    unless $r.ok && (!$r.response || $r.response.kind ne 'error') {
        die CommandError.new(:command($c.Str), :reply($r));
    }
    $!context.apply($c);
    $r
}

#| Return the session to a fresh state: all assertions, declarations and
#| options are discarded (SMT-LIB `reset`), then `print-success` and the
#| given options are re-applied.  Z3's behaviour on hard queries depends on
#| what it has seen before, even across push/pop; resetting makes the
#| outcome of the next query independent of earlier ones.
method reset(*%options) {
    $!lock.protect: {
        self!send(SMT::LIB::Reset.new);
        self!send(SMT::LIB::SetOption.new(:option<print-success>, :value(True)));
        self!send(SMT::LIB::SetOption.new(:option(.key), :value(.value))) for %options.sort(*.key);
        $!last-check = Nil;
    }
    self
}

# -------------------------------------------------------- declarations ----

method declare(Str:D $name, SMT::LIB::Sort:D $sort --> SMT::LIB::Var) {
    self.command(SMT::LIB::DeclareConst.new(:$name, :$sort));
    SMT::LIB::Var.new(:$name, :$sort)
}
method int(Str:D $name)  { self.declare($name, SMT::LIB::IntSort) }
method bool(Str:D $name) { self.declare($name, SMT::LIB::BoolSort) }
method real(Str:D $name) { self.declare($name, SMT::LIB::RealSort) }

#| Declare an uninterpreted function; returns a callable that builds
#| sort-checked applications.
method fun(Str:D $name, @args, SMT::LIB::Sort:D $result) {
    my $sig = SMT::LIB::FunSig.new(:$name, :args(@args), :$result);
    self.command(SMT::LIB::DeclareFun.new(:$sig));
    -> *@a { SMT::LIB::smt-call($sig, |@a) }
}

#| A fresh, unused constant name.
method fresh-name(Str $prefix = 'k' --> Str) {
    loop {
        my $n = "{$prefix}!{++$!fresh}";
        return $n unless $!context.lookup-const($n) || $!context.lookup-fun($n);
    }
}

# ------------------------------------------------------------ assertions ----

method assert(SMT::LIB::Term:D $t) {
    self.command(SMT::LIB::Assert.new(:term($t)));
    self
}

method check(Real :$timeout = $!timeout, :@assuming --> SMT::Backend::Status) {
    $!lock.protect: {
        my $start = now;
        my $r;
        if $timeout.defined {
            self!send($!backend.^can('timeout-option') ?? $!backend.timeout-option(($timeout * 1000).Int max 1)
                                                        !! SMT::LIB::SetOption.new(:option<timeout>, :value(($timeout * 1000).Int max 1)));
        }
        my $cmd = @assuming ?? SMT::LIB::CheckSatAssuming.new(:assumptions(@assuming)) !! SMT::LIB::CheckSat.new;
        $r = $!backend.send($cmd, :$timeout);
        my $status = $r.status // SMT::Backend::ERROR;
        my $reason = $r.detail;
        if $status ~~ SMT::Backend::UNKNOWN {
            my $ri = try $!backend.send(SMT::LIB::GetInfo.new(:key<reason-unknown>), :timeout(5));
            if $ri && $ri.response && $ri.response.payload ~~ SExpression::List {
                my $v = $ri.response.payload.items[1];
                $reason = $v ~~ SExpression::String ?? $v.value !! $v.gist;
            }
            # a soft timeout is reported as TIMEOUT, never as a result
            $status = SMT::Backend::TIMEOUT if $reason ~~ /timeout|canceled|cancelled|resource/;
        }
        $!last-check = CheckOutcome.new(:$status, :$reason, :elapsed(now - $start));
        $status
    }
}

#| Model of the last check; only valid when it was SAT.
method model(--> SMT::LIB::Model) {
    die NoModelError.new(:detail("no check has been made")) without $!last-check;
    die NoModelError.new(:detail("last check was {$!last-check.status}, not SAT")) unless $!last-check.status ~~ SMT::Backend::SAT;
    my $r = self.command(SMT::LIB::GetModel.new, :timeout(30));
    $r.response.payload
}

#| Values of terms in the current model.
method values(*@terms) {
    die NoModelError.new(:detail("last check was not SAT")) unless $!last-check && $!last-check.status ~~ SMT::Backend::SAT;
    my $r = self.command(SMT::LIB::GetValue.new(:terms(@terms.map(&SMT::LIB::lift))), :timeout(30));
    # re-read the values against the session's declarations, so that values
    # of declared datatypes (constructor terms) become typed terms
    with $r.response.raw { return SMT::LIB::parse-response($_, 'values', $!context).payload }
    $r.response.payload
}

# ----------------------------------------------------------------- scopes ----

method push(Int $n = 1) { self.command(SMT::LIB::Push.new(:$n)); self }
method pop(Int $n = 1)  { self.command(SMT::LIB::Pop.new(:$n)); self }
method depth(--> Int) { $!context.depth }

#| Run &block inside push/pop.  The scope is restored even if the block
#| throws.  If the session died meanwhile the pop is skipped (the session is
#| discarded anyway) and the original exception propagates.
method scope(&block) {
    my $depth = self.depth;
    self.push;
    LEAVE {
        if $!backend.alive && self.depth > $depth {
            self.pop(self.depth - $depth);
        }
    }
    block(self)
}

# ------------------------------------------------------------------ eval ----

#| Execute a script (from the smt DSL or parse-script); returns the list of
#| replies.  check-sat results are reported as statuses, models as Models.
method eval(SMT::LIB::Script:D $script) {
    my @out;
    for $script.commands -> $c {
        given $c {
            when SMT::LIB::CheckSat { @out.push: self.check }
            when SMT::LIB::GetModel { @out.push: self.model }
            default {
                my $r = self.command($c);
                @out.push: $r.response && $r.response.kind ne 'success' ?? $r.response.payload !! Nil;
            }
        }
    }
    @out.grep(*.defined).List
}

method cancel() { $!backend.cancel }
method close() { $!backend.stop }
