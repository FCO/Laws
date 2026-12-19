#| cvc5 backend over SMT-LIB 2.6 using a persistent process.
#|
#| Differences from Z3 handled here (experiments/m8):
#| * `--interactive` keeps the process alive after an `(error ...)` reply;
#| * the per-query time limit is `:tlimit-per` (`:timeout` is unsupported);
#| * `(reset)` also resets `print-success`, so it is written without
#|   waiting for an answer (the session re-enables print-success next);
#| * options must precede `set-logic`; `(set-logic ALL)` is sent before the
#|   first other command after a start or reset.
use SMT::LIB;
use SMT::Backend;
use SMT::Solver::Process;
unit class SMT::Solver::CVC5 does SMT::Solver::Process;

has Bool $!logic-set = False;

method argv(--> List) { ('--lang=smt2', '--incremental', '--interactive', '--produce-models') }
method default-path(--> Str) { %*ENV<LAWS_CVC5> // 'cvc5' }
method solver-name(--> Str) { 'cvc5' }

method identity(--> Str) { "cvc5 {self.version}" }

method capabilities(--> SMT::Backend::Capabilities) {
    SMT::Backend::Capabilities.new(
        :backend<cvc5>, :version(self.version),
        :theories(set <Core Ints Reals Arrays UF LIA NIA LRA NRA quantifiers datatypes bitvectors strings>),
        :incremental, :models, :unsat-cores, :proofs, :proof-format<cpc>, :timeouts)
}

method timeout-option(Int $ms --> SMT::LIB::Command) { SMT::LIB::SetOption.new(:option<tlimit-per>, :value($ms)) }

method send(SMT::LIB::Command:D $cmd, Real :$timeout --> SMT::Backend::Reply) {
    if $cmd ~~ SMT::LIB::Reset {
        $!logic-set = False;
        return self.write-only($cmd.Str);
    }
    if $cmd ~~ SMT::LIB::SetLogic { $!logic-set = True }
    elsif !$!logic-set && $cmd !~~ SMT::LIB::SetOption | SMT::LIB::GetInfo | SMT::LIB::SetInfo {
        my $r = self.SMT::Solver::Process::send(SMT::LIB::SetLogic.new(:logic<ALL>), :timeout(10));
        return $r unless $r.ok && $r.response && $r.response.kind eq 'success';
        $!logic-set = True;
    }
    self.SMT::Solver::Process::send($cmd, :$timeout)
}
