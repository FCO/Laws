#| Z3 backend over SMT-LIB 2.6 using a persistent process.
use SMT::LIB;
use SMT::Backend;
use SMT::Solver::Process;
unit class SMT::Solver::Z3 does SMT::Solver::Process;

method argv(--> List) { ('-in', '-smt2') }
method default-path(--> Str) { %*ENV<LAWS_Z3> // 'z3' }
method solver-name(--> Str) { 'z3' }

method identity(--> Str) { "z3 {self.version}" }

method capabilities(--> SMT::Backend::Capabilities) {
    SMT::Backend::Capabilities.new(
        :backend<z3>, :version(self.version),
        :theories(set <Core Ints Reals Arrays UF LIA NIA LRA NRA quantifiers datatypes bitvectors strings>),
        :incremental, :models, :unsat-cores, :proofs, :proof-format<z3-native>, :timeouts)
}

#| The per-check time limit option.
method timeout-option(Int $ms --> SMT::LIB::Command) { SMT::LIB::SetOption.new(:option<timeout>, :value($ms)) }
