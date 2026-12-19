#| SMT: a reusable SMT library for Raku (independent of Laws).
#|
#|   use SMT;
#|   my $solver = SMT::Solver.new(:backend<z3>);
#|   my $x = $solver.int('x');
#|   $solver.assert: $x + 1 > 3;
#|   say $solver.check;      # SAT
#|
#| Importing SMT lexically installs operator candidates for symbolic terms
#| (they never apply to ordinary Raku values) and the C<smt { ... }> SMT-LIB
#| DSL.
use experimental :rakuast;
use nqp;
use SExpression;
use SMT::LIB;
use SMT::Backend;
use SMT::Solver;
module SMT {

my constant Term = SMT::LIB::Term;

# Re-export the solver status values.  (Symbols returned from sub EXPORT are
# not treated as terms by the parser, so they are exported as constants.)
constant Status is export = SMT::Backend::Status;
constant SAT is export = SMT::Backend::SAT;
constant UNSAT is export = SMT::Backend::UNSAT;
constant UNKNOWN is export = SMT::Backend::UNKNOWN;
constant TIMEOUT is export = SMT::Backend::TIMEOUT;
constant CANCELLED is export = SMT::Backend::CANCELLED;
constant UNSUPPORTED is export = SMT::Backend::UNSUPPORTED;
constant ERROR is export = SMT::Backend::ERROR;
constant PROCESS-FAILURE is export = SMT::Backend::PROCESS-FAILURE;
my sub L($v) { SMT::LIB::lift($v) }

# Arithmetic (SMT-LIB semantics: div/mod are Euclidean, as in SMT-LIB Ints).
multi sub infix:<+>(Term:D $a, Term:D $b) is export { smt-app('+', $a, $b) }
multi sub infix:<+>(Term:D $a, Real:D $b) is export { smt-app('+', $a, L($b)) }
multi sub infix:<+>(Real:D $a, Term:D $b) is export { smt-app('+', L($a), $b) }
multi sub infix:<->(Term:D $a, Term:D $b) is export { smt-app('-', $a, $b) }
multi sub infix:<->(Term:D $a, Real:D $b) is export { smt-app('-', $a, L($b)) }
multi sub infix:<->(Real:D $a, Term:D $b) is export { smt-app('-', L($a), $b) }
multi sub infix:<*>(Term:D $a, Term:D $b) is export { smt-app('*', $a, $b) }
multi sub infix:<*>(Term:D $a, Real:D $b) is export { smt-app('*', $a, L($b)) }
multi sub infix:<*>(Real:D $a, Term:D $b) is export { smt-app('*', L($a), $b) }
multi sub infix:<div>(Term:D $a, Term:D $b) is export { smt-app('div', $a, $b) }
multi sub infix:<div>(Term:D $a, Int:D $b)  is export { smt-app('div', $a, L($b)) }
multi sub infix:<div>(Int:D $a, Term:D $b)  is export { smt-app('div', L($a), $b) }
multi sub infix:<mod>(Term:D $a, Term:D $b) is export { smt-app('mod', $a, $b) }
multi sub infix:<mod>(Term:D $a, Int:D $b)  is export { smt-app('mod', $a, L($b)) }
multi sub infix:<mod>(Int:D $a, Term:D $b)  is export { smt-app('mod', L($a), $b) }
multi sub infix:</>(Term:D $a, Term:D $b) is export { smt-app('/', $a, $b) }
multi sub infix:</>(Term:D $a, Real:D $b) is export { smt-app('/', $a, L($b.Rat)) }
multi sub infix:</>(Real:D $a, Term:D $b) is export { smt-app('/', L($a.Rat), $b) }
multi sub prefix:<->(Term:D $a) is export { smt-app('-', $a) }
multi sub abs(Term:D $a) is export { smt-app('abs', $a) }

# Comparisons build Bool-sorted terms.
multi sub infix:<==>(Term:D $a, Term:D $b) is export { smt-app('=', $a, $b) }
multi sub infix:<==>(Term:D $a, Real:D $b) is export { smt-app('=', $a, L($b)) }
multi sub infix:<==>(Real:D $a, Term:D $b) is export { smt-app('=', L($a), $b) }
multi sub infix:<!=>(Term:D $a, Term:D $b) is export { smt-app('distinct', $a, $b) }
multi sub infix:<!=>(Term:D $a, Real:D $b) is export { smt-app('distinct', $a, L($b)) }
multi sub infix:<!=>(Real:D $a, Term:D $b) is export { smt-app('distinct', L($a), $b) }
multi sub infix:«<»(Term:D $a, Term:D $b) is export { smt-app('<', $a, $b) }
multi sub infix:«<»(Term:D $a, Real:D $b) is export { smt-app('<', $a, L($b)) }
multi sub infix:«<»(Real:D $a, Term:D $b) is export { smt-app('<', L($a), $b) }
multi sub infix:«<=»(Term:D $a, Term:D $b) is export { smt-app('<=', $a, $b) }
multi sub infix:«<=»(Term:D $a, Real:D $b) is export { smt-app('<=', $a, L($b)) }
multi sub infix:«<=»(Real:D $a, Term:D $b) is export { smt-app('<=', L($a), $b) }
multi sub infix:«>»(Term:D $a, Term:D $b) is export { smt-app('>', $a, $b) }
multi sub infix:«>»(Term:D $a, Real:D $b) is export { smt-app('>', $a, L($b)) }
multi sub infix:«>»(Real:D $a, Term:D $b) is export { smt-app('>', L($a), $b) }
multi sub infix:«>=»(Term:D $a, Term:D $b) is export { smt-app('>=', $a, $b) }
multi sub infix:«>=»(Term:D $a, Real:D $b) is export { smt-app('>=', $a, L($b)) }
multi sub infix:«>=»(Real:D $a, Term:D $b) is export { smt-app('>=', L($a), $b) }

# Boolean connectives.  && / || cannot be overloaded in Raku (they are
# short-circuiting and call .Bool, which symbolic terms refuse), so SMT
# provides functions here and the operators ¬ ∧ ∨ ⇒ in SMT::Connectives.
multi sub prefix:<!>(Term:D $a) is export { smt-app('not', $a) }
sub smt-and(*@t) is export { @t == 1 ?? @t[0] !! smt-app('and', |@t) }
sub smt-or(*@t)  is export { @t == 1 ?? @t[0] !! smt-app('or', |@t) }
sub smt-not(Term:D $t) is export { smt-app('not', $t) }
sub smt-implies(Term:D $a, Term:D $b) is export { smt-app('=>', $a, $b) }
sub smt-ite(Term:D $c, $a, $b) is export { smt-app('ite', $c, L($a), L($b)) }
sub smt-distinct(*@t) is export { smt-app('distinct', |@t.map(&L)) }
sub smt-int(Str:D $name) is export { SMT::LIB::Var.new(:$name, :sort(SMT::LIB::IntSort)) }
sub smt-bool(Str:D $name) is export { SMT::LIB::Var.new(:$name, :sort(SMT::LIB::BoolSort)) }

# ------------------------------------------------------------- smt DSL ----

#| Runtime half of the smt { ... } DSL: parse the template structurally and
#| splice interpolated values in as terms.  Values are converted with
#| SMT::LIB::lift, so a Str becomes a string literal and can never inject a
#| command; symbolic Terms are inserted as terms.
sub smt-template(Str:D $template, *@values --> SMT::LIB::Script) is export {
    my &splice = -> Str $name {
        my $i = $name.substr('?interp-'.chars).Int;
        die SMT::LIB::SyntaxError.new(:detail("bad interpolation index $i")) unless 0 <= $i < @values;
        L(@values[$i])
    };
    SMT::LIB::parse-script($template, :&splice)
}

our role DSL-Grammar {
    token term:sym<smt> {
        <sym> <.ws> '{'
        [
        | $<smt-text>=[ <-[{}";|]>+ ]
        | $<smt-text>=[ '"' [ <-["]> | '""' ]* '"' ]
        | $<smt-text>=[ '|' <-[|]>* '|' ]
        | $<smt-text>=[ ';' \N* ]
        | '{' <.ws> <EXPR> <.ws> '}'
        ]*
        '}'
    }
}

our role DSL-Actions {
    # In the RakuAST frontend actions receive the NQP match object.
    method term:sym<smt>(Mu $/) {
        my $h := $/.hash;
        my @caps;
        for <smt-text EXPR> -> $k {
            my $v := nqp::atkey($h, $k);
            next if nqp::isnull($v);
            if nqp::islist($v) { for nqp::hllize($v) -> $c { @caps.push: $k => $c } }
            else { @caps.push: $k => $v }
        }
        my $buf = '';
        my @exprs;
        for @caps.sort(*.value.from) -> $c {
            if $c.key eq 'smt-text' {
                my $t = $c.value.Str;
                $buf ~= $t.starts-with(';') ?? "\n" !! $t;   # drop comments
            }
            else {
                $buf ~= " ?interp-{@exprs.elems} ";
                @exprs.push($c.value.ast);
            }
        }
        $/.make: RakuAST::Call::Name.new(
            name => RakuAST::Name.from-identifier('smt-template'),
            args => RakuAST::ArgList.new(RakuAST::StrLiteral.new($buf), |@exprs));
    }
}

}

sub EXPORT() {
    $*LANG.define_slang('MAIN',
        $*LANG.slang_grammar('MAIN').^mixin(SMT::DSL-Grammar),
        $*LANG.actions.^mixin(SMT::DSL-Actions));
    Map.new
}
