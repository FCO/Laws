#| Unicode connectives for symbolic SMT terms: ¬ ∧ ∨ ⇒.
#|
#| Kept separate from SMT because importing new operator symbols derives a
#| new grammar, which discards a slang installed earlier.  Load it *before*
#| SMT if you also use the smt { ... } DSL:
#|
#|   use SMT::Connectives;
#|   use SMT;
use SMT::LIB;
unit module SMT::Connectives;

sub prefix:<¬>(SMT::LIB::Term:D $a) is export is equiv(&prefix:<!>) { smt-app('not', $a) }
sub infix:<∧>(SMT::LIB::Term:D $a, SMT::LIB::Term:D $b) is export is equiv(&infix:<&&>) { smt-app('and', $a, $b) }
sub infix:<∨>(SMT::LIB::Term:D $a, SMT::LIB::Term:D $b) is export is equiv(&infix:<||>) { smt-app('or', $a, $b) }
sub infix:<⇒>(SMT::LIB::Term:D $a, SMT::LIB::Term:D $b) is export is looser(&infix:<||>) { smt-app('=>', $a, $b) }
