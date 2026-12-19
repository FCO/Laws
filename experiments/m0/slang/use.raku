use lib '.';
use TestSlang;
my Int $minimum = 10;
say smt {
    (declare-const x Int)
    (assert (>= x {$minimum + 1}))
    (check-sat)
};
say "ordinary code still works: ", 1 + 2;
