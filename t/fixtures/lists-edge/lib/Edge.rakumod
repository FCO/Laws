unit module Edge;
use Laws::Types;

subset IntList2 of List where { True };     # a look-alike: not the trusted type

sub first(IntList $xs --> Int:D) is export { $xs[0] }                       # fails on ()
sub fold-diff(IntList $xs --> Int:D) is export { $xs.reduce(-> $a, $b { $a - $b }) }   # dies below 2 elements
sub itemized-sum(IntList $xs --> Int:D) is export { [+] $xs }              # is $xs.elems: rejected
sub rev-seq(IntList $xs --> IntList) is export { $xs.reverse }             # returns a Seq: X::TypeCheck::Return
sub keep-seq(IntList $xs --> Int:D) is export { my $s = $xs.reverse; $s.elems }
sub mutate(IntList $xs --> Int:D) is export { $xs.push(1); 0 }
sub lazy-one(IntList $xs --> Int:D) is export { $xs.lazy.elems }
sub arr(Int:D @xs --> Int:D) is export { @xs.elems }
sub fake(IntList2 $xs --> Int:D) { $xs.elems }
sub use-fake(Int:D $n --> Int:D) is export { fake(($n,)) }
sub range-sum(Int:D $n --> Int:D) is export { (1..$n).sum }
sub same-size(IntList $xs, IntList $ys --> Bool:D) is export { $xs == $ys }
sub nested(IntList $xs --> Int:D) is export { ($xs, 1).elems }
sub safe-first(IntList $xs --> Int:D) is export { $xs.elems > 0 ?? $xs[0] !! 0 }
