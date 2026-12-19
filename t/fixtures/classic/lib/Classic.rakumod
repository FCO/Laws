unit module Classic;
use Laws::Types;

# Nat:D (Laws::Types): the natural numbers, so recursion on $n - 1 stops.
sub tri(Nat:D $n --> Nat:D) is export { $n == 0 ?? 0 !! $n + tri($n - 1) }

sub pow2(Nat:D $n --> Nat:D) is export { $n == 0 ?? 1 !! 2 * pow2($n - 1) }
