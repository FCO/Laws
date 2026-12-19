unit module Shapes;

sub sq(Int:D $x --> Int:D) is export { $x * $x }
sub cube(Int:D $x --> Int:D) is export { $x * $x * $x }
sub tri(UInt:D $n --> UInt:D) is export { $n == 0 ?? 0 !! $n + tri($n - 1) }
sub sum-cubes(UInt:D $n --> UInt:D) is export { $n == 0 ?? 0 !! cube($n) + sum-cubes($n - 1) }
