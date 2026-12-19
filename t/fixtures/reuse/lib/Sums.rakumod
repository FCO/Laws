unit module Sums;
sub tri(UInt:D $n --> UInt:D) is export { $n == 0 ?? 0 !! $n + tri($n - 1) }
sub cubes(UInt:D $n --> Int:D) is export { $n == 0 ?? 0 !! $n * $n * $n + cubes($n - 1) }
