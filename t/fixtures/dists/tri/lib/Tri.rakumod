unit module Tri;
sub tri(UInt:D $n --> UInt:D) is export { $n == 0 ?? 0 !! $n + tri($n - 1) }
