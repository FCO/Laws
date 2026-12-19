unit module Arith;
sub sq(Int:D $x --> Int:D) is export { $x * $x }
sub tri(UInt:D $n --> UInt:D) is export { $n == 0 ?? 0 !! $n + tri($n - 1) }
sub cube-sum(UInt:D $n --> Int:D) is export { $n == 0 ?? 0 !! $n * $n * $n + cube-sum($n - 1) }
sub sgn(Int:D $x --> Int:D) is export { $x > 0 ?? 1 !! $x < 0 ?? -1 !! 0 }
sub twice(Int:D $x --> Int:D) is export { $x + $x }
