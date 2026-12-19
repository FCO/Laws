unit module Parity;

sub twice(Int:D $x --> Int:D) is export { $x + $x }
sub is-even(Int:D $x --> Bool:D) is export { $x %% 2 }

sub tri(UInt:D $n --> UInt:D) is export { $n == 0 ?? 0 !! $n + tri($n - 1) }
