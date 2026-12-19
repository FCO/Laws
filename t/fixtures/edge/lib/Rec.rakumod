unit module Rec;
sub loop-forever(UInt:D $n --> Int:D) is export { loop-forever($n) }
sub neg-loop(Int:D $n --> Int:D) is export { $n == 0 ?? 0 !! neg-loop($n - 1) }
sub half(Int:D $a, Int:D $b --> Int:D) is export { $a div $b }
sub safe-half(Int:D $a, Int:D $b --> Int:D) is export { $b == 0 ?? 0 !! $a div $b }
sub to-uint(Int:D $a --> UInt:D) is export { $a }
sub add-zero(Int:D $x --> Int:D) is export { my $t = $x; $t + 0 }
sub meth(Int:D $x --> Int:D) is export { $x.is-prime ?? 1 !! 0 }
