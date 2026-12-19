unit module Float;

sub mid(Num:D $a, Num:D $b --> Num:D) is export { ($a + $b) / 2e0 }
sub clamp01(Num:D $x --> Num:D) is export { $x < 0e0 ?? 0e0 !! $x > 1e0 ?? 1e0 !! $x }
sub hypot2(Num:D $x, Num:D $y --> Num:D) is export { $x * $x + $y * $y }
sub scale(Num:D $x, Int:D $k --> Num:D) is export { $x * $k }
sub inverse(Num:D $x --> Num:D) is export { 1e0 / $x }
