unit module Opt;
sub or-zero(Int $x --> Int:D) is export { $x // 0 }
sub inc-def(Int $x --> Int:D) is export { $x.defined ?? $x + 1 !! 0 }
sub bad-inc(Int $x --> Int:D) is export { $x + 1 }
sub is-undef(Int:U $x --> Bool:D) is export { !$x.defined }
sub twice(Int $x --> Int:D) is export { or-zero($x) * 2 }
sub pass-def(Int:D $y --> Int:D) is export { or-zero($y) }
sub num-or(Num $x --> Num:D) is export { $x // 1e0 }
sub plain-ret(Int:D $x --> Int) is export { $x + 1 }
sub what(Int $x --> Bool:D) is export { $x.WHAT === Int }
sub with-it(Int $x --> Int:D) is export { with $x { $_ } else { 0 } }
sub str-any(Str $s --> Str:D) is export { $s // '' }
sub ret-u(Int:D $x --> Int:U) is export { $x }
sub sign(Int:D $x --> Int:D) is export { if $x > 0 { 1 } elsif $x < 0 { -1 } else { 0 } }
sub or-default(Int $x, Int:D $d --> Int:D) is export { with $x { $_ } else { $d } }
sub no-default(Int $x --> Int:D) is export { without $x { 0 } }
sub succ-or-zero(Int $x --> Int:D) is export { with $x { return $_ + 1 } else { 0 } }
sub no-else(Int:D $x --> Int:D) is export { if $x > 0 { 1 } }
sub pointy(Int $x --> Int:D) is export { with $x -> $v { $v } else { 0 } }
sub clamp(Int:D $x, Int:D $lo, Int:D $hi --> Int:D) is export {
    my $r = $x;
    if $r < $lo { $r = $lo } elsif $r > $hi { $r = $hi }
    $r
}
sub swap-order(Int:D $a, Int:D $b --> Int:D) is export {
    my $x = $a; my $y = $b;
    if $x > $y { my $t = 0; $x = $y }
    $x
}
sub abs-steps(Int:D $x --> Int:D) is export {
    my $r = $x;
    my $n = 0;
    unless $r >= 0 { $r = -$r; $n++ }
    if $n == 1 { if $r > 100 { $r = 100 } else { $r += 0 } }
    $r
}
sub reorder(Int:D $a, Int:D $b --> Int:D) is export {
    my $x = $a;
    my $y = $b;
    if $x > $y { $x = $b; $y = $a }
    $y - $x
}
sub branch-safe-div(Int:D $a, Int:D $b --> Int:D) is export {
    my $q = 0;
    if $b != 0 { $q = $a div $b }
    $q
}
sub closure-sees(Int:D $x --> Int:D) is export {
    my $r = 0;
    if $x > 0 { $r = 1 }
    (1, 2).map({ $_ + $r }).sum
}
