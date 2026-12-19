unit module Buggy;

# Each routine below contains a deliberate bug.

sub midpoint(Int:D $a, Int:D $b --> Int:D) is export {
    $a + $b div 2                          # precedence bug: div binds tighter
}

sub ratio(Int:D $a, Int:D $b --> Int:D) is export {
    $a div $b                              # dies when $b == 0
}

sub max3(Int:D $a, Int:D $b, Int:D $c --> Int:D) is export {
    $a > $b ?? ($a > $c ?? $a !! $c) !! $b # forgets to compare $b with $c
}

sub to-natural(Int:D $x --> UInt:D) is export {
    $x - 1                                 # violates its own return type at $x = 0
}
