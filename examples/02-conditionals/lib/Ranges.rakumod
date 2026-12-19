unit module Ranges;

sub clamp(Int:D $x, Int:D $lo, Int:D $hi where $lo <= * --> Int:D) is export {
    $x < $lo ?? $lo !! $x > $hi ?? $hi !! $x
}

sub sign(Int:D $x --> Int:D) is export {
    $x > 0 ?? 1 !! $x < 0 ?? -1 !! 0
}

sub distance(Int:D $a, Int:D $b --> UInt:D) is export {
    abs($a - $b)
}

sub safe-div(Int:D $a, Int:D $b --> Int:D) is export {
    $b == 0 ?? 0 !! $a div $b
}
