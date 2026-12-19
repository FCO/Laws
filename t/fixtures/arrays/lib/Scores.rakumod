unit module Scores;
use Laws::Types;

sub total(IntArray $a --> Int:D) is export { $a.sum }
sub first-or(IntArray $a, Int:D $d --> Int:D) is export { $a.elems > 0 ?? $a[0] !! $d }
sub count-pass(IntArray $a, Int:D $min --> Int:D) is export {
    my $n = 0;
    for $a.List -> $x { $n++ if $x >= $min }
    $n
}
sub as-list(IntArray $a --> IntList) is export { $a.List }
sub bump(IntArray $a --> IntArray) is export { $a.push(1) }
sub set-first(IntArray $a --> Int:D) is export { $a[0] = 7; $a[0] }
