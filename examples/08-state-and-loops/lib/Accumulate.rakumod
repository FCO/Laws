unit module Accumulate;
use Laws::Types;

# Level 8: local variables that are reassigned, and `for` loops that update
# one accumulator.  Both are given their exact Raku meaning (assignments
# become new bindings; a loop is a left fold over the list).

sub horner(Int:D $x --> Int:D) is export {
    # 3x^2 + 2x + 1, evaluated step by step
    my $acc = 3;
    $acc = $acc * $x + 2;
    $acc = $acc * $x + 1;
    $acc
}

sub sum-of(IntList $xs --> Int:D) is export {
    my $total = 0;
    for $xs.List -> $x { $total += $x }
    $total
}

sub count-even(IntList $xs --> Int:D) is export {
    my $n = 0;
    for $xs.List -> $x { $n++ if $x %% 2 }
    $n
}

sub all-small(IntList $xs, Int:D $limit --> Bool:D) is export {
    my $ok = True;
    for $xs.List -> $x { $ok = $ok && $x < $limit }
    $ok
}

sub sum-of-squares(IntList $xs --> Int:D) is export {
    my $s = 0;
    for $xs.List -> $x { $s += $x * $x }
    $s
}

sub running-max(IntList $xs --> Int:D) is export {
    my $m = 0;
    for $xs.List -> $x { $m = $x if $x > $m }
    $m
}
