unit module Loop;
use Laws::Types;

sub total(IntList $xs --> Int:D) is export {
    my $acc = 0;
    for $xs.List -> $x { $acc += $x }
    $acc
}

sub count-pos(IntList $xs --> Int:D) is export {
    my $n = 0;
    for $xs.List { $n += $_ > 0 ?? 1 !! 0 }
    $n
}

sub all-pos(IntList $xs --> Bool:D) is export {
    my $ok = True;
    for $xs.List -> $x { $ok = $ok && $x > 0 }
    $ok
}

sub item-loop(IntList $xs --> Int:D) is export {
    my $acc = 0;
    for $xs -> $x { $acc += 1 }
    $acc
}

sub buggy-total(IntList $xs --> Int:D) is export {
    my $acc = 0;
    for $xs.List -> $x { $acc += $x; $acc = $acc max 0 }
    $acc
}

sub count-above(IntList $xs, Int:D $t --> Int:D) is export {
    my $n = 0;
    for $xs.List -> $x { $n += 1 if $x > $t }
    $n
}

sub count-above2(IntList $xs, Int:D $t --> Int:D) is export {
    my $n = 0;
    for $xs.List -> $x { $n = $x > $t ?? $n + 1 !! $n }
    $n
}

sub hyper-sum(IntList $xs --> Int:D) is export {
    my $acc = 0;
    hyper for $xs.List -> $x { $acc += $x }
    $acc
}

sub clamp-all(IntList $xs --> Int:D) is export {
    my $m = 0;
    for $xs.List -> $x { $m = $x unless $x <= $m }
    $m
}

sub modified-result(Int:D $x --> Int:D) is export {
    $x + 1 if $x > 0
}
