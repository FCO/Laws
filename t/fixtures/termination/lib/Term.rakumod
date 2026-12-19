unit module Term;
use Laws::Types;

sub ack(UInt:D $m, UInt:D $n --> UInt:D) is export {
    $m == 0 ?? $n + 1
        !! $n == 0 ?? ack($m - 1, 1)
        !! ack($m - 1, ack($m, $n - 1))
}

# counts down $b, then decrements $a and resets $b to a fixed 3
sub grid(UInt:D $a, UInt:D $b --> UInt:D) is export {
    $a == 0 ?? 0
        !! $b == 0 ?? 1 + grid($a - 1, 3)
        !! 1 + grid($a, $b - 1)
}

# lexicographic on (list length, counter)
sub drain(IntList $xs, UInt:D $k --> UInt:D) is export {
    $xs.elems == 0 ?? 0
        !! $k == 0 ?? drain($xs[1..*].List, 2)
        !! 1 + drain($xs, $k - 1)
}

# does not terminate for $a > 0: no measure exists
sub spin(UInt:D $a, UInt:D $b --> UInt:D) is export {
    $a == 0 ?? 0 !! spin($b, $a)
}
