unit module Series;

sub triangle(UInt:D $n --> UInt:D) is export {
    $n == 0 ?? 0 !! $n + triangle($n - 1)
}

sub odd-sum(UInt:D $n --> UInt:D) is export {
    # 1 + 3 + 5 + ... + (2n - 1)
    $n == 0 ?? 0 !! (2 * $n - 1) + odd-sum($n - 1)
}

sub pow2(UInt:D $n --> UInt:D) is export {
    $n == 0 ?? 1 !! 2 * pow2($n - 1)
}

sub count-down(Int:D $n --> UInt:D) is export {
    $n <= 0 ?? 0 !! 1 + count-down($n - 1)
}
