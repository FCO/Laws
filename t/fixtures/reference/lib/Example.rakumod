unit module Example;

sub double(Int:D $x --> Int:D) is export {
    $x + $x
}

sub sum-to(UInt:D $n --> Int:D) is export {
    $n == 0 ?? 0 !! $n + sum-to($n - 1)
}
