unit module Mut;

sub poly(Int:D $x --> Int:D) is export {
    my $acc = $x;
    $acc *= $x;
    $acc += 2 * $x;
    $acc++;
    $acc
}

sub swap-diff(Int:D $a, Int:D $b --> Int:D) is export {
    my $x = $a;
    my $y = $b;
    my $t = $x;
    $x = $y;
    $y = $t;
    $x - $y
}

sub captured(Int:D $a --> Int:D) is export {
    my $k = $a;
    my $xs = (1, 2, 3).map({ $_ + $k }).List;
    $k = 0;
    $xs[0]
}

sub param(Int:D $a --> Int:D) is export {
    $a = 1;
    $a
}

sub count-down(Int:D $n --> Int:D) is export {
    my $i = $n;
    $i--;
    --$i;
    $i -= 3;
    $i
}

sub retype(Int:D $n --> Bool:D) is export {
    my $v = $n;
    $v = $v > 0;
    $v
}

sub bool-inc(Bool:D $b --> Bool:D) is export {
    my $v = $b;
    $v++;
    $v
}

sub short-assign(Int:D $n --> Int:D) is export {
    my $v = $n;
    $v ||= 5;
    $v
}

sub cube(Int:D $x --> Int:D) is export { $x ** 3 }
sub one(Int:D $x --> Int:D) is export { $x ** 0 }
sub pow-var(Int:D $x, Int:D $y where * >= 0 --> Int:D) is export { $x ** $y }
sub pow-neg(Int:D $x --> Int:D) is export { $x ** -1 }
