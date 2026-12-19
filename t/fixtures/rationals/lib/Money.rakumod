unit module Money;

# Exact rationals: FatRat (a Rat would silently become a Num on large
# denominators, so it is not modelled).

sub average(FatRat:D $a, FatRat:D $b --> FatRat:D) is export { ($a + $b) / 2 }

sub share(FatRat:D $total, Int:D $n where * > 0 --> FatRat:D) is export { $total / $n }

sub third(Int:D $x --> FatRat:D) is export { FatRat.new($x, 3) }

sub scale(FatRat:D $x, FatRat:D $k --> FatRat:D) is export { $x * $k }

sub ratio(FatRat:D $a, FatRat:D $b --> FatRat:D) is export { $a / $b }

sub whole(FatRat:D $x --> Int:D) is export { $x.floor }

sub halve-rat(Int:D $x --> Int:D) is export { ($x / 2).floor }
