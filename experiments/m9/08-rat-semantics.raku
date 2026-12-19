#| M9: can Raku's Rat be modelled as exact rationals (SMT Real)?
my $x = 1/3;
say "1/3 is {$x.^name}, exact: {(1/3 + 1/3 + 1/3) == 1}";
# denominators above 64 bits degrade a Rat to a Num (by default)
my $r = 1/2**63;
my $s = $r * (1/3);
say "1/2**63 * 1/3 is {$s.^name}";                   # Num, not Rat
say "so (a*b)/b == a can fail: {(($r * (1/3)) / (1/3)) == $r}";
# 0.1 + 0.2 is exact as Rat
say "0.1 + 0.2 == 0.3: {0.1 + 0.2 == 0.3}";
# division by zero is lazy: the Rat exists, using it fails
my $z = 1/0;
say "1/0 is {$z.^name}; numifying: {(try { $z.Str }) // $!.^name}";
say "FatRat stays exact: {(FatRat.new(1, 2**63) * FatRat.new(1,3)).^name}";
