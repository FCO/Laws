#| M9: why Arrays and Hashes are not modelled as values.
sub f(@a) { @a.push(99); @a.elems }          # a parameter aliases the caller's Array
my @x = 1, 2;
say "f mutates its argument: {f(@x)}, caller now has {@x.raku}";
my @y = @x;                                    # assignment copies
my $r = @x;                                    # binding an item aliases
$r.push(5);
say "copy unaffected: {@y.raku}; alias sees push: {@x.raku}";
my %h = a => 1; my %g := %h; %g<b> = 2;
say "hash aliasing: {%h.raku}";
say "Array is never eqv a List: {[1,2] eqv (1,2)}";
say "Hash key order: {(%h.keys)}  (iteration order is unspecified)";
