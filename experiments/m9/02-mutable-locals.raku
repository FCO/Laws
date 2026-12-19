#| M9: the Raku facts that reassigning local scalars depends on.
# 1. closures capture the container, not the value
my $x = 1; my &f = { $x * 10 }; $x = 2;
say "closure sees reassignment: {f()}";                              # 20
# 2. assigning Nil to an untyped scalar gives Any (its default), not Nil
my $y = 5; $y = Nil; say "after = Nil: {$y.raku}";
# 3. op= desugars to assignment of the infix
my $z = 3; $z += 4; $z *= 2; $z -= 1; say "op=: $z";                  # 13
# 4. postfix ++ on an Int returns the old value; prefix the new
my $w = 1; my $old = $w++; say "w++ gives $old, w is $w";
# 5. assignment is an expression returning the container
my $v = 1; my $r = ($v = 7) + 1; say "(v = 7) + 1 = $r";
# 6. `my $a = my $b = 1` and chained assignment
my $p; my $q; $p = $q = 4; say "chained: $p $q";
# 7. a sub's parameters are read-only by default
sub g(Int:D $n) { $n = 1 }; say "assign to param: {(try g(3)) // $!.^name}";
# 8. a typed local constrains the assignment
my Int $t = 1; say "typed: {(try { $t = 'x'; 1 }) // $!.^name}";
