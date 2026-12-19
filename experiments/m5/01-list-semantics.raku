# Q: What do positional parameters, containers and list operations actually do?
sub what(@x) { @x.^name }
say 'bind List  -> ', what((1,2,3));
say 'bind Array -> ', what([1,2,3]);
say 'bind Seq   -> ', what((1,2,3).reverse);
say 'bind Range -> ', what(1..3);
say 'bind lazy  -> ', (try what(1..*)) // "fails: $!";
sub typed(Int:D @x) { 'ok' }
say 'typed with List  -> ', (try typed((1,2,3))) // "fails: {$!.^name}";
my Int:D @a = 1, 2, 3;
say 'typed with Int:D @a -> ', typed(@a);
say 'reverse type -> ', (1,2,3).reverse.^name;
say 'map type -> ', (1,2,3).map(* + 1).^name;
say 'grep type -> ', (1,2,3).grep(* > 1).^name;
say 'List == List (numeric: elems) -> ', (1,2) == (3,4);
say 'Seq eqv List -> ', (2,1) eqv (1,2).reverse;
say 'List eqv List -> ', (2,1) eqv (1,2).reverse.List;
say 'index out of range -> ', (1,2,3)[5].raku;
say 'negative index -> ', (try { my $i = -1; (1,2,3)[$i] }) // "fails: {$!.^name}";
say 'elems lazy -> ', (try (1..*).elems) // "fails: {$!.^name}";
say 'sum empty -> ', ().sum, ' sum type: ', (1,2).sum.^name;
say 'reduce empty -> ', (try ().reduce(&infix:<+>)).raku;
say '[+] empty -> ', [+] ();
say 'head empty -> ', ().head.raku;
say 'concat (|a, |b) -> ', (|(1,2), |(3,)).raku;
say 'map with sub -> ', (1,2,3).map(-> $x { $x * 2 }).List.raku;
say 'elems of map -> ', (1,2,3).map(* + 1).elems;
say 'immutable List -> ', (try { my $l = (1,2,3); $l[0] = 5; 'mutated' }) // "fails: {$!.^name}";
say 'List of Seq caches -> ', do { my @x := (1,2).map(* + 1); @x.^name };
