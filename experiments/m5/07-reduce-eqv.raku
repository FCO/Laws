# Q: reduce/fold, eqv and slice edge cases.
say 'slice [1..*] lazy?  -> ', (1,2,3)[1..*].is-lazy;
say 'reverse.List type   -> ', (1,2,3).reverse.List.^name;
say '(|a,|b.reverse) type-> ', (|(1,2), |(3,4).reverse).^name;
say 'Seq eqv Seq fresh   -> ', do { my $l = (1,2); $l.reverse eqv $l.reverse };
say 'List eqv Array      -> ', (1,2) eqv [1,2];
say '(True,) eqv (1,)    -> ', (True,) eqv (1,);
say '[+] () / [*] ()     -> ', ([+] ()), ' / ', ([*] ());
say 'reduce 2 elems      -> ', (1,2).reduce(-> $a, $b { $a - $b });
sub attempt(&c) { my $r = c(); CATCH { default { return "dies: {.^name}: {.message.lines[0]}" } }; $r.raku }
say 'reduce 1 elem       -> ', attempt({ (7,).reduce(-> $a, $b { $a - $b }) });
say 'reduce empty lambda -> ', attempt({ ().reduce(-> $a, $b { $a - $b }) });
say 'reduce 1 elem &[+]  -> ', attempt({ (7,).reduce(&infix:<+>) });
say 'grep Int truthiness -> ', (1,2,3).grep(-> $x { $x - 2 }).List.raku;
say 'map returning Bool  -> ', (1,2).map(-> $x { $x > 1 }).List.raku;
