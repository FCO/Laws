# Q: what values bind to `Int:D @xs`, and can such a value be lazy or contain holes?
sub f(Int:D @xs) { @xs.is-lazy ?? 'lazy' !! "eager elems={@xs.elems}" }
my Int:D @a = 1, 2;
say 'typed array           -> ', f(@a);
my Int:D @l = lazy 1..*;
say 'lazy typed array binds, is-lazy -> ', (sub (Int:D @xs) { @xs.is-lazy })(@l);
# NOTE: .elems on such a value throws X::Cannot::Lazy; some operations on it never terminate.
say 'Array[Int:D].new      -> ', f(Array[Int:D].new(1, 2, 3));
say 'List typed?           -> ', (try f(List.new(1,2))) // "fails: {$!.^name}";
my Int @u = 1, 2;
say 'Int (no :D) array     -> ', (try f(@u)) // "fails: {$!.^name}";
say 'mutation inside sub visible to caller -> ', do { sub g(Int:D @x) { @x.push(9) }; my Int:D @b = 1; g(@b); @b.raku };
sub h(@xs where .all ~~ Int:D) { 'ok' }
say 'where all Int:D, List -> ', (try h((1,2))) // "fails: {$!.^name}";
sub k(List:D $xs where .all ~~ Int:D) { $xs.elems }
say 'List:D $xs param      -> ', (try k((1,2,3))) // "fails: {$!.^name}";
say 'List:D accepts Array  -> ', (try k([1,2])) // "fails: {$!.^name}";
say 'List:D lazy binds     -> ', (sub (List:D $xs) { $xs.is-lazy })((1...*).List);
say 'Array holes typed     -> ', do { my Int:D @h; (try { @h[3] = 1; @h.raku }) // "fails: {$!.^name}" };
