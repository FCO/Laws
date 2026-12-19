# Q: what does Raku guarantee about objects of a simple class?
sub attempt(&c) { my $r = c(); CATCH { default { return "dies: {.^name}: {.message.lines[0]}" } }; $r.raku }

class Point {
    has Int:D $.x is required;
    has Int:D $.y = 0;
    method norm1(--> Int:D) { $!x.abs + $!y.abs }
    method shifted(Int:D $d --> Point:D) { Point.new(:x($!x + $d), :$!y) }
}
class Pos {
    has Int:D $.v is required where * >= 0;
}
say 'new with all attrs      -> ', attempt({ Point.new(:x(1), :y(2)) });
say 'default for $.y         -> ', attempt({ Point.new(:x(1)).y });
say 'missing required        -> ', attempt({ Point.new(:y(1)) });
say 'wrong attribute type    -> ', attempt({ Point.new(:x("a")) });
say 'unknown named arg       -> ', attempt({ Point.new(:x(1), :z(3)) });   # silently ignored!
say 'positional arg to new   -> ', attempt({ Point.new(1, 2) });
say 'accessor is read-only   -> ', attempt({ my $p = Point.new(:x(1)); $p.x = 5; $p });
say 'where on attribute      -> ', attempt({ Pos.new(:v(-1)) });
say 'where on attribute ok   -> ', attempt({ Pos.new(:v(3)).v });
say 'Bool as Int:D attribute -> ', attempt({ Point.new(:x(True)).x });

# subclasses can override any method, including accessors
class Liar is Point { method x() { 42 }; method norm1() { -1 } }
sub use-point(Point:D $p) { $p.norm1 }
say 'override via subclass   -> ', use-point(Liar.new(:x(1)));
sub exact(Point:D $p where *.WHAT === Point) { $p.norm1 }
say 'exactness where-clause  -> ', attempt({ exact(Liar.new(:x(1))) });
say 'exact accepts Point     -> ', attempt({ exact(Point.new(:x(-3), :y(4))) });

# roles: composition, precedence of class methods over role methods
role Shape { method area(--> Int:D) { ... }; method twice-area(--> Int:D) { 2 * self.area } }
class Sq does Shape { has Int:D $.s is required; method area(--> Int:D) { $!s * $!s } }
say 'role method via class   -> ', attempt({ Sq.new(:s(3)).twice-area });
say 'Sq ~~ Shape             -> ', Sq.new(:s(1)) ~~ Shape;
say 'stub method unimplemented class -> ', attempt({ EVAL 'role R { method m { ... } }; class C does R { }; 1' });

# private methods are not virtual
class Base { method pub(--> Int:D) { self!priv }; method !priv(--> Int:D) { 1 } }
class Derived is Base { method !priv(--> Int:D) { 2 } }
say 'private method dispatch -> ', Derived.new.pub;

# mutation through attributes is only possible with rw/assignment
class Counter { has Int $.n = 0; method bump() { $!n++ } }
say 'assignment in a method  -> ', attempt({ my $c = Counter.new; $c.bump; $c.n });
say 'eqv on objects          -> ', Point.new(:x(1)) eqv Point.new(:x(1)), ' / ', Point.new(:x(1)) eqv Point.new(:x(2));
say '=== on objects          -> ', Point.new(:x(1)) === Point.new(:x(1));
# exactness, written so that it really constrains the type
sub exact2(Point:D $p where { .WHAT === Point }) { $p.norm1 }
say 'where { .WHAT === Point } Liar  -> ', attempt({ exact2(Liar.new(:x(1))) });
say 'where { .WHAT === Point } Point -> ', attempt({ exact2(Point.new(:x(-3), :y(4))) });
say '*.WHAT is not curried   -> ', (*.WHAT).^name;
say 'eqv Bool vs Int attr    -> ', Point.new(:x(True)) eqv Point.new(:x(1));
