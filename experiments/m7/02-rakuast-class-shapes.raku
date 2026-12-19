# Q: RakuAST shapes of classes, attributes, methods, roles, constructors.
use experimental :rakuast;
my $ast = q:to/END/.AST;
role Shape { method area(--> Int:D) { ... }; method twice(--> Int:D) { 2 * self.area } }
class Point does Shape {
    has Int:D $.x is required;
    has Int:D $.y = 0;
    has Int:D $.z is required where * >= 0;
    method area(--> Int:D) { $!x * $!y }
    method moved(Int:D $d --> Point:D) { Point.new(:x($!x + $d), :y($.y), :z($!z)) }
    method !secret(--> Int:D) { 1 }
    method uses() { self!secret + self.area }
}
class Sub3 is Point { }
sub mk(Int:D $a --> Point:D) { Point.new(:x($a), :z(0)) }
END
sub show($n, $d = 0) {
    my $extra = '';
    $extra = " name={$n.name.canonicalize}" if $n.^can('name') && $n.name ~~ RakuAST::Name;
    $extra ~= " str-name={$n.name}" if $n.^can('name') && $n.name ~~ Str;
    $extra ~= " scope={$n.scope}" if $n ~~ RakuAST::VarDeclaration::Simple;
    $extra ~= " twigil={$n.twigil}" if $n.^can('twigil');
    $extra ~= " declarator={$n.declarator}" if $n ~~ RakuAST::Package;
    $extra ~= " private" if $n ~~ RakuAST::Method && $n.private;
    say ('  ' x $d) ~ $n.^name ~ $extra;
    return if $d > 9;
    $n.visit-children(-> $c { show($c, $d + 1) }) unless $n ~~ RakuAST::Name | RakuAST::Signature;
}
for $ast.statements.head(3) -> $s { show($s.expression) }
my $cls = $ast.statements[1].expression;
say 'compiled class object: ', $cls.compile-time-value.^name, ' attrs: ', $cls.compile-time-value.^attributes.map(*.name);
say 'roles: ', $cls.compile-time-value.^roles.map(*.^name);
say 'mro of Sub3: ', $ast.statements[2].expression.compile-time-value.^mro.map(*.^name);
