# Q: node classes inside method bodies: attributes, self calls, private calls,
#    constructor calls with named arguments, attribute declarations.
use experimental :rakuast;
my $ast = q:to/END/.AST;
class Point {
    has Int:D $.x is required;
    has Int:D $.y = 0;
    has Int:D $.z is required where * >= 0;
    method area(--> Int:D) { $!x * $.y }
    method moved(Int:D $d --> Point:D) { Point.new(:x($!x + $d), :y($!y), :z($!z)) }
    method !secret(--> Int:D) { 1 }
    method uses(--> Int:D) { self!secret + self.area }
}
sub mk(Int:D $a --> Point:D) { Point.new(:x($a), :z(0)) }
END
sub kinds($n, @acc) { @acc.push: $n.^name.subst('RakuAST::', ''); $n.visit-children(-> $c { kinds($c, @acc) }) unless $n ~~ RakuAST::Name | RakuAST::Signature; @acc }
my $cls = $ast.statements[0].expression;
for $cls.body.body.statement-list.statements.map(*.expression) -> $e {
    if $e ~~ RakuAST::VarDeclaration::Simple {
        say "attr {$e.name} twigil={$e.twigil} type={$e.type.DEPARSE} traits={$e.traits.map(*.DEPARSE).join(',')} init={$e.initializer.defined ?? $e.initializer.expression.DEPARSE !! '-'} where={$e.where.defined ?? $e.where.DEPARSE !! '-'}";
        say "   compile-time attribute: ", (try $e.compile-time-value.^name) // 'n/a';
    }
    elsif $e ~~ RakuAST::Method {
        my $body = $e.body.statement-list.statements[0].expression;
        say "method {$e.name.canonicalize} private={$e.private} returns={$e.signature.returns.DEPARSE // '-'} body={$body.DEPARSE}";
        say "   nodes: ", kinds($body, []).unique.join(' ');
    }
}
my $mk = $ast.statements[1].expression.body.statement-list.statements[0].expression;
say "constructor call nodes: ", kinds($mk, []).unique.join(' ');
my $call = $mk.postfix;
say "  args: ", $call.args.args.map({ $_.^name ~ ($_ ~~ RakuAST::ColonPair ?? "({.key})" !! '') }).join(', ');
say "  invocant resolves to class object: ", (try $mk.operand.resolution.compile-time-value.^name) // 'n/a';
my $class-obj = $cls.compile-time-value;
say "class object methods: ", $class-obj.^methods(:local).map(*.name).sort.join(' ');
say "attribute required/where via meta: ", $class-obj.^attributes.map({ "{.name} required={.required.raku} type={.type.^name}" }).join('; ');
