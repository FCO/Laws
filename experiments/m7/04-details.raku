# Q: details needed by the extractor: private attributes and new, defaults,
#    the topic .WHAT node, Type::Simple resolution, method signatures.
use experimental :rakuast;
sub attempt(&c) { my $r = c(); CATCH { default { return "dies: {.^name}: {.message.lines[0]}" } }; $r.raku }
class P { has Int:D $!secret = 7; has Int:D $.x is required; method s() { $!secret } }
say 'private attr via new     -> ', attempt({ P.new(:x(1), :secret(99)).s });
say ':D attr without default  -> ', attempt({ EVAL 'class Q { has Int:D $.v; }; Q.new.v' });
say ':D attr default compile  -> ', attempt({ EVAL 'class Q2 { has Int:D $.v; }; 1' });
say 'Bool:D attr given Int    -> ', attempt({ EVAL 'class Q3 { has Bool:D $.b is required }; Q3.new(:b(1))' });
my $ast = q:to/END/.AST;
class Point { has Int:D $.x is required where * >= 0; method m(Int:D $d --> Int:D) { $!x + $d } }
sub f(Point:D $p where { .WHAT === Point }) { $p.x }
END
my $cls = $ast.statements[0].expression;
my $attr = $cls.body.body.statement-list.statements[0].expression;
say 'attr .type class: ', $attr.type.^name, ' / ', ($attr.type.^can('base-type') ?? $attr.type.base-type.^name !! '-');
say 'attr where: ', $attr.where.^name, ' original-type? ', $attr.^methods.map(*.name).grep(/type/).join(',');
my $meth = $cls.body.body.statement-list.statements[1].expression;
say 'method params: ', $meth.signature.parameters.map(*.target.name).join(','), ' invocant? ', ($meth.signature.^can('invocant') ?? ($meth.signature.invocant // 'none').^name !! 'n/a');
my $f = $ast.statements[1].expression;
my $p = $f.signature.parameters[0];
say 'param type: ', $p.type.^name, ' base resolves to: ', $p.type.base-type.resolution.^name, ' same node: ', $p.type.base-type.resolution === $cls;
my $w = $p.where;
my $we = $w.body.statement-list.statements[0].expression;
say 'where expr: ', $we.^name, ' left: ', $we.left.^name, ' / ', ($we.left.^can('postfix') ?? $we.left.postfix.^name !! ''), ' operand: ', ($we.left.^can('operand') ?? $we.left.operand.^name !! '');
say 'right: ', $we.right.^name, ' resolves to class: ', $we.right.resolution === $cls;
