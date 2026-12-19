# Q: RakuAST shapes of list expressions the M5 frontend must translate.
use experimental :rakuast;
my $src = q:to/END/;
sub f(@xs, Int:D @ys, Int:D $k) {
    @xs.elems;
    @xs[0];
    @xs[1..*];
    (1, 2, $k);
    ();
    (|@xs, |@ys);
    ($k, |@xs);
    [+] @xs;
    @xs.map(* * 2);
    @xs.grep(-> $x { $x > $k });
    @xs.reverse.List;
    @xs eqv @ys;
    +@xs;
    @xs.sum;
}
END
my $ast = $src.AST;
my $sub = $ast.statements[0].expression;
for $sub.signature.parameters -> $p {
    say "param {$p.target.name} type={$p.type.^name} {($p.type.defined ?? $p.type.DEPARSE !! '-')}";
}
sub show($n, $d = 0) {
    my $extra = '';
    $extra = " op={$n.infix.^name eq 'RakuAST::Infix' ?? $n.infix.operator !! $n.infix.^name}" if $n ~~ RakuAST::ApplyInfix | RakuAST::ApplyListInfix;
    $extra = " prefix={$n.prefix.^name} {$n.prefix.?operator}" if $n ~~ RakuAST::ApplyPrefix;
    $extra = " postfix={$n.postfix.^name}" if $n ~~ RakuAST::ApplyPostfix;
    $extra ~= " name={$n.name}" if $n ~~ RakuAST::Call::Method && $n.name ~~ Str;
    $extra ~= " name={$n.name.canonicalize}" if $n ~~ RakuAST::Call::Method && $n.name !~~ Str;
    $extra ~= " var={$n.name}" if $n ~~ RakuAST::Var::Lexical;
    say ('  ' x $d) ~ $n.^name ~ $extra;
    return if $d > 7;
    $n.visit-children(-> $c { show($c, $d + 1) }) unless $n ~~ RakuAST::Signature | RakuAST::Name;
}
for $sub.body.statement-list.statements -> $s {
    say "== {$s.expression.DEPARSE}";
    show($s.expression, 1);
}
