use experimental :rakuast;
my $src = q:to/END/;
sub double(Int:D $x --> Int:D) {
    $x + $x
}
END
my $ast = $src.AST;
for $ast.statements -> $stmt {
    my $expr = $stmt.expression;
    next unless $expr ~~ RakuAST::Sub;
    say "name=" ~ $expr.name;
    say "sig=" ~ $expr.signature.DEPARSE;
    say "body=" ~ $expr.body.DEPARSE;
    say "body-stmts=" ~ $expr.body.statement-list.statements.elems;
    my $ret = $expr.body.statement-list.statements[0].expression;
    say "ret=" ~ $ret.^name;
    say "ret.deparse=" ~ $ret.DEPARSE;
    if $ret ~~ RakuAST::ApplyInfix {
        say "infix=" ~ $ret.infix.DEPARSE;
        say "left=" ~ $ret.left.DEPARSE ~ " (" ~ $ret.left.^name ~ ")";
        say "right=" ~ $ret.right.DEPARSE ~ " (" ~ $ret.right.^name ~ ")";
    }
}
