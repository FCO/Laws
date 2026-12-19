use experimental :rakuast;
my $src = q:to/END/;
sub double(Int:D $x --> Int:D) {
    $x + $x
}
END
my $ast = $src.AST;
sub walk($node, $depth = 0) {
    say '  ' x $depth ~ $node.^name;
    if $node.^can('statements') {
        for $node.statements -> $s { walk($s, $depth+1) }
    }
    if $node.^can('expression') {
        walk($node.expression, $depth+1) if $node.expression;
    }
    if $node.^can('body') {
        walk($node.body, $depth+1) if $node.body;
    }
    if $node.^can('statement-list') {
        walk($node.statement-list, $depth+1) if $node.statement-list;
    }
}
walk($ast);
