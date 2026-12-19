use experimental :rakuast;
my $src = q:to/END/;
sub double(Int:D $x --> Int:D) {
    $x + $x
}
sub sum-to(UInt:D $n --> Int:D) {
    $n == 0 ?? 0 !! $n + sum-to($n - 1)
}
END
my $ast = $src.AST;

sub walk($node, &cb) {
    cb($node);
    if $node.^can('statements') { walk($_, &cb) for $node.statements }
    if $node.^can('expression') && $node.expression { walk($node.expression, &cb) }
    if $node.^can('body') && $node.body { walk($node.body, &cb) }
    if $node.^can('statement-list') && $node.statement-list { walk($node.statement-list, &cb) }
    if $node.^can('operands') { walk($_, &cb) for $node.operands }
    if $node.^can('args') && $node.args { walk($_, &cb) for $node.args.args }
    if $node.^can('left') && $node.left { walk($node.left, &cb) }
    if $node.^can('right') && $node.right { walk($node.right, &cb) }
    if $node.^can('condition') && $node.condition { walk($node.condition, &cb) }
    if $node.^can('then') && $node.then { walk($node.then, &cb) }
    if $node.^can('else') && $node.else { walk($node.else, &cb) }
}

my @subs;
walk($ast, -> $n {
    if $n ~~ RakuAST::Sub {
        @subs.push($n);
    }
});

for @subs -> $s {
    say "Sub: " ~ $s.name;
    say "  sig: " ~ $s.signature.DEPARSE;
    say "  body: " ~ $s.body.DEPARSE;
    say "  origin: " ~ ($s.origin.?file // '<unknown>') ~ ":" ~ ($s.origin.?line // '?');
}

say "--- operators/calls ---";
walk($ast, -> $n {
    if $n ~~ RakuAST::ApplyInfix {
        say "infix " ~ $n.infix.DEPARSE ~ " at line " ~ ($n.origin.?line // '?');
    }
    if $n ~~ RakuAST::ApplyPostfix {
        say "postfix " ~ $n.postfix.DEPARSE ~ " at line " ~ ($n.origin.?line // '?');
    }
    if $n ~~ RakuAST::Call::Name {
        say "call name " ~ $n.name.DEPARSE ~ " at line " ~ ($n.origin.?line // '?');
    }
    if $n ~~ RakuAST::Ternary {
        say "ternary ?? !! at line " ~ ($n.origin.?line // '?');
    }
});
