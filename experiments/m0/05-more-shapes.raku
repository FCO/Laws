# Probe: unit module layout, Bool literals, != (meta-op), &&, not, abs(), chains.
use experimental :rakuast;
my $src = q:to/END/;
unit module Example;
sub f(Int:D $a, Int:D $b, Bool:D $c --> Bool:D) is export {
    my $t = $a + 1;
    $a != $b && !$c || not $c and True and $a < $b <= $t and abs($a) %% 2 and ($a max $b) > 0 and $a <=> $b
}
END
my $ast = $src.AST;
say "top: ", $ast.statements.map(*.^name);
my $pkg = $ast.statements[0].expression;
say "pkg: ", $pkg.^name, " name=", $pkg.name.canonicalize, " declarator=", $pkg.declarator, " scope=", ($pkg.^can('scope') ?? $pkg.scope !! '?');
say "pkg body stmts: ", $pkg.body.body.statement-list.statements.map({ .^name ~ '/' ~ (.^can('expression') ?? .expression.^name !! '') });
my $sub = $pkg.body.body.statement-list.statements[0].expression;
say "sub traits: ", $sub.traits.map({ .^name ~ ' ' ~ .DEPARSE });
say "sub scope: ", $sub.scope;
my @st = $sub.body.statement-list.statements;
say "stmt0: ", @st[0].expression.^name, " ", @st[0].expression.DEPARSE;
say "  decl name/scope: ", @st[0].expression.name, " ", @st[0].expression.scope, " init: ", @st[0].expression.initializer.^name;
sub show($n, $d = 0) {
    my $p = '  ' x $d;
    given $n {
        when RakuAST::ApplyInfix { say $p, "Infix ", .infix.^name, " ", (.infix.^can('operator') ?? .infix.operator !! .infix.DEPARSE), " res-ctv=", (try .infix.resolution.compile-time-value.name) // (try .infix.infix.resolution.compile-time-value.name) // '?'; show(.left, $d+1); show(.right, $d+1) }
        when RakuAST::ApplyPrefix { say $p, "Prefix ", .prefix.operator, " ", (try .prefix.resolution.compile-time-value.name) // '?'; show(.operand, $d+1) }
        when RakuAST::Call::Name { say $p, "Call ", .name.canonicalize, " res=", .resolution.^name, " ctv=", (try .resolution.compile-time-value.name) // '?'; show($_, $d+1) for .args.args }
        when RakuAST::Circumfix::Parentheses { say $p, "Parens"; show($_, $d+1) for .semilist.statements }
        when RakuAST::Statement::Expression { show(.expression, $d) }
        default { say $p, .^name, " «", .DEPARSE, "»", (.^can('resolution') ?? " res=" ~ .resolution.^name ~ " ctv=" ~ ((try .resolution.compile-time-value.raku) // '?') !! '') }
    }
}
show(@st[1].expression);
