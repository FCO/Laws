# Probe RakuAST node shapes needed by the frontend: signatures, where, ternary,
# recursion, post-declared subs, pointy blocks, origins.
use experimental :rakuast;
my $src = q:to/END/;
sub LAWS-EXISTS(&) {...}
sub later-user(Int:D $x --> Int:D) { helper($x) }
sub helper(Int:D $x --> Int:D) { $x div 2 + $x mod 3 + $x % 4 }
sub sum-to(UInt:D $n --> Int:D) {
    $n == 0 ?? 0 !! $n + sum-to($n - 1)
}
sub w(Int:D $a where * >= 0, Int:D $b where 0 <= * <= $a, Int $c, $d) {
    LAWS-EXISTS(-> Int:D $y { $y * 2 == $a }) && $a %% 2 && !($b < 1) && -$a == $a
}
END
my $ast = $src.AST;
sub show($n, $d = 0) {
    my $pad = '  ' x $d;
    my $o = $n.^can('origin') && $n.origin ?? $n.origin !! Nil;
    my $loc = '';
    if $o { try { my $l = $o.as-match; $loc = " at " ~ $l.from ~ ".." ~ $l.to; } }
    say $pad, $n.^name, $loc, ($n ~~ RakuAST::Name ?? " " ~ $n.canonicalize !! '');
    given $n {
        when RakuAST::Sub { say $pad, "  name=", .name.canonicalize, " multi=", .multiness // ''; show(.signature, $d+1); show(.body, $d+1) }
        when RakuAST::PointyBlock { show(.signature, $d+1); show(.body, $d+1) }
        when RakuAST::Signature {
            say $pad, "  returns=", (.returns ?? .returns.^name ~ ' ' ~ .returns.DEPARSE !! '-');
            for .parameters -> $p {
                say $pad, "  param target=", $p.target.^name, ' ', ($p.target.^can('name') ?? $p.target.name !! '?');
                say $pad, "    type=", ($p.type ?? $p.type.^name ~ ' ' ~ $p.type.DEPARSE !! '-');
                my @w = $p.where.grep(*.defined); say $pad, "    where-count=", @w.elems;
                for @w -> $w { show($w, $d+3) }
            }
        }
        when RakuAST::Blockoid { show(.statement-list, $d+1) }
        when RakuAST::StatementList { show($_, $d+1) for .statements }
        when RakuAST::Statement::Expression { show(.expression, $d+1) }
        when RakuAST::ApplyInfix { say $pad, "  op=", .infix.^name, ' ', (.infix.^can('operator') ?? .infix.operator !! .infix.DEPARSE), " res=", (.infix.^can('resolution') ?? .infix.resolution.^name !! '-'); show(.left, $d+1); show(.right, $d+1) }
        when RakuAST::ApplyListInfix { say $pad, "  op=", .infix.DEPARSE; show($_, $d+1) for .operands }
        when RakuAST::ApplyPrefix { say $pad, "  op=", .prefix.operator, " res=", .prefix.resolution.^name; show(.operand, $d+1) }
        when RakuAST::Ternary { show(.condition, $d+1); show(.then, $d+1); show(.else, $d+1) }
        when RakuAST::Call::Name { say $pad, "  call ", .name.canonicalize, " res=", .resolution.^name, ' ', (.resolution ~~ RakuAST::Sub ?? .resolution.name.canonicalize !! ''); show($_, $d+1) for .args.args }
        when RakuAST::Circumfix::Parentheses { show(.semilist, $d+1) }
        when RakuAST::SemiList { show($_, $d+1) for .statements }
        when RakuAST::Var::Lexical { say $pad, "  var ", .name, " res=", .resolution.^name }
        when RakuAST::IntLiteral { say $pad, "  int ", .value }
        when RakuAST::Type::Simple { say $pad, "  type ", .name.canonicalize, " res=", .resolution.^name }
        when RakuAST::Type::Definedness { say $pad, "  base=", .base-type.^name, ' ', .base-type.DEPARSE, " definite=", .definite }
        default { say $pad, "  (", .DEPARSE.substr(0,60).subst("\n",' ',:g), ")" }
    }
}
show($_) for $ast.statements;
