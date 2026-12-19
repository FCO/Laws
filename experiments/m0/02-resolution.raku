# Q: After .AST, are infix operators / calls resolved to their declarations?
use experimental :rakuast;
my $src = q:to/END/;
sub infix:<+>(Int $a, Int $b) { 42 }
sub double(Int:D $x --> Int:D) { $x + $x }
sub plain(Int:D $x --> Int:D) { $x * $x }
sub caller(Int:D $x --> Int:D) { double($x) }
END
my $ast = $src.AST;
for $ast.statements -> $st {
    my $sub = $st.expression;
    next unless $sub ~~ RakuAST::Sub;
    my $e = $sub.body.statement-list.statements[0].expression;
    say "sub ", $sub.name.DEPARSE, "  body: ", $e.^name;
    my $n = $e ~~ RakuAST::ApplyInfix ?? $e.infix !! $e;
    say "  node: ", $n.^name;
    for <resolution is-resolved operator name> -> $m {
        next unless $n.^can($m);
        my $v = try $n."$m"();
        say "  .$m => ", ($! ?? "ERR {$!.message.lines[0]}" !! ($v.^name ~ ' ' ~ ($v.defined ?? ($v ~~ Code ?? $v.name !! $v.raku.substr(0,60)) !! '(undef)')));
    }
}
say "--- RakuAST::Infix methods:";
say RakuAST::Infix.^methods(:local).map(*.name).sort.join(' ');
say "--- RakuAST::Call::Name methods:";
say RakuAST::Call::Name.^methods(:local).map(*.name).sort.join(' ');
say "--- Lookup role methods:";
say RakuAST::Lookup.^methods.map(*.name).grep(/resol/).unique.sort.join(' ');
