use experimental :rakuast;
my $src = q:to/END/;
sub double(Int:D $x --> Int:D) {
    $x + $x
}
END
my $ast = $src.AST;
say $ast.^name;
for $ast.statements -> $s {
    say "stmt: " ~ $s.^name;
    if $s.^can('name') { say "  name: " ~ ($s.name // ''); }
    if $s.^can('signature') { say "  sig: " ~ $s.signature.^name; }
    if $s.^can('body') { say "  body: " ~ $s.body.^name; }
}
