use nqp;
my $comp = nqp::getcomp("Raku");
my $src = q:to/END/;
sub double(Int:D $x --> Int:D) {
    $x + $x
}
END
try {
    my $*LINEPOSCACHE;
    my $ast = $comp.parse($src, :setting<CORE>, :!older-rakuast);
    say $ast.^name;
    CATCH { default { say .^name; say .message; } }
}
