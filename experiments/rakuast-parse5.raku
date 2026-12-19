use nqp;
my $comp = nqp::getcomp("Raku");
my $src = q:to/END/;
sub double(Int:D $x --> Int:D) {
    $x + $x
}
END
try {
    my $ast = $comp.parse($src, :line(1), :rakuast);
    say "ok";
    say $ast.^name;
    CATCH { default { say .^name; say .message; } }
}
