use nqp;
my $comp = nqp::getcomp("Raku");
my $src = q:to/END/;
sub double(Int:D $x --> Int:D) {
    $x + $x
}
END
my $ast = $comp.parse($src, :line(1), :!older-rakuast);
say $ast.^name;
say $ast.defined;
