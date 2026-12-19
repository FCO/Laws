use experimental :rakuast;
my $src = q:to/END/;
sub double(Int:D $x --> Int:D) {
    $x + $x
}
END
my $ast = RakuAST::Deparse::L10N::EN.parse($src);
say $ast.^name;
