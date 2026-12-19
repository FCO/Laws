use experimental :rakuast;
my $src = q:to/END/;
sub double($x) { $x + $x }
END
my $ast = RakuAST.parse($src);
say $ast.^name;
say $ast.defined;
