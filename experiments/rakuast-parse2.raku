use experimental :rakuast;
my $src = q:to/END/;
sub double(Int:D $x --> Int:D) {
    $x + $x
}
END
my $match = RakuAST::Grammar.parse($src, :actions(RakuAST::Actions.new(:comp-unit-name('Test'))));
say $match.^name;
say $match.defined;
my $ast = $match.ast;
say $ast.^name;
