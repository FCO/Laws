use experimental :rakuast;
my $src = q:to/END/;
sub double(Int:D $x --> Int:D) {
    $x + $x
}
END
my $cu = RakuAST::CompUnit.new;
# try parse
my $parsed = RakuAST::Grammar.parse($src, :actions(RakuAST::Actions));
say $parsed.^name;
