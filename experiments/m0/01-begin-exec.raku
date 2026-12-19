# Q: Does Str.AST execute BEGIN blocks / use statements during parsing?
use experimental :rakuast;
my $marker = $*TMPDIR.add("laws-begin-marker-$*PID");
$marker.unlink;
my $src = 'BEGIN { "' ~ $marker ~ '".IO.spurt("x") }; sub f($x) { $x }';
my $ast = $src.AST;
say "AST type: ", $ast.^name;
say "BEGIN executed during .AST: ", $marker.e;
$marker.unlink;
