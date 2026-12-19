# Probe: identity of resolved CORE operators/types, where-clause node shape,
# undeclared routine behaviour, user multi shadowing, and line/col origins.
use experimental :rakuast;
my $src = q:to/END/;
sub w(Int:D $a where * >= 0, UInt:D $u, Int $t) { $a + 1 }
END
my $sub = $src.AST.statements[0].expression;
my $sig = $sub.signature;
my $p = $sig.parameters[0];
say "where node: ", $p.where.^name;
say "where deparse: ", $p.where.DEPARSE;
my $inf = $sub.body.statement-list.statements[0].expression.infix;
my $ctv = $inf.resolution.compile-time-value;
say "ctv is CORE infix:<+>: ", $ctv === &CORE::infix:<+>;
say "type res: ", $p.type.base-type.resolution.compile-time-value === Int;
say "UInt res: ", $sig.parameters[1].type.base-type.resolution.compile-time-value === UInt;
say "UInt is subset: ", UInt.HOW.^name;
say "Int (no smiley) node: ", $sig.parameters[2].type.^name;
# Origins -> line/col
my $o = $inf.origin;
say "origin: ", $o.^name, " from=", $o.from, " to=", $o.to;
say "source-line: ", try { $o.as-match.prematch.lines.elems };

# Undeclared routine
try { 'sub f($x) { nope($x) }'.AST; say "undeclared: no error"; CATCH { default { say "undeclared: ", .^name, ": ", .message.lines[0] } } }
# User multi in scope shadows CORE
my $s2 = 'multi infix:<+>(Int $a, Str $b) { 1 }; sub g(Int:D $x) { $x + $x }'.AST;
my $r2 = $s2.statements[1].expression.body.statement-list.statements[0].expression.infix.resolution;
say "with user multi, + resolves to: ", $r2.^name;
# Parse failure
try { 'sub f( { '.AST; CATCH { default { say "syntax error class: ", .^name; say "  line: ", (try .line) // '?' } } }
# Does a module `use` of unknown module fail?
try { 'use Nonexistent::Thing; 1'.AST; CATCH { default { say "unknown use: ", .^name } } }
