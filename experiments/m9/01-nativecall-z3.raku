#| M9 feasibility: Z3 through NativeCall (libz3) instead of a process.
#| Measures the per-query cost of both routes on the same SMT-LIB text.
use NativeCall;
constant LIB = %*ENV<LAWS_LIBZ3> // '/opt/homebrew/lib/libz3.dylib';

sub Z3_get_full_version(--> Str) is native(LIB) {*}
sub Z3_mk_config(--> Pointer) is native(LIB) {*}
sub Z3_mk_context(Pointer --> Pointer) is native(LIB) {*}
sub Z3_del_config(Pointer) is native(LIB) {*}
sub Z3_del_context(Pointer) is native(LIB) {*}
sub Z3_eval_smtlib2_string(Pointer, Str --> Str) is native(LIB) {*}
sub Z3_set_error_handler(Pointer, Pointer) is native(LIB) {*}
sub Z3_get_error_code(Pointer --> int32) is native(LIB) {*}

say "libz3: {Z3_get_full_version()}";
my $cfg = Z3_mk_config();
my $ctx = Z3_mk_context($cfg);
Z3_del_config($cfg);
Z3_set_error_handler($ctx, Pointer);   # no handler: errors are returned, not aborted

my $q = q:to/Q/;
(declare-const x Int)
(assert (not (= (mod (+ x x) 2) 0)))
(check-sat)
Q

my $n = 200;
my $t0 = now;
my @r = (^$n).map({ Z3_eval_smtlib2_string($ctx, "(reset)\n" ~ $q).trim });
my $native = (now - $t0) / $n;
say "native: {@r.unique.join(',')}  {($native * 1000).fmt('%.2f')} ms/query";

$t0 = now;
my $p = Proc::Async.new('z3', '-in', '-smt2', :w);
my $out = Supplier::Preserving.new;
my $lines = $out.Supply.lines.Channel;
$p.stdout.tap({ $out.emit($_) });
my $done = $p.start;
for ^$n { await $p.write(("(reset)\n" ~ $q).encode); my $a = $lines.receive; die $a unless $a eq 'unsat' }
my $proc = (now - $t0) / $n;
await $p.write("(exit)\n".encode); await $done;
say "process: unsat  {($proc * 1000).fmt('%.2f')} ms/query";

# an error must come back as text and leave the context usable
my $e = Z3_eval_smtlib2_string($ctx, "(assert (+ 1 true))");
say "error reply: {$e.trim.substr(0, 60)}  code {Z3_get_error_code($ctx)}";
say "after error: {Z3_eval_smtlib2_string($ctx, "(reset)\n" ~ $q).trim}";
Z3_del_context($ctx);
