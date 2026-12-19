use v6.d;
my $proc = Proc::Async.new('z3', '-in', '-smt2', :w);
my $out = Channel.new;
my $buf = '';
$proc.stdout.tap(-> $chunk {
    $buf ~= $chunk;
    while $buf.index("\n").defined {
        my $i = $buf.index("\n");
        $out.send($buf.substr(0, $i));
        $buf = $buf.substr($i+1);
    }
});
$proc.stderr.tap(-> $chunk { $*ERR.print($chunk) });
my $p = $proc.start;
sub send-cmd(Str $s) { $proc.say($s); }
sub read-line() { $out.receive; }

send-cmd('(set-logic QF_LIA)');
send-cmd('(declare-const x Int)');
send-cmd('(declare-const y Int)');
send-cmd('(assert (= (+ x y) 10))');
send-cmd('(assert (> x y))');
send-cmd('(assert (>= y 0))');
send-cmd('(check-sat)');
say "sat=" ~ read-line();
send-cmd('(get-model)');
# read until we see closing paren of model
my $model = '';
loop {
    my $line = read-line();
    $model ~= $line ~ "\n";
    last if $line eq ')';
}
say $model;
send-cmd('(exit)');
await $p;
