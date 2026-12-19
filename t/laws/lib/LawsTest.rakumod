#| Helpers for end-to-end tests: copy a fixture project to a temporary
#| directory and run the verifier on it with the real solver.
use Laws::CLI;
unit module LawsTest;

our sub copy-tree(IO::Path $from, IO::Path $to) is export {
    $to.mkdir;
    for $from.dir -> $e {
        next if $e.basename eq '.laws';
        if $e.d { copy-tree($e, $to.add($e.basename)) } else { $e.copy($to.add($e.basename)) }
    }
}

our sub temp-project(Str $fixture --> IO::Path) is export {
    my $root = $?FILE.IO.parent.parent.parent;   # t/
    my $src = $root.add($fixture);
    my $dst = $*TMPDIR.add("laws-test-{$*PID}-{(^1_000_000_000).pick}");
    copy-tree($src, $dst);
    $dst
}

our sub remove-tree(IO::Path $p) is export { run 'rm', '-rf', $p.absolute if $p.e && $p.absolute.contains('laws-test-') }

#| Verify a project and return identity => TheoremResult.
our sub verify-project(IO::Path $root, :$cache, Bool :$reproduce = False --> Hash) is export {
    my $s = Session.open($root, :$reproduce, :$cache);
    LEAVE $s.close;
    my @r = $s.check;
    %( results => @r.map({ .identity => $_ }).Hash, diagnostics => $s.diagnostics.List, session => $s )
}
