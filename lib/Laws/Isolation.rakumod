#| Isolated execution of untrusted Raku code (counterexample reproduction).
#|
#| An ordinary subprocess is NOT a sandbox.  Code is only run when an OS
#| sandbox is available:
#|   macOS: sandbox-exec with a profile that denies network access, process
#|          creation outside the Rakudo installation and file writes outside
#|          a fresh temporary directory;
#|   Linux: bwrap (bubblewrap) with a read-only root, no network and a
#|          private writable temporary directory (implemented but not yet
#|          tested on Linux).
#| The environment is scrubbed, the working directory is the temporary
#| directory and a wall-clock limit applies.  Without such a sandbox the
#| caller is told that isolation is unavailable and nothing is executed.
unit module Laws::Isolation;

our sub isolation-method(--> Str) is export {
    return 'sandbox-exec' if $*DISTRO.name eq 'macos' && '/usr/bin/sandbox-exec'.IO.x;
    for %*ENV<PATH>.split(':') -> $d { return 'bwrap' if $d.IO.add('bwrap').x }
    'none'
}

class Result is export {
    has Str  $.status is required;   #= ok timeout error unavailable
    has Str  $.out = '';
    has Str  $.err = '';
    has Int  $.exitcode = -1;
}

#| Run a Raku program in the sandbox.  %files: relative path => content,
#| written into the private directory first.
our sub run-isolated(Str:D $program, :%files = {}, Real :$timeout = 15 --> Result) is export {
    my $method = isolation-method();
    return Result.new(:status<unavailable>, :err('no OS sandbox (sandbox-exec or bwrap) is available')) if $method eq 'none';
    my $dir = $*TMPDIR.add("laws-iso-{$*PID}-{now.Num.subst('.', '')}-{(^1_000_000_000).pick}");
    $dir.mkdir;
    LEAVE { try run('rm', '-rf', $dir.absolute) }
    my $real = $dir.resolve;
    for %files.kv -> $rel, $content {
        my $f = $real.add($rel);
        $f.parent.mkdir;
        $f.spurt($content);
    }
    $real.add('main.raku').spurt($program);
    my $raku = $*EXECUTABLE.resolve;
    my $prefix = $raku.parent.parent;
    my @cmd;
    if $method eq 'sandbox-exec' {
        # Deny network, process creation outside Rakudo, writes outside the
        # private directory, and reads of user and system configuration
        # (home directories, /etc, other volumes).  Later rules take
        # precedence, so the Rakudo installation (which may live in a home
        # directory) and the private directory stay readable.
        my $profile = qq:to/SB/;
            (version 1)
            (allow default)
            (deny network*)
            (deny file-write*)
            (allow file-write* (subpath "{$real}") (literal "/dev/null"))
            (deny process-exec)
            (allow process-exec (subpath "{$prefix}"))
            (deny file-read* (subpath "/Users") (subpath "/private/etc") (subpath "/Volumes") (subpath "/private/var/root"))
            (allow file-read* (subpath "{$prefix}") (subpath "{$real}"))
            (allow file-read-metadata)
            SB
        $real.add("profile.sb").spurt($profile);
        @cmd = '/usr/bin/sandbox-exec', '-f', $real.add('profile.sb').absolute, $raku.absolute, 'main.raku';
    } else {
        # NOT TESTED on this development machine (no bwrap available):
        # read-only root, empty /home, /root and /etc/ssh, the Rakudo
        # installation re-bound read-only, private writable directory, all
        # namespaces unshared (no network).
        @cmd = 'bwrap', '--ro-bind', '/', '/', '--tmpfs', '/home', '--tmpfs', '/root', '--tmpfs', '/tmp',
               '--ro-bind', $prefix.absolute, $prefix.absolute, '--bind', $real.absolute, $real.absolute,
               '--unshare-all', '--die-with-parent', '--new-session', '--chdir', $real.absolute,
               $raku.absolute, 'main.raku';
    }
    my $proc = Proc::Async.new(|@cmd);
    my $out = ''; my $err = '';
    $proc.stdout.tap: { $out ~= $_ };
    $proc.stderr.tap: { $err ~= $_ };
    my %env = PATH => '/usr/bin:/bin', HOME => $real.absolute, TMPDIR => $real.absolute ~ '/';
    my $p = $proc.start(:cwd($real.absolute), :ENV(%env));
    await Promise.anyof($p, Promise.in($timeout));
    if $p.status ~~ Planned {
        $proc.kill(SIGKILL);
        try await $p;
        return Result.new(:status<timeout>, :$out, :$err);
    }
    my $r = $p.result;
    Result.new(:status($r.exitcode == 0 ?? 'ok' !! 'error'), :$out, :$err, :exitcode($r.exitcode))
}

#| The command line that re-runs the verifier itself under the OS sandbox
#| (`laws check --isolated`).  Analysis compiles the analysed sources
#| (Rakudo runs BEGIN-time code), so a pre-screen gap would run code with
#| the user's rights.  Under this profile such code has no network, can
#| start no programs but Rakudo and the solvers, can write only to a
#| private temporary directory, and can read in home directories only the
#| project, the Laws library and the toolchain (not the cache secret,
#| keys or other files).  This protects the host.  It does not make the
#| verifier's *results* trustworthy for hostile code (SECURITY.md T1).
#| Returns (command, environment, temporary directory), or Nil when no
#| sandbox is available.
our sub isolated-command(@argv, IO::Path $root, @read-dirs = () --> List) is export {
    return Nil unless isolation-method() eq 'sandbox-exec';
    my $dir = $*TMPDIR.add("laws-run-{$*PID}-{(^1_000_000_000).pick}");
    $dir.mkdir;
    my $real = $dir.resolve;
    my $raku = $*EXECUTABLE.resolve;
    my $prefix = $raku.parent.parent;
    # each solver's own directory goes on PATH; exec and read are allowed in
    # its installation prefix when it has the prefix/bin layout (libraries
    # in prefix/lib), else only in its own directory
    my @bins = <z3 cvc5>.map(-> $b { %*ENV<PATH>.split(':').map(*.IO.add($b)).first(*.x) }).grep(*.defined).map(*.resolve.parent).unique(:as(*.Str));
    my @exec = ($prefix, |@bins.map({ .basename eq 'bin' ?? .parent !! $_ })).unique(:as(*.Str));
    my @reads = ($prefix, $root.resolve, $real, |@exec, |@read-dirs.map(*.IO.resolve));
    my $q = -> $p { '"' ~ $p.Str.subst('\\', '\\\\', :g).subst('"', '\\"', :g) ~ '"' };
    my $profile = qq:to/SB/;
        (version 1)
        (allow default)
        (deny network*)
        (deny file-write*)
        (allow file-write* (subpath {$q($real)}) (literal "/dev/null") (literal "/dev/tty") (literal "/dev/stdout") (literal "/dev/stderr"))
        (deny process-exec)
        (allow process-exec {@exec.map({ "(subpath {$q($_)})" }).join(' ')})
        (deny file-read* (subpath "/Users") (subpath "/private/etc") (subpath "/Volumes") (subpath "/private/var/root"))
        (allow file-read* {@reads.map({ "(subpath {$q($_)})" }).join(' ')})
        (allow file-read-metadata)
        SB
    $real.add('profile.sb').spurt($profile);
    my %env = PATH => ($prefix.add('bin').Str, |@bins.map(*.Str), '/usr/bin', '/bin').unique.join(':'), HOME => $real.Str, TMPDIR => $real.Str ~ '/',
              LAWS_IN_SANDBOX => '1', RAKUDO_NO_PRECOMPILATION_WRITE => '1',
              |(%*ENV<RAKULIB>:exists ?? (RAKULIB => %*ENV<RAKULIB>) !! ()), |(%*ENV<LAWS_Z3>:exists ?? (LAWS_Z3 => %*ENV<LAWS_Z3>) !! ()),
              |(%*ENV<LAWS_CVC5>:exists ?? (LAWS_CVC5 => %*ENV<LAWS_CVC5>) !! ());
    (['/usr/bin/sandbox-exec', '-f', $real.add('profile.sb').Str, $raku.Str, |@argv], %env, $real)
}
