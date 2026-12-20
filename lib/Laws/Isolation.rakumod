#| Isolated execution of untrusted Raku code (counterexample reproduction).
#|
#| An ordinary subprocess is NOT a sandbox.  Code is only run when an OS
#| sandbox is available:
#|   macOS: sandbox-exec with a profile that denies network access, process
#|          creation outside the Rakudo installation and file writes outside
#|          a fresh temporary directory;
#|   Linux: bwrap (bubblewrap) with a minimal file system: only the
#|          interpreter's installation and the shared libraries it links
#|          (read-only), a private writable directory, /dev and /proc;
#|          no network.  No other program exists inside, so none can be
#|          started (tested in CI, .github/workflows/linux-sandbox.yml).
#| The environment is scrubbed, the working directory is the temporary
#| directory and a wall-clock limit applies.  Without such a sandbox the
#| caller is told that isolation is unavailable and nothing is executed.
unit module Laws::Isolation;

our sub isolation-method(--> Str) is export {
    return 'sandbox-exec' if $*DISTRO.name eq 'macos' && '/usr/bin/sandbox-exec'.IO.x;
    for %*ENV<PATH>.split(':') -> $d { return 'bwrap' if $d.IO.add('bwrap').x }
    'none'
}

#| The bwrap command line for running @argv (argv[0] an absolute path)
#| with a minimal file system: the directories in @ro (read-only), the
#| shared libraries the executables in @exec link to (ldd, read-only), a
#| private writable directory $rw, a fresh /dev, /proc and /tmp; every
#| namespace unshared (no network).  Only what is bound exists inside: a
#| program outside @ro cannot be started because it is not there.
our sub bwrap-command(@argv, IO::Path $rw, :@ro = (), :@exec = (), :@dlopen = ('libgcc_s.so.1',) --> List) is export {
    my %libs;
    # libraries loaded with dlopen (not listed by ldd): glibc loads
    # libgcc_s for pthread_exit / unwinding
    my $cache = (try run('ldconfig', '-p', :out, :err).out.slurp(:close)) // (try run('/sbin/ldconfig', '-p', :out, :err).out.slurp(:close)) // '';
    for @dlopen -> $name {
        with $cache.lines.first(*.contains("$name ")) -> $l {
            with $l ~~ / '=>' \s* ('/' \S+) / { %libs{~$0} = True }
        }
    }
    for @exec -> $x {
        my $p = run('ldd', $x.Str, :out, :err);
        for $p.out.slurp(:close).lines -> $l {
            # "libm.so.6 => /lib/x86_64-linux-gnu/libm.so.6 (0x...)" or "/lib64/ld-linux-x86-64.so.2 (0x...)"
            with $l ~~ / ('/' \S+) \s+ '(' / { %libs{~$0} = True }
        }
    }
    my @bind;
    for %libs.keys.sort -> $l {
        # bind the file at its own path, and at the path its symlink resolves to
        @bind.append: '--ro-bind', $l.IO.resolve.Str, $l;
        @bind.append: '--ro-bind', $l.IO.resolve.Str, $l.IO.resolve.Str if $l.IO.resolve.Str ne $l;
    }
    @bind.append: |('--ro-bind', .IO.resolve.Str, .IO.resolve.Str) for @ro;
    ('bwrap', '--unshare-all', '--die-with-parent', '--new-session',
     '--dev', '/dev', '--proc', '/proc', '--tmpfs', '/tmp',
     # the sandbox's own root (where bwrap creates mount points) read-only
     # too: only $rw, /tmp and /dev are writable
     |@bind, '--bind', $rw.resolve.Str, $rw.resolve.Str, '--remount-ro', '/', '--chdir', $rw.resolve.Str, |@argv).List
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
        # only the Rakudo installation (and its shared libraries) exists inside
        @cmd = bwrap-command(($raku.absolute, 'main.raku'), $real, :ro($prefix,),
            :exec($raku, |$prefix.add('bin').dir.grep(*.basename eq 'moar'), |$prefix.add('lib').dir.grep(*.basename.starts-with('libmoar'))));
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
    my $method = isolation-method();
    return Nil if $method eq 'none';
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
    my %env = PATH => ($prefix.add('bin').Str, |@bins.map(*.Str), '/usr/bin', '/bin').unique.join(':'), HOME => $real.Str, TMPDIR => $real.Str ~ '/',
              LAWS_IN_SANDBOX => '1', RAKUDO_NO_PRECOMPILATION_WRITE => '1',
              |(%*ENV<RAKULIB>:exists ?? (RAKULIB => %*ENV<RAKULIB>) !! ()), |(%*ENV<LAWS_Z3>:exists ?? (LAWS_Z3 => %*ENV<LAWS_Z3>) !! ()),
              |(%*ENV<LAWS_CVC5>:exists ?? (LAWS_CVC5 => %*ENV<LAWS_CVC5>) !! ());
    if $method eq 'bwrap' {
        # a minimal file system: Rakudo, the solvers, the project and the
        # library directories (read-only), the private directory; nothing
        # else exists inside (no other program can be started)
        my @solvers = <z3 cvc5>.map(-> $b { %*ENV<PATH>.split(':').map(*.IO.add($b)).first(*.x) }).grep(*.defined).map(*.resolve);
        my @x = $raku, |$prefix.add('bin').dir.grep(*.basename eq 'moar'), |$prefix.add('lib').dir.grep(*.basename.starts-with('libmoar')), |@solvers;
        return (bwrap-command(($raku.Str, |@argv), $real, :ro(@reads.unique(:as(*.Str))), :exec(@x)), %env, $real);
    }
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
    (['/usr/bin/sandbox-exec', '-f', $real.add('profile.sb').Str, $raku.Str, |@argv], %env, $real)
}
