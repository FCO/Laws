#| Independent proof checking (Milestone 8): cvc5 produces a proof in its
#| CPC format and Ethos, a separate small checker, checks it against the
#| exact query.  See docs/certificates.md and experiments/m8/NOTES.md.
#|
#| Binding.  Ethos is run with --reference=<query>: every assumption of the
#| proof must be one of the query's assertions, so a proof of some other
#| (easier) problem is rejected.  --require-proof-of-false: the proof must
#| derive false, i.e. show the query unsatisfiable.
#|
#| Holes.  The CPC signature has a catch-all rule `trust` (marked :sorry)
#| for steps cvc5 cannot justify in detail; Ethos then prints "incomplete"
#| instead of "correct".  Only the exact answer "correct" counts.
#|
#| Checkable form.  Ethos's reference parser does not accept define-fun-rec.
#| By the SMT-LIB 2.6 semantics, (define-fun-rec f ((x S)) T b) is the
#| declaration of f together with the assertion (forall ((x S)) (= (f x) b));
#| the query is rewritten into that form (and :named annotations, options
#| and non-check-sat commands are dropped).  This rewriting is part of the
#| trusted computing base (docs/tcb.md); it is a few lines below.
use Digest::SHA256::Native;
use SExpression;
use SMT::LIB;
unit module Laws::ProofCheck;

our constant FORMAT = 'cpc';

sub ethos-path(--> Str)  { %*ENV<LAWS_ETHOS> // 'ethos' }
sub cvc5-path(--> Str)   { %*ENV<LAWS_CVC5> // 'cvc5' }
sub signature(--> IO::Path) {
    with %*ENV<LAWS_CPC> { return .IO }
    my @c = (%*ENV<HOME> // '').IO.add('.local/share/cvc5-1.5.0/cpc/Cpc.eo'),
            '/opt/homebrew/share/cvc5/cpc/Cpc.eo'.IO, '/usr/local/share/cvc5/cpc/Cpc.eo'.IO;
    @c.first(*.f) // IO::Path
}

sub run-capture(*@cmd, :$timeout = 60 --> Hash) {
    # a missing program is reported, not thrown on a scheduler thread
    my $exe = @cmd[0];
    return %( :exit(-1), :out(''), :err("cannot start $exe: not found") )
        unless ($exe.contains('/') ?? $exe.IO.x !! so %*ENV<PATH>.split(':').first({ .IO.add($exe).x }));
    my $p = Proc::Async.new(|@cmd);
    my ($out, $err) = '', '';
    $p.stdout.tap({ $out ~= $_ });
    $p.stderr.tap({ $err ~= $_ });
    my $done = try $p.start;
    return %( :exit(-1), :out(''), :err("cannot start {@cmd[0]}: {$!.message}") ) without $done;
    my $r = await Promise.anyof($done, Promise.in($timeout));
    unless $done {
        $p.kill(SIGKILL);
        try await $done;
        return %( :exit(-1), :$out, :err('timed out') );
    }
    %( :exit($done.result.exitcode), :$out, :$err )
}

#| Digest of the signature files (the whole CPC directory): part of the
#| checker's identity, recorded in certificates.
sub signature-digest(IO::Path $sig --> Str) {
    my @files = gather { my @d = $sig.parent; while @d { my $d = @d.shift; for $d.dir.sort -> $f { $f.d ?? @d.push($f) !! ($f.extension eq 'eo' && take $f) } } };
    sha256-hex(@files.sort.map({ .relative($sig.parent) ~ "\0" ~ .slurp }).join("\0"))
}

#| The independent checker, if installed: %( name, identity, signature,
#| signature-digest ), or Nil.
our sub checker() is export {
    state $c = do {
        my $sig = signature();
        my %v = run-capture(ethos-path(), '--show-config', :timeout(10));
        my $ver = %v<out>.lines.first(*.starts-with('This is ethos version')) // '';
        if $sig && $sig.f && $ver {
            %( name => 'ethos', identity => $ver.subst('This is ', '').subst(/'.'$/, ''), format => FORMAT,
               signature => $sig.Str, signature-digest => signature-digest($sig) )
        } else { Nil }
    };
    $c
}

#| The query in the form Ethos checks against (see the module comment).
our sub checkable-query(Str $smt --> Str) is export {
    my $D = SMT::LIB::DIALECT;
    my @cmds = parse-sexprs($smt.lines.grep({ !.trim.starts-with(';') }).join("\n"), :dialect($D));
    sub unname($n) {
        return $n unless $n ~~ SExpression::List;
        my @i = $n.items;
        return unname(@i[1]) if @i && @i[0] ~~ SExpression::Symbol && @i[0].name eq '!';
        SExpression::List.new(:items(@i.map(&unname)))
    }
    my @out = sx-list(sx-sym('set-logic'), sx-sym('ALL'));
    my $sat = 0;
    for @cmds -> $c {
        next unless $c ~~ SExpression::List;
        given $c.head-symbol {
            when 'set-option' | 'set-logic' | 'set-info' | 'get-unsat-core' | 'get-model' | 'get-value' | 'exit' | 'push' | 'pop' { }
            when 'check-sat' { $sat++ }
            when 'define-fun-rec' {
                my ($name, $params, $res, $body) = $c.items[1..4];
                my @ps = $params.items;
                @out.push: sx-list(sx-sym('declare-fun'), $name, sx-list(|@ps.map(*.items[1])), $res);
                my $app = @ps ?? sx-list($name, |@ps.map(*.items[0])) !! $name;
                my $eq = sx-list(sx-sym('='), $app, unname($body));
                @out.push: sx-list(sx-sym('assert'), @ps ?? sx-list(sx-sym('forall'), $params, $eq) !! $eq);
            }
            when 'define-funs-rec' {
                my @decls = $c.items[1].items;
                my @bodies = $c.items[2].items;
                for @decls -> $d {
                    my ($name, $params, $res) = $d.items;
                    @out.push: sx-list(sx-sym('declare-fun'), $name, sx-list(|$params.items.map(*.items[1])), $res);
                }
                for @decls Z @bodies -> ($d, $b) {
                    my ($name, $params) = $d.items;
                    my @ps = $params.items;
                    my $eq = sx-list(sx-sym('='), (@ps ?? sx-list($name, |@ps.map(*.items[0])) !! $name), unname($b));
                    @out.push: sx-list(sx-sym('assert'), @ps ?? sx-list(sx-sym('forall'), $params, $eq) !! $eq);
                }
            }
            when 'assert' { @out.push: sx-list(sx-sym('assert'), unname($c.items[1])) }
            default { @out.push: unname($c) }
        }
    }
    die "the query has {$sat} check-sat commands; exactly one is needed" unless $sat == 1;
    @out.push: sx-list(sx-sym('check-sat'));
    @out.map({ serialize-sexpr($_, :dialect($D)) }).join("\n") ~ "\n"
}

sub scratch(--> IO::Path) {
    my $d = $*TMPDIR.add("laws-proof-{$*PID}-{(^2**32).pick.base(16)}");
    $d.mkdir;
    $d
}

#| Check a CPC proof against a query.  Returns %( status => checked |
#| incomplete | rejected | unavailable, detail ).
our sub check-proof(Str $query, Str $proof, Real :$timeout = 120 --> Hash) is export {
    my $c = checker() // return %( status => 'unavailable', detail => 'no Ethos checker with a CPC signature is installed' );
    my $q = try checkable-query($query);
    return %( status => 'rejected', detail => "the query cannot be put in checkable form: {$!.message}" ) without $q;
    my $d = scratch();
    LEAVE { try { .unlink for $d.dir; $d.rmdir } }
    $d.add('query.smt2').spurt($q);
    $d.add('proof.cpc').spurt($proof);
    my %r = run-capture(ethos-path(), "--include={$c<signature>}", "--reference={$d.add('query.smt2')}",
        '--require-proof-of-false', $d.add('proof.cpc').Str, :$timeout);
    my $answer = %r<out>.lines.grep(*.trim).tail // '';
    return %( status => 'checked', detail => "{$c<identity>}: correct" ) if %r<exit> == 0 && $answer.trim eq 'correct';
    return %( status => 'incomplete', detail => "{$c<identity>}: the proof contains trusted (unchecked) steps" )
        if %r<exit> == 0 && $answer.trim eq 'incomplete';
    my $why = (%r<err> ~ "\n" ~ %r<out>).lines.first(*.starts-with('Error:')) // %r<err>.lines.head // $answer;
    %( status => 'rejected', detail => "{$c<identity>}: {$why.trim}" )
}

#| Ask cvc5 for a CPC proof of the query (in its checkable form) and check
#| it against that form.  Returns %( status, detail, proof?, premises? ).
#|
#| An unsatisfiable subset of the assertions is unsatisfiable together with
#| the rest, and Ethos checks every assumption of the proof against the
#| full query (--reference).  So when cvc5 cannot find a proof of the whole
#| query (quantified facts and definition axioms can make it loop), it is
#| asked for a proof that uses fewer assertions: first without the
#| quantified facts, then without any quantified assertion.  The proof is
#| always checked against the full query.
our sub prove(Str $query, Real :$timeout = 30 --> Hash) is export {
    return %( status => 'unavailable', detail => 'no Ethos checker with a CPC signature is installed' ) unless checker();
    my $full = try checkable-query($query);
    return %( status => 'rejected', detail => "the query cannot be put in checkable form: {$!.message}" ) without $full;
    my $nofacts = try checkable-query($query.lines.grep({ !.contains(':named fact!') }).join("\n"));
    my $noq = $full.lines.grep({ !.starts-with('(assert (forall') && !.starts-with('(assert (exists') }).join("\n") ~ "\n";
    my @tiers = ('all assertions' => $full), ('without the quantified facts' => $nofacts), ('without quantified assertions' => $noq);
    my %last;
    my %seen;
    for @tiers -> (:key($what), :value($q)) {
        next unless $q.defined;
        next if %seen{$q}++;
        my %p = proof-for($q, $timeout);
        unless %p<proof> { %last = %p; next }
        my %c = check-proof($query, %p<proof>, :timeout($timeout * 4));
        return %( |%c, proof => %p<proof>, premises => $what ) if %c<status> eq 'checked';
        %last = %c;
    }
    %last
}

sub proof-for(Str $q, Real $timeout --> Hash) {
    my $d = scratch();
    LEAVE { try { .unlink for $d.dir; $d.rmdir } }
    $d.add('query.smt2').spurt($q);
    my %r = run-capture(cvc5-path(), '--dump-proofs', '--proof-format-mode=cpc', '--proof-granularity=dsl-rewrite',
        '--proof-print-reference', "--tlimit={($timeout * 1000).Int}", $d.add('query.smt2').Str, :timeout($timeout + 10));
    my @l = %r<out>.lines;
    return %( status => 'no-proof', detail => "cvc5 answered {(@l.head // %r<err>.lines.head // 'nothing').trim}" )
        unless @l && @l[0].trim eq 'unsat';
    # the proof follows, wrapped in one pair of parentheses
    my @p = @l[1..*];
    return %( status => 'no-proof', detail => 'cvc5 printed no proof' ) unless @p >= 2 && @p[0].trim eq '(' && @p[*-1].trim eq ')';
    %( status => 'proof', proof => @p[1 .. *-2].join("\n") ~ "\n" )
}
