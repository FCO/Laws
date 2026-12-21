#| The `laws` command-line interface.
use JSON::Fast;
use Laws::IR;
use Laws::Diagnostic;
use Laws::Frontend;
use Laws::ProofEngine;
use Laws::Verifier;
use Laws::Report;
use Laws::Reproduce;
use Laws::Semantics;
use Laws::Cache;
use Laws::Manifest;
use Laws::Evidence;
use Laws::Certificate;
use Laws::Lean;
unit module Laws::CLI;

class Session is export {
    has IO::Path $.root;
    has Project $.project;
    has Engine $.engine;
    has Verifier $.verifier;
    has %.options;

    method open(IO() $root, *%options --> Session) {
        my $project = Project.load($root, :lib(%options<lib> // ()), :use-installed(%options<installed> // True));
        my $limits = Limits.new(|(:timeout(%options<timeout>.Real) if %options<timeout>));
        # certificates (local and installed) as replay hints: they save the
        # proof search, never the solving (Laws::ProofEngine %.hints)
        my %hints = %options<hints> ?? certificate-hints($root) !! %();
        my $engine = Engine.new(:defs($project.definitions), :$limits, :keep-smt(so %options<keep-smt>), :%hints);
        my %vo = :$project, :$engine, :use-lean(%options<lean> // True);
        %vo<reproduce> = -> $ti, %v { reproduce($project, $ti, %v) } if %options<reproduce> // True;
        if %options<cache> {
            my $c = %options<cache>;
            %vo<cache-lookup> = -> $id, $key { $c.lookup($id, $key) };
            %vo<cache-store>  = -> $id, $key, $r { $c.store($id, $key, $r) };
            %vo<key-material> = -> $ti, @deps, $v { $c.key-material($ti, @deps, $v, $engine) };
        }
        my $verifier = Verifier.new(|%vo);
        %options<cache>.verifier = $verifier if %options<cache>;
        self.bless(:root($root), :$project, :$engine, :$verifier, :%options)
    }

    method diagnostics() {
        (|$!project.diagnostics, |$!project.law-units.values.map(*.diagnostics).flat,
         |$!project.proof-units.values.map(*.diagnostics).flat,
         |self!orphan-proofs, |self!module-diagnostics,
         |check-manifest($!project, $!root.add('laws.lock')),
         |($!verifier.results ?? check-evidence(self) !! ())).unique(:as({ .message })).List
    }
    method !module-diagnostics() {
        # modules that could not be analysed at all (imports are reported
        # by the importing unit, at the use statement)
        $!project.modules.values.grep({ !.ok && .diagnostics.first(*.code ne 'module-not-found') })
            .map(*.diagnostics).flat.unique(:as(*.message)).List
    }
    method !orphan-proofs() {
        my @d;
        for $!project.proof-units.values -> $u {
            my $lu = $!project.law-units{$u.name};
            for $u.proofs.values -> $pd {
                my $known = ($lu && $lu.theorems.first(*.decl.name eq $pd.name)) || $u.theorems.first(*.decl.name eq $pd.name);
                @d.push: Diagnostic.new(:code<orphan-proof>, :loc($pd.loc),
                    :message("proof {$pd.name} has no target: no law or lemma {$u.name}::{$pd.name}")) unless $known;
            }
        }
        @d
    }

    method select(:$unit, :$law --> List) {
        my %th = $!project.theorems;
        my @ids = %th.keys.sort;
        # law libraries are verified as far as the project relies on them
        @ids = @ids.grep({ $!project.is-project-unit(%th{$_}.unit) }) unless $unit;
        @ids = @ids.grep({ %th{$_}.unit eq $unit }) if $unit;
        @ids = @ids.grep({ %th{$_}.decl.name eq $law || $_ eq $law }) if $law;
        @ids
    }

    method check(:$unit, :$law --> List) {
        my @ids = self.select(:$unit, :$law);
        # verify everything those depend on in dependency order (verify-all
        # handles lemma-first ordering); results for the selection only
        $!verifier.verify-all(:only(@ids));
        @ids.map({ $!verifier.results{$_} }).List
    }

    method info(Duration :$time --> Hash) {
        my $solver = try $!engine.solver-identity;
        %( backend => %( name => 'z3', identity => $solver // 'unavailable', interface => 'SMT-LIB 2.6 over a persistent process' ),
           trust => trust-summary($solver // 'unavailable'), limits => $!engine.limits.Hash,
           policy => %( name => 'strict', required => 'every discovered law and lemma is PROVEN; no project errors' ),
           time => $time // 0 )
    }
    method close() { $!engine.close }
}

sub find-theorem(Session $s, Str $name) {
    my %th = $s.project.theorems;
    %th{$name} // %th.values.first({ .decl.name eq $name })
        // die "no law or lemma named '$name' (try: laws list)";
}

our sub cmd-check(Session $s, :$unit, :$law, :$format = 'human' --> Int) is export {
    my $t0 = now;
    my @r = $s.check(:$unit, :$law);
    my @d = $s.diagnostics;
    my %info = $s.info(:time(now - $t0));
    %info<laws-expected> = True;
    if ($unit || $law) && !@r {
        @d.push: Diagnostic.new(:code<no-match>, :message("no law matches {$unit // ''} {$law // ''}".trim));
    }
    say $format eq 'json' ?? json-report(@r, @d, %info) !! human-report(@r, @d, %info);
    note "{$s.engine.replayed} obligation(s) proved by replaying certificate queries (re-solved here; the proof search was skipped)"
        if $format eq 'human' && $s.engine.replayed;
    my $st = overall-status(@r, @d);
    $st eq 'PASS' ?? 0 !! $st eq 'NO-LAWS' ?? 2 !! 1
}

our sub cmd-list(Session $s, :$format = 'human' --> Int) is export {
    my %th = $s.project.theorems;
    if $format eq 'json' {
        say to-json(%( schema => 'laws-list/1', theorems => %th.keys.sort.map({ my $t = %th{$_};
            %( identity => $_, kind => $t.kind, exported => $t.decl.exported, location => $t.decl.loc.Hash,
               supported => !$t.problem.defined ) }).Array ), :sorted-keys);
        return 0;
    }
    for %th.keys.sort -> $id {
        my $t = %th{$id};
        say sprintf("%-6s %-45s %s%s", $t.kind, $id, $t.decl.loc, $t.decl.exported ?? '  (exported)' !! '');
    }
    0
}

our sub cmd-search(Session $s, Str $term --> Int) is export {
    my %th = $s.project.theorems;
    my @hits = %th.keys.sort.grep({ $_.fc.contains($term.fc) || %th{$_}.decl.body.fc.contains($term.fc) });
    say "{%th{$_}.kind.fmt('%-6s')} $_  —  {%th{$_}.decl.body.trim.subst(/\s+/, ' ', :g)}" for @hits;
    @hits ?? 0 !! 1
}

our sub cmd-explain(Session $s, Str $name --> Int) is export {
    my $ti = find-theorem($s, $name);
    $s.verifier.verify-all;
    my $r = $s.verifier.results{$ti.identity};
    say "{$ti.kind} {$ti.identity}  ({$ti.decl.loc})";
    say "  statement: ({$ti.decl.signature.trim.subst(/\s+/, ' ', :g)}) {$ti.decl.body.trim.subst(/\s+/, ' ', :g)}";
    say "  logical form: {$ti.theorem.proposition.Str}" if $ti.theorem;
    say "  status: {$r.status}   strategy: {$r.strategy}";
    say "  relies on definitions: {$r.definitions.join(', ') || 'none'}";
    say "  relies on theorems: {$r.theorems.join(', ') || 'none'}";
    say "  obligations:";
    for $r.outcomes -> $o {
        say "    [{$o.status}] {$o.goal.kind}: {$o.goal.description}" ~ ($o.detail ?? " — {$o.detail}" !! '');
        say "        strategies: {$o.strategies.join(' → ')}" if $o.strategies;
        say "        used: {$o.used-facts.join(', ')}" if $o.used-facts;
    }
    say "  ", .gist for $r.diagnostics;
    0
}

our sub cmd-graph(Session $s, Str $name, :$format = 'text' --> Int) is export {
    my $ti = find-theorem($s, $name);
    # only this law and what its graph reaches is verified (verify
    # verifies a theorem's dependencies first), not the whole project
    my %seen;
    my sub show(Str $id, Int $depth) {
        my $r = $s.project.theorems{$id}:exists ?? $s.verifier.verify($id) !! $s.verifier.results{$id};
        say ('  ' x $depth) ~ "$id [{$r ?? $r.status !! $id.starts-with('foundation::') ?? 'foundation' !! '?'}]";
        return if %seen{$id}++;
        return unless $r;
        for $r.theorems -> $t { show($t, $depth + 1) }
        for $r.definitions -> $d { say ('  ' x ($depth + 1)) ~ "def $d" ~ ($s.project.definitions{$d}.?recursive ?? ' (recursive)' !! '') }
    }
    show($ti.identity, 0);
    0
}

our sub cmd-dump-ir(Session $s, Str $name --> Int) is export {
    my $ti = find-theorem($s, $name);
    without $ti.theorem { say $ti.problem.gist; return 1 }
    say "; theorem";
    say $ti.theorem.sexpr.&{ use SExpression; serialize-sexpr($_) };
    my %defs = $s.project.definitions;
    for dependencies($ti.theorem.proposition).keys.sort -> $d {
        say "; definition";
        say %defs{$d} ?? %defs{$d}.sexpr.&{ use SExpression; serialize-sexpr($_) } !! "; $d unsupported";
    }
    0
}

#| Export a law (and the definitions it uses) to Lean 4; with :check,
#| have Lean check the definitions and the statement and try its
#| automation.  Never changes the law's status (Laws::Lean).
our sub cmd-export-lean(Session $s, Str $name, Str :$output, Bool :$check --> Int) is export {
    my $ti = find-theorem($s, $name);
    without $ti.theorem { say $ti.problem.gist; return 1 }
    my $x = Exporter.new(:defs($s.project.definitions), :measure(-> $id {
        my %a = $s.verifier.admissibility($id);
        %a<status> eq 'PROVEN' ?? %a<measure> !! Nil
    }));
    my ($src, $code) = '', 0;
    if $check {
        my $r = check-with-lean($x, $ti.theorem);
        $src = $r.source;
        note "{$ti.identity}: {$r.status}" ~ ($r.detail ?? " -- {$r.detail}" !! '');
        $code = $r.status eq 'LEAN-PROVED' | 'STATED' ?? 0 !! 1;
    }
    else {
        $src = try $x.file($ti.theorem);
        without $src { note $!.message; return 1 }
    }
    with $output { .IO.spurt($src) } else { print $src if $src }
    $code
}

our sub cmd-dump-smt(Session $s, Str $name --> Int) is export {
    my $ti = find-theorem($s, $name);
    $s.verifier.verify-all;
    my $r = $s.verifier.results{$ti.identity};
    for $r.outcomes -> $o {
        say "; ==== {$o.goal.kind}: {$o.goal.description} => {$o.status}";
        say $o.smt || '; (closed without a solver query)';
    }
    0
}

#| The project cache unless disabled.
our sub cache(Str $root, Bool $disabled) is export { $disabled ?? Nil !! Cache.for-project($root.IO) }

our sub cmd-cache-clear(IO::Path $root --> Int) is export {
    my $n = Cache.for-project($root).clear;
    say "removed $n cached result{$n == 1 ?? '' !! 's'}";
    0
}

#| Poll source files and re-run check on change.
our sub cmd-watch(IO::Path $root, Real :$timeout, Real :$interval = 1 --> Int) is export {
    my sub snapshot() {
        my %m;
        my @todo = <lib laws proofs resources>.map({ $root.add($_) }).grep(*.d);
        while @todo {
            my $d = @todo.shift;
            for $d.dir -> $e {
                next if $e.basename.starts-with('.');
                if $e.d { @todo.push: $e } elsif $e.extension eq any(<rakumod rakulaw rakuproof>) { %m{$e.absolute} = $e.modified }
            }
        }
        %m
    }
    my %last;
    loop {
        my %now = snapshot();
        if %now !eqv %last {
            %last = %now;
            say "\n=== laws check ({DateTime.now.hh-mm-ss}) ===";
            my $s = Session.open($root, :$timeout, :cache(Cache.for-project($root)));
            cmd-check($s);
            $s.close;
        }
        sleep $interval;
    }
}

#| Record every current law as protected (laws.lock).
our sub cmd-protect(IO::Path $root --> Int) is export {
    my $p = Project.load($root, :use-installed);
    my $n = write-manifest($p, $root.add('laws.lock'), ensure-protect-key());
    say "protected $n law{$n == 1 ?? '' !! 's'} in laws.lock";
    0
}

#| Write the evidence document of the project's exported, established
#| theorems (META6 "laws-evidence", default resources/laws/EVIDENCE.json).
our sub cmd-evidence(Session $s, Str :$output --> Int) is export {
    my %doc = evidence-document($s);
    my $rel = $output // $s.project.meta<laws-evidence> // 'resources/laws/EVIDENCE.json';
    my $f = $rel.IO.is-absolute ?? $rel.IO !! $s.root.add($rel);
    $f.parent.mkdir;
    $f.spurt(to-json(%doc, :sorted-keys) ~ "\n");
    say "wrote {%doc<theorems>.elems} theorem(s) to {$f.relative($s.root)}";
    say "note: evidence is a cross-check for importers, never a proof; add \"laws-evidence\": \"$rel\" and the file to META6 resources"
        unless $s.project.meta<laws-evidence>;
    0
}

#| Write .rakucert certificates for established theorems (and the theorems
#| and foundation lemmas their queries assume) under certs/.
our sub cmd-certify(Session $s, :$unit, :$law --> Int) is export {
    my @ids = $s.select(:$unit, :$law);
    $s.verifier.verify-all(:only(@ids));
    my %certs = certify($s, @ids);
    my $bad = 0;
    for %certs.sort(*.key) -> (:key($id), :value(%c)) {
        if %c<error> { note "$id: not certified: {%c<error>}"; $bad++ if $id ∈ @ids.Set; next }
        my $f = certificate-file($s.root, $id);
        $f.parent.mkdir;
        $f.spurt(to-json(%c, :sorted-keys) ~ "\n");
        my @smt = %c<obligations>.grep(*.<method> eq 'smt');
        my %by = @smt.map({ |.<results>.grep(*.value eq 'unsat').map(*.key) }).Bag;
        say "$id: {$f.relative($s.root)} ({%c<obligations>.elems} obligation(s), {@smt.elems} solver queries; "
            ~ "unsat by: {%by.sort.map({ "{.key} {.value}/{@smt.elems}" }).join(', ') || '-'}; "
            ~ "proof-checked: {@smt.grep(*.<proof>).elems}/{@smt.elems})";
    }
    $bad ?? 1 !! 0
}

#| Validate certificates against the current sources, re-solving every
#| query independently.  Exit 0 only if every certificate is VALID.
our sub cmd-verify(Session $s, @files, :$format = 'human' --> Int) is export {
    my @f = @files ?? @files.map(*.IO) !! ($s.root.add('certs').e ?? $s.root.add('certs').dir(:test(*.ends-with('.rakucert'))).sort !! ());
    unless @f { note "no certificates found (run: laws certify)"; return 2 }
    my %certs = @f.map({ my %c = (try from-json(.slurp)) // %(); (%c<identity> // .basename) => %c });
    my @out;
    my %memo;
    for @f -> $file {
        my %c = (try from-json($file.slurp)) // %();
        my %v = %c ?? validate($s, %c, :%certs, :%memo) !! %( status => 'REJECTED', trust => 'none', reasons => ['not a JSON certificate'] );
        my %r = file => $file.relative($s.root), identity => %c<identity> // '?', |%v;
        @out.push: %r;
        # human format: each result as soon as it is known (a long run shows its progress)
        if $format ne 'json' {
            say "{%r<status>.fmt('%-8s')} {%r<identity>}  trust: {%r<trust>}";
            say "    $_" for %r<reasons>.list;
        }
    }
    if $format eq 'json' {
        say to-json(%( schema => 'laws-verify/1', certificates => @out,
            solvers => available-solvers().map({ .value }).List,
            checkers => available-checkers().map({ %( format => .key, identity => .value ) }).List ), :sorted-keys);
    } else {
        say "solvers: {available-solvers().map(*.value).join(', ')}; independent proof checkers: {available-checkers().map({ "{.value} ({.key} proofs)" }).join(', ') || 'none available'}";
    }
    @out.first(*.<status> ne 'VALID') ?? 1 !! 0
}
