#| Project loading: discovery of implementation, law and proof units,
#| context-sensitive import resolution and extraction into IR.
#|
#| Imports are resolved by the verifier itself, never by loading modules:
#| `use M;` is removed from the analysed source and replaced by stub
#| declarations of M's exported routines (built from M's own analysed
#| signatures), so the compiler resolves calls to them without running any
#| of M's code.
use experimental :rakuast;
use JSON::Fast;
use Laws::IR;
use Laws::Diagnostic;
use Laws::Semantics;
use Laws::Frontend::Lexer;
use Laws::Frontend::Source;
use Laws::Frontend::Extract;
use Laws::Distribution;
unit module Laws::Frontend;

class ModuleInfo is export {
    has Str $.name is required;
    has Str $.file is required;
    has Str $.source-hash is required;
    has %.defs;              #= identity => Laws::IR::FunctionDef
    has %.unsupported;       #= identity => Diagnostic
    has %.exports;           #= name => identity
    has %.signature-text;    #= name => signature text (for stubs)
    has @.imports;           #= module names
    has @.diagnostics;       #= module-level problems (parse errors, pre-screen)
    has Bool $.ok = True;    #= False if the module could not be analysed at all
    has Str $.origin = 'project';   #= project | installed | path
    has %.classes;           #= identity => class/role analysis (Milestone 7)
    has %.class-exports;     #= name => identity of exported classes and roles
}

class TheoremInfo is export {
    has Str $.identity is required;
    has Str $.kind is required;
    has Laws::Frontend::Source::Decl $.decl is required;
    has Laws::IR::Theorem $.theorem;            #= undefined if unsupported
    has Diagnostic $.problem;
    has Str $.unit is required;
    has Str $.file is required;
    has Str @.imports;                          #= modules imported by the unit
}

class LawUnit is export {
    has Str $.name is required;
    has Str $.file is required;
    has Str $.kind is required;                 #= laws proofs
    has Str $.source-hash is required;
    has @.imports;
    has TheoremInfo @.theorems;
    has %.proofs;                               #= name => ProofDecl (proof units)
    has %.step-exprs;                           #= mangled => Expr info (proof units)
    has @.diagnostics;
    has Laws::Frontend::Source::UnitFile $.unit-file;
    has Str $.origin is rw = 'project';         #= project | library (a law library imported by the project)
    has Str $.dist is rw = '';                  #= distribution of a library unit ('' = Laws standard library)
    has $.evidence is rw;                       #= published evidence of the library's distribution, if any
}

sub unit-name-of(Str $src --> Str) {
    with $src ~~ / ^^ \s* 'unit' \s+ 'laws' \s+ (<[\w:-]>+) \s* ';' / { return ~$0 }
    Str
}

#| Law library directories shipped with Laws itself (the standard library
#| Laws::Core::*): the installed distribution's resources, or the source
#| tree when Laws is run from a checkout.
our sub stdlib-law-files(--> List) is export {
    my @files;
    for <Int Bool FatRat Num Str List Hash>.map({ "laws/Laws/Core/$_.rakulaw" }) -> $r {
        my $f = try %?RESOURCES{$r};
        $f = Nil unless $f ~~ Distribution::Resource | IO::Path | Str && (try $f.IO.f);
        $f //= $?FILE.IO.parent.parent.parent.add('resources').add($r);
        @files.push: $f.IO if $f.IO.f;
    }
    @files.List
}

class Project is export {
    has IO::Path $.root is required;
    has @.lib-dirs;
    has %.modules;          #= name => ModuleInfo
    has %.law-units;        #= name => LawUnit
    has %.proof-units;      #= name => LawUnit
    has @.diagnostics;
    has %.meta;
    has %!in-progress;
    has %.installed;        #= module name => %(source, file, dist) supplied by the distribution layer
    has %!law-unit-names;   #= law unit name => file (pre-scanned)
    has %!library-files;    #= law unit name => LibraryFile of an available law library (not part of the project)
    has @.library-files;    #= LibraryFile: standard library and installed distributions
    has Bool $.resolve-installed = False;   #= look up modules in installed distributions ($*REPO)

    #| Discover and load everything below the project root.
    method load(IO() $root, :@lib = (), :%installed = {}, :@library-files = (), Bool :$use-installed = False --> Project) {
        my %meta = $root.add('META6.json').e ?? from-json($root.add('META6.json').slurp) !! {};
        my @lib-dirs = (|@lib.map(*.IO), $root.add('lib')).grep(*.d);
        my @lf = |stdlib-law-files().map({ LibraryFile.new(:unit(unit-name-of(.slurp) // ''), :kind<laws>, :source(.slurp),
                                                           :file("Laws(stdlib)/{.basename}"), :path(.absolute)) }),
                 |@library-files;
        @lf.append: installed-law-files() if $use-installed;
        my $p = self.bless(:root($root), :@lib-dirs, :%meta, :%installed, :library-files(@lf), :resolve-installed($use-installed));
        $p!discover;
        $p
    }

    method !law-files(Str $kind --> List) {
        my $ext = $kind eq 'laws' ?? 'rakulaw' !! 'rakuproof';
        my @dirs = ($!root.add($kind), $!root.add('resources').add($kind)).grep(*.d);
        my @files;
        for @dirs -> $d { @files.append: find-files($d, $ext) }
        # META6 provides-laws / provides-proofs may name files elsewhere
        my $key = $kind eq 'laws' ?? 'provides-laws' !! 'provides-proofs';
        with %!meta{$key} { @files.append: .values.map({ $!root.add($_) }).grep(*.f) }
        @files.unique(:as(*.absolute)).sort(*.Str).List
    }

    method !discover() {
        my %seen;
        # law unit names, so that `use X;` in a law file may import the
        # laws of unit X even when there is no module X
        my $own = set self!law-files('laws').map(*.absolute);
        for self!law-files('laws') -> $f {
            with $f.slurp ~~ / ^^ \s* 'unit' \s+ 'laws' \s+ (<[\w:-]>+) \s* ';' / { %!law-unit-names{~$0} = $f }
        }
        # law libraries: units the project may import (loaded on demand)
        for @!library-files.grep(*.kind eq 'laws') -> $f {
            next if $f.path && $f.path ∈ $own;    # the project is that library itself
            next unless $f.unit;
            next if %!law-unit-names{$f.unit}:exists && !(%!library-files{$f.unit}:exists);   # the project's own unit
            %!library-files{$f.unit} //= $f;
            %!law-unit-names{$f.unit} //= $f.file;
        }
        for self!law-files('laws') -> $f {
            my $u = self!load-unit($f, 'laws');
            next unless $u;
            if %!law-units{$u.name}:exists {
                @!diagnostics.push: Diagnostic.new(:code<duplicate-unit>,
                    :message("law unit {$u.name} is declared twice: {%!law-units{$u.name}.file} and {$f}"), :loc($u.unit-file.loc));
                next;
            }
            if %!library-files{$u.name}:exists && $u.name.starts-with('Laws::Core') {
                @!diagnostics.push: Diagnostic.new(:code<reserved-unit>,
                    :message("law unit name {$u.name} is reserved for the Laws standard library"), :loc($u.unit-file.loc));
                next;
            }
            %!law-units{$u.name} = $u;
        }
        # imported law libraries, transitively
        my @pending = %!law-units.values.map(*.imports).flat;
        while @pending {
            my $m = @pending.shift;
            next if %!law-units{$m}:exists;
            my $f = %!library-files{$m} // next;
            my $u = self!load-unit-source($f.source, $f.file, 'laws') // next;
            $u.origin = 'library';
            $u.dist = $f.dist;
            $u.evidence = $f.evidence;
            %!law-units{$u.name} = $u;
            @pending.append: $u.imports;
        }
        for self!law-files('proofs') -> $f {
            my $u = self!load-unit($f, 'proofs');
            next unless $u;
            if %!proof-units{$u.name}:exists {
                @!diagnostics.push: Diagnostic.new(:code<duplicate-unit>,
                    :message("proof unit {$u.name} is declared twice: {%!proof-units{$u.name}.file} and {$f}"), :loc($u.unit-file.loc));
                next;
            }
            %!proof-units{$u.name} = $u;
        }
        self!extract-proof-units;
    }

    # ------------------------------------------------------------ modules ----

    method module-file(Str $name --> IO::Path) {
        with %!meta<provides>{$name} { my $f = $!root.add($_); return $f if $f.f }
        my $rel = $name.subst('::', '/', :g) ~ '.rakumod';
        for @!lib-dirs -> $d { my $f = $d.add($rel); return $f if $f.f }
        IO::Path
    }

    #| Analyse (once) the module with the given name.
    method module(Str $name --> ModuleInfo) {
        return %!modules{$name} if %!modules{$name}:exists;
        my ($src, $file, $origin);
        with self.module-file($name) { $src = .slurp; $file = .relative($!root); $origin = 'project' }
        orwith %!installed{$name} { $src = .<source>; $file = .<file>; $origin = 'installed' }
        orwith ($!resolve-installed ?? installed-module($name) !! Hash) { $src = .<source>; $file = .<file>; $origin = 'installed' }
        without $src {
            return %!modules{$name} = ModuleInfo.new(:$name, :file('<not found>'), :source-hash(''), :!ok,
                :diagnostics(Diagnostic.new(:code<module-not-found>,
                    :message("module $name not found in {@!lib-dirs.map(*.Str).join(', ') || 'no lib dirs'} or installed distributions"))));
        }
        if %!in-progress{$name} {
            return ModuleInfo.new(:$name, :$file, :source-hash(''), :!ok,
                :diagnostics(Diagnostic.new(:code<import-cycle>, :message("circular module imports involving $name"))));
        }
        %!in-progress{$name} = True;
        LEAVE %!in-progress{$name}:delete;
        %!modules{$name} = analyse-module($name, $src, $file, self, :$origin)
    }

    #| Stub declarations for the exports of the given modules, and the
    #| identity of every stub routine.
    method stubs-for(@modules, Bool :$law-context = False --> Hash) {
        my @stubs; my %ids; my @diag; my @class-stubs; my %class-ids; my %class-info;
        for @modules -> $m {
            # in law and proof files, `use X;` may name a law unit only
            next if $law-context && (%!law-unit-names{$m}:exists) && !self.module-file($m) && !(%!installed{$m}:exists)
                    && !($!resolve-installed && installed-module($m));
            my $mi = self.module($m);
            unless $mi.ok {
                @diag.append: $mi.diagnostics;
                next;
            }
            # classes must be declared before use: their stubs are inserted
            # at the top of the analysed source (lexical, empty: the
            # verifier never runs them, it uses the analysis below)
            for $mi.class-exports.sort(*.key) -> (:key($name), :value($id)) {
                @class-stubs.push: "my {$mi.classes{$id}<kind>} $name \{\}";
                %class-ids{$name} = $id;
            }
            %class-info{.key} = .value for $mi.classes;
            for $mi.exports.sort(*.key) -> (:key($name), :value($id)) {
                my $sig = $mi.signature-text{$name} // '';
                $sig = $sig.subst(/\s+/, " ", :g);
                $sig = "($sig)" unless $sig.starts-with("(");
                # an unsupported routine's signature may name types the law
                # unit cannot see; its calls are reported unsupported anyway
                $sig = '(|)' if $mi.unsupported{$id}:exists;
                @stubs.push: "sub $name$sig \{...\}";
                %ids{$name} = $id;
            }
        }
        %( :@stubs, :%ids, :@diag, :class-stubs(@class-stubs.join('; ') ~ (@class-stubs ?? '; ' !! '')), :%class-ids, :%class-info )
    }

    #| Map the class stubs of a compiled unit to the imported classes.
    method map-class-stubs(Mu $ast, Rewrite $rw, Context $ctx, %st) {
        $ctx.class-info{.key} = .value for %st<class-info>.pairs;
        for module-packages($ast) -> $c {
            my $o = (try $c.origin) // next;
            next unless $rw.in-edit($o.from);
            with %st<class-ids>{$c.name.canonicalize} -> $id { $ctx.classes{$_} = $id for type-keys($c) }
        }
    }

    # ---------------------------------------------------------- law units ----

    method !load-unit(IO::Path $f, Str $kind --> LawUnit) {
        self!load-unit-source($f.slurp, $f.relative($!root), $kind)
    }
    method !load-unit-source(Str $src, Str $file, Str $kind --> LawUnit) {
        my $uf = try {
            CATCH {
                when FrontendError { @!diagnostics.push: .diagnostic; return LawUnit }
                when Laws::Frontend::Lexer::LexError {
                    @!diagnostics.push: Diagnostic.new(:code<prescreen>, :message(.detail), :capability(.capability),
                        :loc(Laws::IR::Loc.new(:file($file), :line(.line), :column(.column))));
                    return LawUnit;
                }
            }
            $kind eq 'laws' ?? parse-law-file($src, :$file) !! parse-proof-file($src, :$file)
        };
        my $u = LawUnit.new(:name($uf.name), :$file, :$kind, :source-hash(sha($src)),
            :imports($uf.uses.map(*<module>)), :unit-file($uf), :proofs($uf.proofs.map({ .name => $_ }).Map),
            :step-exprs($uf.step-exprs.map({ .<mangled> => $_ }).Map));
        self!extract-unit($u) if $kind eq 'laws';
        $u
    }

    #| Compile a law/proof unit's generated source and extract its theorems.
    method !extract-unit(LawUnit $u, :%extra-stubs = {}, :$target-sigs = {}) {
        my $uf = $u.unit-file;
        my $rw = $uf.rewrite;
        my %st = self.stubs-for($u.imports, :law-context);
        my %ids = %st<ids>;
        if %st<diag> {
            # an import that cannot be resolved invalidates the whole unit:
            # report it at the use statement and extract nothing
            for $uf.uses -> %use {
                my $mi = %!modules{%use<module>} // next;
                next if $mi.ok;
                for $mi.diagnostics -> $d {
                    $u.diagnostics.push: Diagnostic.new(:code($d.code), :capability($d.capability),
                        :loc($d.loc && $d.loc.line ?? $d.loc !! %use<loc>),
                        :message("use {%use<module>}: {$d.message}"));
                }
            }
            for $uf.decls -> $d {
                $u.theorems.push: TheoremInfo.new(:identity("{$u.name}::{$d.name}"), :kind($d.kind), :decl($d),
                    :unit($u.name), :file($u.file), :imports($u.imports),
                    :problem(Diagnostic.new(:code<import>, :loc($d.loc),
                        :message("not verified: an import of unit {$u.name} could not be resolved"))));
            }
            return;
        }
        $rw.append($_) for %st<stubs>.list;
        $rw.insert(0, %st<class-stubs>) if %st<class-stubs>;
        # proof-step expressions are compiled against their target's signature
        for $u.step-exprs.values -> %e {
            my $sig = $target-sigs{%e<mangled>} // next;
            $rw.append("sub {%e<mangled>}($sig) \{ {%e<text>} \}");
        }
        my $ast = self!compile($rw, $u);
        return unless $ast.defined;
        my $ctx = Context.new(:rewrite($rw), :unit($u.name));
        self.map-class-stubs($ast, $rw, $ctx, %st);
        my @subs = module-routines($ast, $ctx, $u.name);
        for @subs -> $s {
            if $s.name eq any(<LAWS-EXISTS LAWS-FORALL LAWS-FORALL-IN>) { $ctx.subs{$s.ast.WHICH} = $s.name; next }
            with %ids{$s.name} {
                $ctx.subs{$s.ast.WHICH} = $_;
                $ctx.sub-results{$_} = self.result-type-of($_);
                with self.unsupported-definitions{$_} { $ctx.sub-problems{%ids{$s.name}} = .message }
            }
        }
        my %by-mangled = @subs.map({ .name => $_ });
        for $uf.decls -> $d {
            my $sk = %by-mangled{$d.mangled};
            my $identity = "{$u.name}::{$d.name}";
            unless $sk {
                $u.theorems.push: TheoremInfo.new(:$identity, :kind($d.kind), :decl($d), :unit($u.name), :file($u.file),
                    :problem(Diagnostic.new(:code<internal>, :message("declaration {$d.name} not found after compilation"), :loc($d.loc))));
                next;
            }
            # Extraction failures are recorded as problems; a theorem is only
            # recorded with its IR when extraction succeeded completely.
            # A law over a role is verified once for every analysed class
            # doing the role (each instance is a separate theorem).
            my @instances = %();
            my $role;
            my sub attempt(%inst, Str $iid) {
                my ($problem, $t);
                {
                    $t = extract-theorem($sk, $d, $iid, $ctx.scope(:provenance("{$d.kind}:$iid")).clone(:role-instance(%inst)), $u.name);
                    CATCH {
                        when RoleParam { $role = .role; $problem = Nil; $t = Nil }
                        when UnsupportedError { $problem = .diagnostic }
                        when Laws::IR::IRError { $problem = Diagnostic.new(:code<type-error>, :message(.detail), :loc(.loc)) }
                    }
                }
                ($problem, $t)
            }
            my ($problem, $t) = attempt(%(), $identity);
            if $role.defined && !$problem.defined && !$t.defined {
                my @classes = $ctx.class-info.values.grep({ .<kind> eq 'class' && $role ∈ .<roles>.list }).map(*.<id>).sort;
                unless @classes {
                    $u.theorems.push: TheoremInfo.new(:$identity, :kind($d.kind), :decl($d), :unit($u.name), :file($u.file), :imports($u.imports),
                        :problem(Diagnostic.new(:code<unsupported>, :loc($d.loc), :capability('role laws'),
                            :message("unsupported role law: no analysed class visible here does role $role (its laws are verified for each analysed class that does it)"))));
                    next;
                }
                for @classes -> $cid {
                    my $iid = "{$identity}[{$cid}]";
                    $role = Str;
                    my ($p2, $t2) = attempt(%($ctx.class-info.values.first({ .<id> eq $cid }).<roles>.map({ $_ => $cid })), $iid);
                    $p2 //= Diagnostic.new(:code<unsupported>, :loc($d.loc), :message("unsupported role law: more than one role-typed parameter")) if $role.defined;
                    $u.theorems.push: $p2.defined || !$t2.defined
                        ?? TheoremInfo.new(:identity($iid), :kind($d.kind), :decl($d), :unit($u.name), :file($u.file), :imports($u.imports),
                               :problem($p2 // Diagnostic.new(:code<internal>, :message("extraction of {$d.name} failed"), :loc($d.loc))))
                        !! TheoremInfo.new(:identity($iid), :kind($d.kind), :decl($d), :theorem($t2), :unit($u.name), :file($u.file), :imports($u.imports));
                }
                next;
            }
            if $problem.defined || !$t.defined {
                $u.theorems.push: TheoremInfo.new(:$identity, :kind($d.kind), :decl($d), :unit($u.name), :file($u.file),
                    :problem($problem // Diagnostic.new(:code<internal>, :message("extraction of {$d.name} failed"), :loc($d.loc))),
                    :imports($u.imports));
            } else {
                $u.theorems.push: TheoremInfo.new(:$identity, :kind($d.kind), :decl($d), :theorem($t), :unit($u.name),
                    :file($u.file), :imports($u.imports));
            }
        }
        # proof-step expressions
        for $u.step-exprs.kv -> $m, %e {
            my $sk = %by-mangled{$m} // next;
            my $ectx = $ctx.scope(:provenance("proof-step:{$u.name}"));
            my $r;
            {
                my @params = extract-signature($sk.ast.signature, $ectx);
                my @st = $sk.ast.body.statement-list.statements;
                if @st == 1 && plain-stmt(@st[0]) {
                    # a step expression is a proposition (have, cases) or a
                    # term (witness); keep whichever translation succeeds
                    my $e = @st[0].expression;
                    my $prop = try extract-prop($e, $ectx);
                    my $perr = $!;
                    my $expr = try extract-expr($e, $ectx);
                    if $prop.defined || $expr.defined {
                        $r = %( :params(@params.map(*.var)), :$prop, :$expr );
                    } else {
                        $perr.rethrow;
                    }
                } else {
                    %e<problem> = Diagnostic.new(:code<step>, :message('a proof step expression must be a single expression'), :loc(%e<loc>));
                }
                CATCH {
                    when UnsupportedError { %e<problem> = .diagnostic; $r = Nil }
                    when Laws::IR::IRError { %e<problem> = Diagnostic.new(:code<type-error>, :message(.detail), :loc(.loc)); $r = Nil }
                }
            }
            %e<ir> = $r if $r && !%e<problem>;
        }
    }

    method !compile(Rewrite $rw, $u) {
        my $src = $rw.result;
        my $ast = try compile-source($src);
        without $ast {
            my $e = $!;
            my $line = (try $e.line) // 0;
            my $loc = $line ?? $rw.loc(line-offset($src, $line)) !! Laws::IR::Loc.new(:file($u.file));
            my $msg = $e.message.lines.grep(*.trim).head // $e.^name;
            $u.diagnostics.push: Diagnostic.new(:code<compile-error>, :message("Raku compilation failed: $msg"), :$loc);
            return Nil;
        }
        $ast
    }

    method result-type-of(Str $identity --> Laws::IR::Type) {
        my ($m, $name) = $identity.rindex('::').&{ ($identity.substr(0, $_), $identity.substr($_ + 2)) };
        my $mi = self.module($m);
        with $mi.defs{$identity} { return .result }
        # an unsupported routine has no IR type: theorems calling it are
        # reported as depending on an unsupported definition
        Laws::IR::Type.new(:name('Unsupported'))
    }

    method !extract-proof-units() {
        for %!proof-units.values -> $u {
            # automatic association: proofs P <-> laws P
            my $lu = %!law-units{$u.name};
            my %sigs;
            for $u.proofs.values -> $pd {
                my $target = ($lu ?? $lu.theorems.first(*.decl.name eq $pd.name) !! Nil)
                          // $u.unit-file.decls.first(*.name eq $pd.name).&{ $_ ?? class { has $.decl }.new(:decl($_)) !! Nil };
                next unless $target;
                for $pd.steps -> $st {
                    for (|$st.expr-subs, |$st.base.map(*.expr-subs).flat, |$st.step.map(*.expr-subs).flat) -> $m {
                        %sigs{$m} = $target.decl.signature.subst(/\s+/, ' ', :g);
                    }
                }
            }
            # a proof unit sees its law unit's imports plus its own
            my @imports = (|($lu ?? $lu.imports !! ()), |$u.imports).unique;
            $u.imports.splice(0, *, @imports);
            self!extract-unit($u, :target-sigs(%sigs));
        }
    }

    #| All theorems (laws and lemmas), by identity.
    method is-project-unit(Str $unit --> Bool) {
        my $u = %!law-units{$unit} // %!proof-units{$unit} // return True;
        $u.origin eq 'project'
    }
    method theorems(--> Hash) {
        my %t;
        for (|%!law-units.values, |%!proof-units.values) -> $u {
            %t{.identity} = $_ for $u.theorems;
        }
        %t
    }
    #| All function definitions known to the project.
    method definitions(--> Hash) {
        my %d;
        for %!modules.values -> $m { %d{.key} = .value for $m.defs }
        %d
    }
    method unsupported-definitions(--> Hash) {
        my %d;
        for %!modules.values -> $m { %d{.key} = .value for $m.unsupported }
        %d
    }
}

sub ctv-of(Mu $d) { try $d.compile-time-value }

sub line-offset(Str $src, Int $line --> Int) {
    my $o = 0;
    for ^($line - 1) { $o = ($src.index("\n", $o) // return $src.chars) + 1 }
    $o
}

sub find-files(IO::Path $d, Str $ext --> List) {
    my @out;
    for $d.dir.sort -> $e {
        if $e.d { @out.append: find-files($e, $ext) }
        elsif $e.extension eq $ext { @out.push: $e }
    }
    @out.List
}

my $isolation-counter = 0;

#| Analyse one implementation module.
our sub analyse-module(Str $name, Str $src, Str $file, Project $p, Str :$origin = 'project' --> ModuleInfo) is export {
    my @diag;
    my @uses;
    my @t = try tokenize($src, :$file);
    without @t[0] {
        if $! ~~ Laws::Frontend::Lexer::LexError {
            return ModuleInfo.new(:$name, :$file, :source-hash(sha($src)), :!ok, :$origin,
                :diagnostics(Diagnostic.new(:code<prescreen>, :message($!.detail), :capability($!.capability),
                    :loc(Laws::IR::Loc.new(:$file, :line($!.line), :column($!.column))))));
        }
    }
    @uses = try prescreen(@t, :$file);
    if $! {
        my $e = $!;
        return ModuleInfo.new(:$name, :$file, :source-hash(sha($src)), :!ok, :$origin,
            :diagnostics(Diagnostic.new(:code<prescreen>, :message($e.detail), :capability($e.capability),
                :loc(Laws::IR::Loc.new(:$file, :line($e.line), :column($e.column))))));
    }
    my $rw = Rewrite.new(:$src, :$file);
    # `.AST` installs the module's package and exports into the process's
    # GLOBAL namespace.  Each analysis compiles the module under a fresh
    # private outer package, so analyses never see each other's symbols
    # (and re-analysing a changed module in the same process is clean).
    my @sig = @t.grep({ .kind ne 'ws' | 'comment' | 'pod' });
    my $hdr = (^(@sig - 2)).first({ @sig[$_].text eq 'unit' && @sig[$_ + 1].text eq 'module' });
    unless $hdr.defined && @sig[$hdr + 2].kind eq 'ident' {
        return ModuleInfo.new(:$name, :$file, :source-hash(sha($src)), :!ok, :$origin,
            :diagnostics(Diagnostic.new(:code<unsupported>, :capability('modules without a unit module declaration'),
                :message("module $name must be declared with 'unit module $name;'"), :loc(Laws::IR::Loc.new(:$file)))));
    }
    my $declared = @sig[$hdr + 2];
    unless $declared.text eq $name {
        return ModuleInfo.new(:$name, :$file, :source-hash(sha($src)), :!ok, :$origin,
            :diagnostics(Diagnostic.new(:code<module-name>,
                :message("file declares 'unit module {$declared.text}' but is loaded as module $name"),
                :loc(Laws::IR::Loc.new(:$file, :line($declared.line), :column($declared.column))))));
    }
    $rw.replace($declared.from, $declared.from + $declared.text.chars, "LAWS-ISOLATED{++$isolation-counter}::$name");
    my @imports;
    for @uses -> $u {
        # trusted foundation modules (Laws::Types) are really loaded; their
        # types are interpreted by identity (see Laws::Semantics)
        next if $u.module ∈ Laws::Semantics::TRUSTED-MODULES;
        $rw.blank($u.from, $u.to);
        @imports.push: $u.module;
    }
    my %st = $p.stubs-for(@imports);
    my %ids = %st<ids>;
    if %st<diag> {
        return ModuleInfo.new(:$name, :$file, :source-hash(sha($src)), :!ok, :$origin, :@imports, :diagnostics(%st<diag>.list));
    }
    $rw.append($_) for %st<stubs>.list;
    if %st<class-stubs> {
        my $semi = @sig[$hdr + 3];
        $rw.insert($semi.to, ' ' ~ %st<class-stubs>) if $semi && $semi.text eq ';';
    }
    my $gen = $rw.result;
    my $ast = try compile-source($gen);
    without $ast {
        my $e = $!;
        my $line = (try $e.line) // 0;
        my $loc = $line ?? $rw.loc(line-offset($gen, $line)) !! Laws::IR::Loc.new(:$file);
        return ModuleInfo.new(:$name, :$file, :source-hash(sha($src)), :!ok, :$origin, :@imports,
            :diagnostics(Diagnostic.new(:code<compile-error>, :message("Raku compilation failed: {$e.message.lines.grep(*.trim).head}"), :$loc)));
    }
    my $ctx = Context.new(:rewrite($rw), :unit($name));
    $p.map-class-stubs($ast, $rw, $ctx, %st);
    my @routines = module-routines($ast, $ctx, $name);
    my (%defs, %unsupported, %exports, %sigtext);
    my @own;
    # classes and roles (Milestone 7): analysed before routines, which may
    # use them in signatures
    my @own-classes = module-packages($ast).grep({ my $o = try .origin; $o.defined && !$rw.in-edit($o.from) });
    my @methods = analyse-classes(@own-classes, $ctx, $name);
    my %class-exports;
    for @own-classes -> $c {
        my $id = "{$name}::{$c.name.canonicalize}";
        %class-exports{$c.name.canonicalize} = $id if $ctx.class-info{$id}<exported>;
    }
    for @routines -> $r {
        if $rw.is-synthetic(($r.ast.origin // next).from) {
            with %ids{$r.name} {
                $ctx.subs{$r.ast.WHICH} = $_;
                $ctx.sub-results{$_} = $p.result-type-of($_);
            }
            next;
        }
        $ctx.subs{$r.ast.WHICH} = $r.identity;
        @own.push: $r;
        if $r.exported { %exports{$r.name} = $r.identity; %sigtext{$r.name} = $r.signature-text }
    }
    # declared return types first, so calls (including recursive ones) can be typed
    for @own -> $r {
        my $ret = $r.ast.signature.returns;
        next unless $ret.defined;
        my $base = $ret ~~ RakuAST::Type::Definedness ?? $ret.base-type.name.canonicalize !! ($ret.^can('name') ?? $ret.name.canonicalize !! '');
        $ctx.sub-results{$r.identity} = $base eq 'Bool' ?? Laws::IR::BoolT !! $base eq any(<Int UInt Nat>) ?? Laws::IR::IntT
            !! $base eq 'FatRat' ?? Laws::IR::FatRatT !! $base eq 'Num' ?? Laws::IR::NumT
            !! $base eq 'IntList' ?? ListT(Laws::IR::IntT) !! $base eq 'BoolList' ?? ListT(Laws::IR::BoolT)
            !! $base eq 'FatRatList' ?? ListT(Laws::IR::FatRatT) !! $base eq 'NumList' ?? ListT(Laws::IR::NumT)
            !! $base eq 'StrList' ?? ListT(Laws::IR::StrT) !! $base eq 'AsciiStr' ?? Laws::IR::StrT
            !! $base eq 'IntHash' ?? HashT(Laws::IR::IntT) !! $base eq 'StrHash' ?? HashT(Laws::IR::StrT)
            !! $base eq 'BoolHash' ?? HashT(Laws::IR::BoolT) !! Nil;   # provisional: extract-return checks the type by identity
        $ctx.sub-results{$r.identity}:delete unless $ctx.sub-results{$r.identity}.defined;
    }
    # extract in dependency order (callees without declared return types first)
    my %state;
    my sub run($r) {
        return if %state{$r.identity};
        %state{$r.identity} = 'busy';
        my $d = try {
            CATCH {
                when UnsupportedError { %unsupported{$r.identity} = .diagnostic; %state{$r.identity} = 'done'; return }
                when Laws::IR::IRError {
                    %unsupported{$r.identity} = Diagnostic.new(:code<type-error>, :message(.detail), :loc(.loc));
                    %state{$r.identity} = 'done'; return;
                }
            }
            extract-routine($r, $ctx)
        };
        if $d {
            %defs{$r.identity} = $d;
            $ctx.sub-results{$r.identity} //= $d.result;
        }
        %state{$r.identity} = 'done';
    }
    # routines without declared return types must be extracted before callers
    my %by-name = @own.map({ .identity => $_ });
    my sub visit($r, %seen = {}) {
        return if %state{$r.identity} || %seen{$r.identity}++;
        for find-callees($r.ast, $ctx) -> $c {
            next if $c eq $r.identity;
            visit(%by-name{$c}, %seen) if %by-name{$c}:exists && !$ctx.sub-results{$c};
        }
        run($r);
    }
    visit($_) for @own;
    # methods (their result types are declared, so order does not matter)
    for @methods -> $m {
        my $d = try {
            CATCH {
                when UnsupportedError { %unsupported{$m.identity} = .diagnostic; Nil }
                when Laws::IR::IRError { %unsupported{$m.identity} = Diagnostic.new(:code<type-error>, :message(.detail), :loc(.loc)); Nil }
            }
            extract-method($m, $ctx)
        };
        if $d {
            my $info = $ctx.class-info{$m.class};
            my %e := ($m.private ?? $info<private> !! $info<methods>){$m.name};
            if $d.result.same(%e<result>) { %defs{$m.identity} = $d }
            else {
                %unsupported{$m.identity} = Diagnostic.new(:code<type-error>, :loc($d.loc),
                    :message("{$m.identity} returns {$d.result} where {%e<result>} is declared"));
            }
        }
    }
    # a definition that calls an unsupported definition is itself unusable
    my $changed = True;
    while $changed {
        $changed = False;
        for %defs.kv -> $id, $d {
            for $d.callees -> $c {
                my $bad = %unsupported{$c} // ($c.starts-with("{$name}::") ?? Nil !! $p.unsupported-definitions{$c});
                if $bad {
                    %unsupported{$id} = Diagnostic.new(:code<unsupported-dependency>,
                        :message("{$id} calls {$c}, which is not supported: {$bad.message}"), :loc($d.loc));
                    %defs{$id}:delete; $changed = True; last;
                }
            }
        }
    }
    # record why unsupported methods cannot be used (callers report it)
    my %classes;
    for @own-classes -> $c {
        my $id = "{$name}::{$c.name.canonicalize}";
        my $info = $ctx.class-info{$id};
        for |$info<methods>.values, |$info<private>.values -> %e {
            next unless %e<id>;
            with %unsupported{%e<id>} { %e<problem> //= .message }
        }
        $info<decls>:delete;      # AST nodes are not needed (or meaningful) outside this analysis
        %classes{$id} = $info;
    }
    ModuleInfo.new(:$name, :$file, :source-hash(sha($src)), :%defs, :%unsupported, :%exports,
        :signature-text(%sigtext), :@imports, :$origin, :%classes, :%class-exports)
}

sub find-callees(Mu $ast, Context $ctx) {
    my @out;
    my sub go(Mu $n) {
        if $n ~~ RakuAST::Call::Name {
            my $r = try $n.resolution;
            with $r { with $ctx.subs{.WHICH} { @out.push: $_ } }
        }
        try $n.visit-children(&go);
    }
    go($ast.body);
    @out.unique
}

#| A law or lemma from its generated sub.
our sub extract-theorem($sk, $decl, Str $identity, Context $ctx, Str $unit --> Laws::IR::Theorem) is export {
    my $sub = $sk.ast;
    my @params = extract-signature($sub.signature, $ctx);
    my @st = $sub.body.statement-list.statements;
    my $conclusion;
    if @st > 1 {
        # statements, then the proposition (M9): the same statements as a
        # routine body (local bindings, mutation of local containers, loops)
        my $e = extract-body($sub, $ctx);
        $ctx.unsupported($sub, 'law body', "a law must state a Bool proposition; this body has type {$e.type}") unless $e.type.same(Laws::IR::BoolT);
        $conclusion = p-holds($e);
    } else {
        $ctx.unsupported($sub, 'law body', 'a law body must be a proposition') unless @st == 1;
        $ctx.unsupported(@st[0], 'law body', 'a law body must be an expression') unless @st[0] ~~ RakuAST::Statement::Expression;
        $ctx.unsupported(@st[0], 'law body', 'a statement modifier (if, unless, with, for, ...) changes the meaning of the law body; '
            ~ 'write the condition as a premise or with ??/!!') unless plain-stmt(@st[0]);
        $conclusion = extract-prop(@st[0].expression, $ctx);
    }
    my %sigs = prim-signatures();
    Laws::IR::Theorem.new(:$identity, :name($decl.name), :$unit, :kind($decl.kind), :@params,
        :premises(@params.map({ |.premises })), :$conclusion, :exported($decl.exported), :loc($decl.loc),
        :source-hash(sha($decl.source-text)))
}
