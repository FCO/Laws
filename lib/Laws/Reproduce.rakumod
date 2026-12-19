#| Reproduce a counterexample against the actual implementation, in the
#| sandbox (Laws::Isolation).  The law is executed as an ordinary Raku
#| routine with the law's own signature, so Rakudo itself checks the
#| premises (types and where clauses) when the counterexample values are
#| bound, and the real modules compute the result.
use Laws::Isolation;
use Laws::Frontend;
use Laws::Semantics;
unit module Laws::Reproduce;

sub raku-literal($v --> Str) {
    given $v {
        when Bool { $v ?? 'True' !! 'False' }
        when Int  { $v.Str }
        when Str  { $v.raku }
        when FatRat { "FatRat.new({$v.numerator}, {$v.denominator})" }
        when Num {
            # exact: NaN, ±Inf, -0e0, or the shortest round-tripping repr
            $v.isNaN ?? 'NaN' !! $v == Inf ?? 'Inf' !! $v == -Inf ?? '-Inf' !! $v.raku
        }
        when Hash {
            # an IntHash / StrHash / BoolHash: a Hash composer of pairs
            '%(' ~ $v.sort(*.key).map({ "{.key.raku} => {raku-literal(.value)}" }).join(', ') ~ ')'
        }
        when Array {
            # an IntArray / BoolArray: an Array literal
            "[{$v.list.map(&raku-literal).join(', ')}]"
        }
        when Positional {
            # a List of Int/Bool: (), (x,), (x, y, ...)
            my @e = $v.list.map(&raku-literal);
            @e == 0 ?? '()' !! @e == 1 ?? "({@e[0]},)" !! "({@e.join(', ')})"
        }
        when TypeObject { $v.type }   # the type object itself: Int, Bool, FatRat, Num
        when ObjVal {
            # the default constructor with the public attributes (private
            # attributes always hold their defaults); the class is exported
            # by its module, so its short name is in scope
            my @attrs = %Laws::Semantics::CLASSES{$v.class}<attrs>.list;
            my $short = $v.class.split('::')[*-1];
            $short ~ '.new(' ~ @attrs.grep(*.public).map({ ":{.name}({raku-literal($v.fields{.name})})" }).join(', ') ~ ')'
        }
        default   { die "cannot reproduce value {$v.raku}" }
    }
}

#| Source of the trusted Laws::Types module, copied into the sandbox.
sub types-source(--> Str) {
    # a source tree (-Ilib), else the installed distribution (zef: the
    # file is stored under a hashed name, reached through the distribution)
    my $f = $?FILE.IO.parent.add('Types.rakumod');
    return $f.slurp if $f.f;
    with try $?DISTRIBUTION.content('lib/Laws/Types.rakumod') { return (try .open(:r).slurp(:close)) // Str }
    Str
}

#| Returns a human-readable reproduction status.
our sub reproduce(Project $p, TheoremInfo $ti, %values --> Str) is export {
    return 'not attempted: law contains quantifiers' if $ti.decl.body ~~ / << [exists|forall] >> /;
    # imports that name only a law unit (no module of that name) are not modules
    my @mods = $ti.imports.grep({ $p.module-file($_).defined || ($p.installed{$_}:exists) || !($p.law-units{$_}:exists) });
    for @mods -> $m {
        my $mi = $p.module($m);
        return "not attempted: module $m was not loaded from the project" unless $mi.ok && $mi.origin eq 'project';
    }
    my %files;
    for $p.modules.values.grep({ .ok && .origin eq 'project' }) -> $mi {
        my $f = $p.module-file($mi.name) // next;
        %files{'lib/' ~ $mi.name.subst('::', '/', :g) ~ '.rakumod'} = $f.slurp;
    }
    my @names = $ti.theorem.params.map(*.var.name);
    return 'not attempted: a parameter has no value in the counterexample' unless %values{all @names}:exists;
    my $args = @names.map({ raku-literal(%values{$_}) }).join(', ');
    my $types = types-source();
    return 'not attempted: the source of Laws::Types was not found' unless $types.defined;
    %files<lib/Laws/Types.rakumod> = $types;
    my $uses = ('Laws::Types', |@mods).map({ "use $_;" }).join("\n");
    my $program = qq:to/RAKU/;
        use lib 'lib';
        $uses
        sub LAWS-CHECK({$ti.decl.signature.trim}) \{ {$ti.decl.body.trim} \}
        my \$c = \\({$args});
        unless \&LAWS-CHECK.cando(\$c) \{ say "REJECTED"; exit 0 \}
        my \@w;
        my \$r = try \{ CONTROL \{ when CX::Warn \{ \@w.push: .message.lines.head; .resume \} \}; LAWS-CHECK(|\$c) \};
        if \$! \{ say "FAIL " ~ \$!.^name ~ ": " ~ \$!.message.lines.head \}
        elsif \@w \{ say "WARN " ~ \@w.head \}
        else \{ say \$r ?? 'TRUE' !! 'FALSE' \}
        RAKU
    my $res = run-isolated($program, :%files);
    given $res.status {
        when 'unavailable' { return "not attempted: {$res.err}" }
        when 'timeout' { return 'not reproduced: the implementation did not finish within the time limit' }
    }
    my $how = "against implementation ({isolation-method()} sandbox)";
    my $line = $res.out.lines.grep(/^ [TRUE|FALSE|FAIL|WARN|REJECTED]/).tail // '';
    # a missing hash key or an index past the end gives Any, which Raku
    # uses with a warning rather than failing: the precondition Laws checks
    return "confirmed $how: the law uses an undefined value (a missing key or an index out of range gives Any; Raku warned: {$line.substr(5)})"
        if $line.starts-with('WARN');
    return "confirmed $how: law evaluated to False" if $line eq 'FALSE';
    return "confirmed $how: {$line.substr(5)}" if $line.starts-with('FAIL');
    return "NOT reproduced $how: the values do not satisfy the law's signature in Raku (semantic mismatch; please report)"
        if $line eq 'REJECTED';
    return "NOT reproduced $how: the law evaluated to True (semantic mismatch; please report)" if $line eq 'TRUE';
    "not reproduced: execution failed ({$res.err.lines.grep(*.trim).head(2).join(' ') || 'no output'})"
}
