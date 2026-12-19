#| Report formatting (human-readable and versioned JSON).
use JSON::Fast;
use Laws::Diagnostic;
use Laws::Verifier;
use Laws::Semantics;
unit module Laws::Report;

our constant SCHEMA = 'laws-report/1';
our constant VERSION = '0.1.0';
our constant STATES = <PROVEN REFUTED UNKNOWN UNSUPPORTED TIMEOUT VACUOUS ERROR CANCELLED>;

#| Strict policy: every discovered law and lemma must be PROVEN and there
#| must be no project-level errors.
our sub overall-status(@results, @project-diagnostics, Bool :$laws-expected = True --> Str) is export {
    return 'ERROR' if @project-diagnostics.first(*.severity eq 'error');
    return 'NO-LAWS' if !@results && $laws-expected;
    @results.all.status eq 'PROVEN' ?? 'PASS' !! 'FAIL'
}

our sub trust-summary(Str $solver --> Hash) is export {
    %( level => 'solver-trusted',
       description => 'established by SMT refutation; trusted: RakuAST frontend, semantic foundation, VC generation, solver',
       solver => $solver, foundation => Laws::Semantics::VERSION, rakudo => $*RAKU.compiler.version.Str,
       independent-check => False )
}

our sub json-report(@results, @diag, %info --> Str) is export {
    my %doc = schema => SCHEMA, verifier => %( name => 'laws', version => VERSION ),
        status => overall-status(@results, @diag, :laws-expected(%info<laws-expected> // True)),
        policy => %info<policy> // %( name => 'strict', required => 'every discovered law and lemma is PROVEN' ),
        backend => %info<backend> // {}, trust => %info<trust> // {},
        limits => %info<limits> // {},
        summary => %( total => @results.elems, |STATES.map({ $_ => +@results.grep(*.status eq $_) }) ),
        results => @results.map(*.Hash).Array,
        diagnostics => @diag.map(*.Hash).Array,
        time => (%info<time> // 0).Num.round(0.001);
    to-json(%doc, :sorted-keys)
}

our sub human-report(@results, @diag, %info --> Str) is export {
    my @lines;
    my $w = ([max] 10, |@results.map(*.identity.chars)) + 2;
    for @results -> $r {
        my $how = $r.status eq 'PROVEN' ?? $r.strategy !! '';
        $how ~= ' (cached)' if $r.cached;
        @lines.push: sprintf("%-11s %-{$w}s %s", $r.status, $r.identity, $how).trim-trailing;
        if $r.status ne 'PROVEN' {
            for $r.diagnostics -> $d { @lines.push: '    ' ~ $d.gist.subst("\n", "\n    ", :g) }
            if $r.counterexample -> %c {
                @lines.push: "    counterexample: " ~ %c<values>.sort(*.key).map({ "\${.key} = {.value.raku}" }).join(', ');
                @lines.push: "      law:        {%c<expected>}";
                @lines.push: "      evaluates:  {%c<evaluated>}";
                @lines.push: "      checked by: {%c<confirmation>}";
                @lines.push: "      reproduced: {%c<reproduction>}";
            }
        }
    }
    for @diag -> $d { @lines.push: $d.gist }
    my $ok = +@results.grep(*.status eq 'PROVEN');
    my $bad = @results - $ok;
    @lines.push: '';
    @lines.push: "$ok {$ok == 1 ?? 'law' !! 'laws'} established.";
    @lines.push: "$bad unresolved.";
    my $errors = +@diag.grep(*.severity eq 'error');
    @lines.push: "$errors project error{$errors == 1 ?? '' !! 's'}." if $errors;
    @lines.push: "Result: " ~ overall-status(@results, @diag, :laws-expected(%info<laws-expected> // True));
    if !@results && (%info<laws-expected> // True) {
        @lines.push: "No laws were found: verification cannot succeed without specifications.";
    }
    with %info<trust> {
        @lines.push: "Trust: {.<level>} ({.<solver>}; foundation {.<foundation>}; Rakudo {.<rakudo>}); not independently checked.";
    }
    my @lean = @results.grep({ .status eq 'PROVEN' && .trust ne 'solver' });
    if @lean {
        @lines.push: "Lean: {+@lean} established {@lean == 1 ?? 'law rests' !! 'laws rest'} on Lean proofs (proofs/*.lean), trusting the Lean kernel and "
            ~ "Laws::Lean's translation of laws into Lean statements.";
    }
    @lines.join("\n")
}
