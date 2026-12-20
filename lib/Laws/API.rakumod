#| Programmatic interface for tools and coding agents (Milestone 9).
#|
#| Every function returns plain data: the same versioned documents that
#| the command line prints with --format=json (laws-report/1, laws-verify/1,
#| laws-list/1), so an agent sees exactly what a human sees.  Nothing here
#| can weaken a specification: protected laws (laws.lock) are checked as in
#| `laws check`, and there is deliberately no function to update the lock,
#| clear the cache, or change verification policy (docs/agents.md).
use JSON::Fast;
use Laws::CLI;
use Laws::Report;
use Laws::Cache;
use Laws::Certificate;
unit module Laws::API;

sub open-session(IO() $root, :$timeout, Bool :$cache, *%o) {
    Session.open($root, |(:$timeout if $timeout), :cache($cache ?? Cache.for-project($root) !! Nil), |%o)
}

#| Verify a project (or one unit / one law).  Returns the laws-report/1
#| document; `status` is PASS only if every selected law is PROVEN and the
#| project has no errors.
our sub check(IO() $root, Str :$unit, Str :$law, Real :$timeout, Bool :$cache = True --> Hash) is export {
    my $s = open-session($root, :$timeout, :$cache);
    LEAVE { $s.close if $s }
    my $t0 = now;
    my @r = $s.check(:$unit, :$law);
    my %info = $s.info(:time(now - $t0));
    %info<laws-expected> = True;
    from-json(json-report(@r, $s.diagnostics, %info))
}

#| The laws and lemmas of a project (laws-list/1).
our sub theorems(IO() $root --> Hash) is export {
    my $s = open-session($root, :!reproduce);
    LEAVE { $s.close if $s }
    my %th = $s.project.theorems;
    %( schema => 'laws-list/1', theorems => %th.keys.sort.map({ my $t = %th{$_};
        %( identity => $_, kind => $t.kind, exported => $t.decl.exported, location => $t.decl.loc.Hash,
           supported => !$t.problem.defined ) }).Array )
}

#| Validate certificates (laws-verify/1).  @files defaults to certs/*.rakucert.
our sub verify-certificates(IO() $root, @files = (), Real :$timeout --> Hash) is export {
    my $s = open-session($root, :$timeout, :!reproduce, :keep-smt);
    LEAVE { $s.close if $s }
    my @f = @files ?? @files.map(*.IO) !! ($root.add('certs').e ?? $root.add('certs').dir(:test(*.ends-with('.rakucert'))).sort !! ());
    my %certs = @f.map({ my %c = (try from-json(.slurp)) // %(); (%c<identity> // .basename) => %c });
    my %memo;
    my @out = @f.map: -> $file {
        my %c = (try from-json($file.slurp)) // %();
        my %v = %c ?? validate($s, %c, :%certs, :%memo) !! %( status => 'REJECTED', trust => 'none', reasons => ['not a JSON certificate'] );
        %( file => $file.relative($root), identity => %c<identity> // '?', |%v )
    };
    %( schema => 'laws-verify/1', certificates => @out, solvers => available-solvers().map(*.value).List,
       checkers => available-checkers().List )
}

#| The unresolved results of a report, with what is needed to make
#| progress: for each, its status, its diagnostics, the counterexample
#| (if REFUTED) and the capability the verifier lacks (if UNSUPPORTED).
our sub todo(%report --> List) is export {
    %report<results>.grep(*.<status> ne 'PROVEN').map({
        %( identity => .<identity>, status => .<status>,
           |(:counterexample(.<counterexample>) if .<counterexample>),
           diagnostics => (.<diagnostics> // []).map({ %( message => .<message>, |(:requires(.<capability>) if .<capability>),
                                                          |(:location(.<location>) if .<location>) ) }).List )
    }).List
}
