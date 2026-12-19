use experimental :rakuast;
use nqp;
sub smt-template(Str $t, *@vals) is export { "TEMPLATE<$t> VALUES<{@vals.raku}>" }
my role G {
    token term:sym<smt> {
        <sym> <.ws> '{' [ $<text>=[ <-[{}]>+ ] | '{' <.ws> <EXPR> <.ws> '}' ]* '}'
    }
}
my role A {
    method term:sym<smt>(Mu $/) {
        # In the RakuAST frontend the action receives the NQP cursor; walk
        # captures in source order using their positions.
        my $h := $/.hash;
        my @caps;
        for <text EXPR> -> $k {
            my $v := nqp::atkey($h, $k);
            next if nqp::isnull($v);
            if nqp::islist($v) { for nqp::hllize($v) -> $c { @caps.push: $k => $c } }
            else { @caps.push: $k => $v }
        }
        @caps = @caps.sort(*.value.from);
        my $buf = ''; my @exprs;
        for @caps -> $c {
            if $c.key eq 'text' { $buf ~= $c.value.Str }
            else { $buf ~= " ?interp-{@exprs.elems} "; @exprs.push($c.value.ast) }
        }
        $/.make: RakuAST::Call::Name.new(
            name => RakuAST::Name.from-identifier('smt-template'),
            args => RakuAST::ArgList.new(RakuAST::StrLiteral.new($buf), |@exprs));
    }
}
sub EXPORT() {
    $*LANG.define_slang('MAIN', $*LANG.slang_grammar('MAIN').^mixin(G), $*LANG.actions.^mixin(A));
    Map.new
}
