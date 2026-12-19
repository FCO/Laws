#| Concrete evaluation of IR on closed values, with the semantics of the
#| foundation, bounded by fuel.  Used to *validate* solver models before a
#| counterexample is reported; never used to establish a law.
use Laws::IR;
use Laws::Semantics;
unit module Laws::Eval;

#| A failed evaluation (Raku would produce a Failure / exception).
class Fail is export {
    has Str $.reason is required;
    has Laws::IR::Loc $.loc;
    #| True when Raku does not fail but yields a value outside the modelled
    #| semantics (e.g. Any for an index past the end of a list): such an
    #| evaluation can never confirm a counterexample.
    has Bool $.unmodelled = False;
    method gist() { "Failure: $!reason" ~ ($!loc ?? " at {$!loc}" !! '') }
}
#| Evaluation could not be completed (fuel exhausted, quantifier, ...).
class Undetermined is export {
    has Str $.reason is required;
    method gist() { "undetermined: $!reason" }
}

class OutOfFuel is Exception { method message() { 'out of fuel' } }

sub fail-reason(Str $op, @v --> Str) {
    return "index {@v[1]} is negative (X::OutOfRange)" if $op.starts-with('list.at') && @v[1] < 0;
    return "index {@v[1]} is past the end of a list of {@v[0].elems} element(s): Raku yields Any, a value outside the modelled semantics"
        if $op.starts-with('list.at');
    return "slice start {@v[1]} is negative (X::OutOfRange)" if $op.starts-with('list.drop');
    return "index {@v[1]} is negative (X::OutOfRange)" if $op.starts-with('list.store') && @v[1] < 0;
    return "assigning at index {@v[1]} of an Array of {@v[0].elems} element(s) leaves holes (Any): outside the modelled semantics"
        if $op.starts-with('list.store');
    return "{$op.split(':')[0].split('.')[1]} on an empty Array (X::Cannot::Empty)" if $op.starts-with('list.pop') || $op.starts-with('list.shift');
    return "the type object {@v[0].type} is used as a value (Raku warns and treats it as 0 or \"\"): outside the modelled semantics"
        if $op.starts-with('maybe.val');
    "$op precondition violated (division by zero)"
}

class Evaluator is export {
    has %.defs;
    has Int $.fuel is rw = 100_000;

    method expr(Laws::IR::Expr $e, %env) {
        $!fuel-- > 0 or die OutOfFuel.new;
        given $e {
            when Laws::IR::Const { $e.value }
            when Laws::IR::Var {
                %env{$e.name}:exists ?? %env{$e.name} !! return Undetermined.new(:reason("unbound \${$e.name}"))
            }
            when Laws::IR::Prim {
                if $e.op eq 'bool.and' | 'bool.or' {
                    my $l = self.expr($e.args[0], %env);
                    return $l if $l ~~ Fail | Undetermined;
                    return $l if ($e.op eq 'bool.and' && !$l) || ($e.op eq 'bool.or' && $l);
                    return self.expr($e.args[1], %env);
                }
                return self!higher-order($e, %env) if %Laws::Semantics::PRIMITIVES{$e.op}.lambda;
                my @v;
                for $e.args -> $a {
                    my $v = self.expr($a, %env);
                    return $v if $v ~~ Fail | Undetermined;
                    @v.push: $v;
                }
                if $e.op.starts-with('obj.new:') {
                    # the default constructor dies when a value violates an
                    # attribute's type or where clause
                    my $ok = self.prop(%Laws::Semantics::PRIMITIVES{$e.op}.pre.($e.args.list), %env);
                    return $ok if $ok ~~ Fail | Undetermined;
                    return Fail.new(:loc($e.loc), :reason("{$e.op.substr(8)}.new: an attribute value violates its type or where clause "
                        ~ "(X::TypeCheck::Assignment)")) unless $ok;
                }
                my $r = eval-prim($e.op, @v);
                $r.defined ?? $r !! Fail.new(:reason(fail-reason($e.op, @v)), :loc($e.loc),
                    :unmodelled(($e.op.starts-with('list.at' | 'list.store') && @v[1] >= 0) || $e.op eq 'rat.div' || $e.op eq 'rat.new' || $e.op.starts-with('maybe.val')))
            }
            when Laws::IR::If {
                my $c = self.expr($e.cond, %env);
                return $c if $c ~~ Fail | Undetermined;
                self.expr($c ?? $e.then !! $e.else, %env)
            }
            when Laws::IR::Let {
                my $v = self.expr($e.value, %env);
                return $v if $v ~~ Fail | Undetermined;
                self.expr($e.body, %(|%env, $e.var.name => $v))
            }
            when Laws::IR::Call {
                my $d = %!defs{$e.fn} // return Undetermined.new(:reason("no definition for {$e.fn}"));
                my @v;
                for $e.args -> $a {
                    my $v = self.expr($a, %env);
                    return $v if $v ~~ Fail | Undetermined;
                    @v.push: $v;
                }
                my %inner = $d.params.map(*.name) Z=> @v;
                for $d.params -> $p {
                    for $p.premises -> $pr {
                        my $ok = self.prop($pr, %inner);
                        return $ok if $ok ~~ Fail | Undetermined;
                        return Fail.new(:reason("argument {%inner{$p.name}} does not satisfy the parameter constraint of {$e.fn} ({$p.raku-type})"), :loc($e.loc))
                            unless $ok;
                    }
                }
                my $r = self.expr($d.body, %inner);
                return $r if $r ~~ Fail | Undetermined;
                for $d.result-premises -> $rp {
                    my $ok = self.prop($rp, %('result' => $r));
                    return Fail.new(:reason("return value $r of {$e.fn} violates its return constraint"), :loc($e.loc)) unless $ok;
                }
                $r
            }
            default { Undetermined.new(:reason("cannot evaluate {$e.^name}")) }
        }
    }

    #| map / grep / reduce / fold: apply the lambda to each element, in order.
    method !higher-order(Laws::IR::Prim $e, %env) {
        my $lam = $e.args[0];
        my $xs = self.expr($e.args[1], %env);
        return $xs if $xs ~~ Fail | Undetermined;
        my $kind = $e.op.substr(5).split(':')[0];
        my sub apply(*@a) {
            self.expr($lam.body, %(|%env, |($lam.params.map(*.name) Z=> @a)))
        }
        given $kind {
            when 'map' {
                my @out;
                for $xs.list -> $x { my $v = apply($x); return $v if $v ~~ Fail | Undetermined; @out.push: $v }
                @out.List
            }
            when 'grep' {
                my @out;
                for $xs.list -> $x { my $v = apply($x); return $v if $v ~~ Fail | Undetermined; @out.push: $x if $v }
                @out.List
            }
            when 'reduce' {
                return Fail.new(:reason("reduce with a 2-ary block on {$xs.elems} element(s) dies (Too few positionals)"), :loc($e.loc))
                    if $xs.elems < 2;
                my $acc = $xs[0];
                for $xs[1..*] -> $x { $acc = apply($acc, $x); return $acc if $acc ~~ Fail | Undetermined }
                $acc
            }
            when 'fold' {
                my $acc = self.expr($e.args[2], %env);
                return $acc if $acc ~~ Fail | Undetermined;
                for $xs.list -> $x { $acc = apply($acc, $x); return $acc if $acc ~~ Fail | Undetermined }
                $acc
            }
            default { Undetermined.new(:reason("unknown higher-order primitive {$e.op}")) }
        }
    }

    method prop(Laws::IR::Prop $p, %env) {
        given $p {
            when Laws::IR::PTrue  { True }
            when Laws::IR::PFalse { False }
            when Laws::IR::Holds  { self.expr($p.expr, %env) }
            when Laws::IR::And {
                for $p.props -> $q { my $v = self.prop($q, %env); return $v if $v ~~ Fail | Undetermined || !$v }
                True
            }
            when Laws::IR::Or {
                for $p.props -> $q { my $v = self.prop($q, %env); return $v if $v ~~ Fail | Undetermined || $v }
                False
            }
            when Laws::IR::Not { my $v = self.prop($p.prop, %env); $v ~~ Fail | Undetermined ?? $v !! !$v }
            when Laws::IR::Implies {
                my $l = self.prop($p.left, %env);
                return $l if $l ~~ Fail | Undetermined;
                $l ?? self.prop($p.right, %env) !! True
            }
            default { Undetermined.new(:reason('quantified proposition')) }
        }
    }

    #| Evaluate with fuel protection.
    method run(&code) {
        my $r = try code();
        return Undetermined.new(:reason('evaluation fuel exhausted')) if $! ~~ OutOfFuel;
        die $! if $!;
        $r
    }
}
