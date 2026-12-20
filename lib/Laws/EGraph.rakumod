#| E-graphs for equational goals (Milestone 9).
#|
#| An e-graph holds many equal terms compactly: e-classes of e-nodes, closed
#| under congruence.  Equality saturation applies proved equations
#| (forall x. L == R) in both directions until the two sides of the goal
#| fall into one class, or a bound is reached.
#|
#| The e-graph is a *search* procedure only.  What it returns is the set of
#| ground instances of proved theorems it used; the solver then proves the
#| goal from those instances (no quantifiers), so a bug here can cost a
#| proof but cannot produce one: the e-graph is outside the trusted
#| computing base.
use Laws::IR;
use Laws::Semantics;
unit module Laws::EGraph;

#| An equational rule from an established theorem: vars, lhs, rhs.
class Rule is export {
    has Str $.identity is required;
    has @.vars;              #= Laws::IR::Var
    has $.lhs is required;   #= Laws::IR::Expr
    has $.rhs is required;
}

#| Rules from a closed fact proposition: forall vars. L == R (no premises).
our sub rules-of(Str $id, Laws::IR::Prop $p --> List) is export {
    my $q = $p;
    my @vars;
    while $q ~~ Laws::IR::ForAll { @vars.append: $q.vars; $q = $q.body }
    return () unless $q ~~ Laws::IR::Holds && $q.expr ~~ Laws::IR::Prim && is-equality-op($q.expr.op) && $q.expr.args == 2;
    my ($l, $r) = $q.expr.args;
    my $vs = set @vars.map(*.name);
    my sub vars-in($e) { my %v; walk($e, -> $x { %v{$x.name} = True if $x ~~ Laws::IR::Var && $x.name ∈ $vs }); %v.keys.Set }
    my @out;
    # a direction is usable when its right side binds no new variables
    @out.push: Rule.new(:identity($id), :@vars, :lhs($l), :rhs($r)) if vars-in($r) ⊆ vars-in($l) && $l !~~ Laws::IR::Var;
    @out.push: Rule.new(:identity($id), :@vars, :lhs($r), :rhs($l)) if vars-in($l) ⊆ vars-in($r) && $r !~~ Laws::IR::Var;
    @out
}

sub head-of($e --> Str) {
    given $e {
        when Laws::IR::Prim  { "p:{$e.op}" }
        when Laws::IR::Call  { "c:{$e.fn}" }
        when Laws::IR::Var   { "v:{$e.name}" }
        when Laws::IR::Const { "k:{$e.Str}:{$e.type.Str}" }
        default { Str }
    }
}

class EGraph is export {
    has %!parent;           # class id => parent (union-find)
    has %!nodes;            # class id => [ [head, [child ids]] ... ]
    has %!memo;             # "head child ids" => class id
    has %!rep;              # class id => a representative Laws::IR::Expr
    has Int $!next = 0;
    has Int $.size = 0;

    method find(Int $c --> Int) { my $x = $c; $x = %!parent{$x} while %!parent{$x} != $x; $x }

    #| Add an expression; returns its class (or Int if it has an opaque part).
    method add($e) {
        my $h = head-of($e) // return Int;
        my @kids;
        for $e.children -> $k { my $c = self.add($k) // return Int; @kids.push: self.find($c) }
        my $key = "$h {@kids.join(' ')}";
        with %!memo{$key} { return self.find($_) }
        my $id = $!next++;
        %!parent{$id} = $id;
        %!nodes{$id} = [[$h, @kids],];
        %!memo{$key} = $id;
        %!rep{$id} = $e;
        $!size++;
        $id
    }

    method rep(Int $c) { %!rep{self.find($c)} }

    method union(Int $a, Int $b --> Bool) {
        my ($x, $y) = self.find($a), self.find($b);
        return False if $x == $y;
        %!parent{$y} = $x;
        %!nodes{$x}.append: %!nodes{$y}.list;
        %!nodes{$y}:delete;
        self!rebuild;
        True
    }

    #| Restore congruence: nodes with equal heads and equal child classes
    #| are merged.
    method !rebuild() {
        loop {
            my %seen;
            my $merged = False;
            %!memo = ();
            for %!nodes.keys.map(*.Int).sort -> $c {
                next unless %!nodes{$c}:exists;
                for %!nodes{$c}.list -> [$h, @kids] {
                    my $key = "$h {@kids.map({ self.find($_) }).join(' ')}";
                    with %seen{$key} -> $other {
                        my ($x, $y) = self.find($other), self.find($c);
                        if $x != $y { %!parent{$y} = $x; %!nodes{$x}.append: %!nodes{$y}.list; %!nodes{$y}:delete; $merged = True }
                    } else { %seen{$key} = $c }
                    %!memo{$key} = self.find($c);
                }
                last if $merged;
            }
            last unless $merged;
        }
    }

    method classes() { %!nodes.keys.map(*.Int).sort.grep({ self.find($_) == $_ }).List }   # sorted: deterministic saturation

    #| All substitutions (var name => class id) under which $pat matches class $c.
    method match($pat, Int $c, %vars, %sub = {} --> List) {
        my $cls = self.find($c);
        if $pat ~~ Laws::IR::Var && (%vars{$pat.name}:exists) {
            with %sub{$pat.name} { return $_ == $cls ?? (%sub,) !! () }
            return (%(|%sub, $pat.name => $cls),);
        }
        my $h = head-of($pat) // return ();
        my @kp = $pat.children;
        my @out;
        for (%!nodes{$cls} // []).list -> [$nh, @kids] {
            next unless $nh eq $h && @kids == @kp;
            my @subs = (%sub,);
            for @kp Z @kids -> ($p, $k) {
                @subs = @subs.map({ |self.match($p, $k, %vars, $_) });
                last unless @subs;
            }
            @out.append: @subs;
        }
        @out
    }
}

#| Try to show $lhs == $rhs from ground equations @hyps and @rules.
#| Returns the ground instances used, as identity => [Laws::IR::Prop], or
#| Nil when the two sides were not joined within the bounds.
our sub saturate($lhs, $rhs, @rules, :@hyps = (), Int :$iterations = 6, Int :$max-nodes = 2000,
                 Int :$max-instances = 120 --> Hash) is export {
    my $g = EGraph.new;
    my $l = $g.add($lhs) // return Nil;
    my $r = $g.add($rhs) // return Nil;
    for @hyps -> $h {
        next unless $h ~~ Laws::IR::Holds && $h.expr ~~ Laws::IR::Prim && is-equality-op($h.expr.op) && $h.expr.args == 2;
        my ($a, $b) = $h.expr.args.map({ $g.add($_) });
        $g.union($a, $b) if $a.defined && $b.defined;
    }
    my %inst;   # identity => { Str => Prop }
    my $count = 0;
    for ^$iterations {
        last if $g.find($l) == $g.find($r);
        my @todo;
        for @rules -> $rule {
            my %vars = $rule.vars.map({ .name => True });
            for $g.classes -> $c {
                for $g.match($rule.lhs, $c, %vars) -> %s {
                    next unless %s.keys.Set eqv %vars.keys.Set;
                    @todo.push: ($rule, $c, %s);
                }
            }
        }
        last unless @todo;
        my $changed = False;
        for @todo -> ($rule, $c, %s) {
            last if $g.size > $max-nodes || $count >= $max-instances;
            my %e = %s.map({ .key => $g.rep(.value) });
            my $lhs-i = substitute($rule.lhs, %e);
            my $rhs-i = substitute($rule.rhs, %e);
            my $rc = $g.add($rhs-i) // next;
            if $g.union($c, $rc) {
                $changed = True;
                my $prop = p-holds(ir-eq($lhs-i, $rhs-i));
                %inst{$rule.identity}{$prop.Str} //= $prop;
                $count++;
            }
        }
        last unless $changed;
    }
    return Nil unless $g.find($l) == $g.find($r);
    # in a fixed order: the query (and so certificates) must not depend on hash order
    %inst.map({ .key => .value.sort(*.key).map(*.value).List }).Hash
}
