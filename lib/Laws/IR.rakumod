#| Solver-independent typed logical IR.
#|
#| Independent of RakuAST, SMT-LIB and any solver: the frontend produces it,
#| the verifier reasons over it, and backends lower it.  Every node carries a
#| logical type, a source location and its semantic provenance.  Values
#| (Expr), propositions (Prop), definitions, theorems and obligations are
#| distinct classes.
use SExpression;
unit module Laws::IR;

# ------------------------------------------------------------- locations ----

class Loc {
    has Str $.file = '<unknown>';
    has Int $.line = 0;
    has Int $.column = 0;
    method Str() { $!column ?? "$!file:$!line:$!column" !! "$!file:$!line" }
    method gist() { self.Str }
    method Hash() { %( :$!file, :$!line, :$!column ) }
}
our constant NOWHERE = Loc.new;

# ----------------------------------------------------------------- types ----

class Type {
    has Str $.name is required;   #= Int Bool Rat Seq Tuple Fn or a custom name
    has Type @.params;
    method Str() { @!params ?? "$!name\[{@!params.map(*.Str).join(',')}]" !! $!name }
    method gist() { self.Str }
    method same(Type $o --> Bool) {
        $o.name eq $!name && $o.params.elems == @!params.elems
            && so (@!params Z $o.params).map(-> ($a, $b) { $a.same($b) }).all
    }
}
our constant IntT  = Type.new(:name<Int>);
our constant BoolT = Type.new(:name<Bool>);
our constant FatRatT = Type.new(:name<FatRat>);   #= exact rationals (M9)
our constant NumT = Type.new(:name<Num>);         #= IEEE 754 binary64 (M9)
our constant StrT = Type.new(:name<Str>);         #= Laws::Types::AsciiStr strings (M9)
our constant RatT  = Type.new(:name<Rat>);
sub SeqT(Type $e --> Type) is export { Type.new(:name<Seq>, :params($e)) }
#| A finite, eager, immutable List whose elements are exactly of type $e.
sub ListT(Type $e --> Type) is export { Type.new(:name<List>, :params($e)) }
#| A read-only Array (Laws::Types::IntArray / BoolArray), M9.
sub ArrayT(Type $e --> Type) is export { Type.new(:name<Array>, :params($e)) }
#| A hash with AsciiStr keys and values of type $e (Laws::Types::IntHash etc.), M9.
sub HashT(Type $e --> Type) is export { Type.new(:name<Hash>, :params($e)) }
sub is-hash(Type $t --> Bool) is export { $t.name eq 'Hash' }
#| A value of type $e or a type object (an `Int $x` / `Int:U $x`
#| parameter, foundation 0.7.0): `undef | some(v)`.
sub MaybeT(Type $e --> Type) is export { Type.new(:name<Maybe>, :params($e)) }
sub is-maybe(Type $t --> Bool) is export { $t.name eq 'Maybe' }
sub is-collection(Type $t --> Bool) is export { $t.name eq 'List' || $t.name eq 'Seq' || $t.name eq 'Array' }
#| An object whose class is known exactly (an analysed, immutable class).
sub ObjT(Str $class --> Type) is export { Type.new(:name("Obj[$class]")) }
sub is-object(Type $t --> Bool) is export { $t.name.starts-with('Obj[') }
sub object-class(Type $t --> Str) is export { $t.name.substr(4, *-1) }
sub FnT(*@ts --> Type) is export { Type.new(:name<Fn>, :params(@ts)) }

class IRError is Exception {
    has Str $.detail is required;
    has Loc $.loc = NOWHERE;
    method message() { "{$!loc}: IR error: $!detail" }
}

# ------------------------------------------------------------ expressions ----

class Expr {
    has Type $.type is required;
    has Loc  $.loc = NOWHERE;
    has Str  $.provenance = '';   #= e.g. "law:Example::double-is-correct", "impl:Example::double"
    method children() { () }
    #| Rebuild with new children (same order as .children).
    method with-children(@c) { self }
    method sexpr() { ... }
    method Str() { serialize-sexpr(self.sexpr) }
    method gist() { self.Str }
}

class Const is Expr {
    has $.value is required;     #= Int, Bool, Num or Str
    method sexpr() {
        return sx-sym($!value ?? 'True' !! 'False') if $!value ~~ Bool;
        return sx-list(sx-sym('str'), sx-str($!value)) if $!value ~~ Str;
        if $!value ~~ Num {
            # exact and canonical: the bit pattern
            my $b = Buf.new(0 xx 8); $b.write-num64(0, $!value, LittleEndian);
            return sx-list(sx-sym('num'), sx-num($b.read-uint64(0, LittleEndian)));
        }
        sx-num($!value.Int)
    }
}

class Var is Expr {
    has Str $.name is required;
    method sexpr() { sx-list(sx-sym('var'), sx-sym($!name), sx-sym($.type.Str)) }
}

#| Primitive operation of the trusted semantic foundation (e.g. int.add).
class Prim is Expr {
    has Str  $.op is required;
    has Expr @.args;
    method children() { @!args }
    method with-children(@c) { self.clone(:args(@c)) }
    method sexpr() { sx-list(sx-sym($!op), |@!args.map(*.sexpr)) }
}

#| Call of a user definition, identified by its resolved identity.
class Call is Expr {
    has Str  $.fn is required;   #= fully qualified identity, e.g. "Example::double"
    has Expr @.args;
    method children() { @!args }
    method with-children(@c) { self.clone(:args(@c)) }
    method sexpr() { sx-list(sx-sym('call'), sx-sym($!fn), |@!args.map(*.sexpr)) }
}

class If is Expr {
    has Expr $.cond is required;
    has Expr $.then is required;
    has Expr $.else is required;
    method children() { ($!cond, $!then, $!else) }
    method with-children(@c) { self.clone(:cond(@c[0]), :then(@c[1]), :else(@c[2])) }
    method sexpr() { sx-list(sx-sym('if'), $!cond.sexpr, $!then.sexpr, $!else.sexpr) }
}

class Let is Expr {
    has Var  $.var is required;
    has Expr $.value is required;
    has Expr $.body is required;
    method children() { ($!value, $!body) }
    method with-children(@c) { self.clone(:value(@c[0]), :body(@c[1])) }
    method sexpr() { sx-list(sx-sym('let'), $!var.sexpr, $!value.sexpr, $!body.sexpr) }
}

class Lambda is Expr {
    has Var  @.params;
    has Expr $.body is required;
    method children() { ($!body,) }
    method with-children(@c) { self.clone(:body(@c[0])) }
    method sexpr() { sx-list(sx-sym('lambda'), sx-list(|@!params.map(*.sexpr)), $!body.sexpr) }
}

# ----------------------------------------------------------- propositions ----

class Prop {
    has Loc $.loc = NOWHERE;
    has Str $.provenance = '';
    method children() { () }
    method with-children(@c) { self }
    method sexpr() { ... }
    method Str() { serialize-sexpr(self.sexpr) }
    method gist() { self.Str }
}

class PTrue  is Prop { method sexpr() { sx-sym('true') } }
class PFalse is Prop { method sexpr() { sx-sym('false') } }

#| A Bool-typed expression asserted to be True.
class Holds is Prop {
    has Expr $.expr is required;
    submethod TWEAK() {
        die IRError.new(:detail("Holds needs a Bool expression, got {$!expr.type}"), :loc($!expr.loc))
            unless $!expr.type.same(BoolT);
    }
    method sexpr() { sx-list(sx-sym('holds'), $!expr.sexpr) }
    #| Structural views used by theorem indexing and rewriting.
    method is-equality(--> Bool) { $!expr ~~ Prim && ($!expr.op eq 'int.eq' || $!expr.op eq 'bool.eq') }
    method is-comparison(--> Bool) { $!expr ~~ Prim && $!expr.op eq any <int.lt int.le int.gt int.ge int.ne> }
}

class And is Prop {
    has Prop @.props;
    method children() { @!props }
    method with-children(@c) { self.clone(:props(@c)) }
    method sexpr() { sx-list(sx-sym('and'), |@!props.map(*.sexpr)) }
}
class Or is Prop {
    has Prop @.props;
    method children() { @!props }
    method with-children(@c) { self.clone(:props(@c)) }
    method sexpr() { sx-list(sx-sym('or'), |@!props.map(*.sexpr)) }
}
class Not is Prop {
    has Prop $.prop is required;
    method children() { ($!prop,) }
    method with-children(@c) { self.clone(:prop(@c[0])) }
    method sexpr() { sx-list(sx-sym('not'), $!prop.sexpr) }
}
class Implies is Prop {
    has Prop $.left is required;
    has Prop $.right is required;
    method children() { ($!left, $!right) }
    method with-children(@c) { self.clone(:left(@c[0]), :right(@c[1])) }
    method sexpr() { sx-list(sx-sym('implies'), $!left.sexpr, $!right.sexpr) }
}
class Quantified is Prop {
    has Var  @.vars;
    has Prop $.body is required;
    method children() { ($!body,) }
    method with-children(@c) { self.clone(:body(@c[0])) }
    method kind() { ... }
    method sexpr() { sx-list(sx-sym(self.kind), sx-list(|@!vars.map(*.sexpr)), $!body.sexpr) }
}
class ForAll is Quantified { method kind() { 'forall' } }
class Exists is Quantified { method kind() { 'exists' } }

# Convenience constructors
sub ir-int(Int:D $v, Loc :$loc = NOWHERE --> Const) is export { Const.new(:value($v), :type(IntT), :$loc) }
sub ir-bool(Bool:D $v, Loc :$loc = NOWHERE --> Const) is export { Const.new(:value($v), :type(BoolT), :$loc) }
sub ir-num(Num:D $v, Loc :$loc = NOWHERE --> Const) is export { Const.new(:value($v), :type(NumT), :$loc) }
sub ir-str(Str:D $v, Loc :$loc = NOWHERE --> Const) is export { Const.new(:value($v), :type(StrT), :$loc) }
sub ir-var(Str:D $name, Type:D $type, Loc :$loc = NOWHERE --> Var) is export { Var.new(:$name, :$type, :$loc) }
sub ir-prim(Str:D $op, Type:D $type, *@args, Loc :$loc = NOWHERE, Str :$provenance = '' --> Prim) is export {
    Prim.new(:$op, :$type, :args(@args), :$loc, :$provenance)
}
sub p-and(*@p --> Prop) is export {
    my @f = @p.map({ $_ ~~ And ?? |.props !! $_ }).grep({ $_ !~~ PTrue });
    return PFalse.new if @f.first(PFalse);
    @f == 0 ?? PTrue.new !! @f == 1 ?? @f[0] !! And.new(:props(@f))
}
sub p-or(*@p --> Prop) is export {
    my @f = @p.map({ $_ ~~ Or ?? |.props !! $_ }).grep({ $_ !~~ PFalse });
    return PTrue.new if @f.first(PTrue);
    @f == 0 ?? PFalse.new !! @f == 1 ?? @f[0] !! Or.new(:props(@f))
}
sub p-not(Prop $p --> Prop) is export { $p ~~ Not ?? $p.prop !! Not.new(:prop($p), :loc($p.loc)) }
sub p-implies(Prop $a, Prop $b --> Prop) is export {
    $a ~~ PTrue ?? $b !! Implies.new(:left($a), :right($b))
}
sub p-holds(Expr $e --> Prop) is export { Holds.new(:expr($e), :loc($e.loc), :provenance($e.provenance)) }

# ------------------------------------------------------------ definitions ----

#| A parameter: a logical variable plus its domain premises (type
#| refinements and translated where-constraints).
class Param {
    has Var  $.var is required;
    has Str  $.raku-type = '';     #= as written, e.g. "UInt:D"
    has Prop @.premises;           #= e.g. x >= 0 for UInt
    has Loc  $.loc = NOWHERE;
    method name() { $!var.name }
    method type() { $!var.type }
}

class Definition {
    has Str   $.identity is required;   #= fully qualified, e.g. Example::double
    has Loc   $.loc = NOWHERE;
    has Str   $.source-hash = '';       #= hash of the routine's source text
    method Str() { self.^can('sexpr') ?? serialize-sexpr(self.sexpr) !! self.identity }
    method gist() { self.Str }
}

#| A pure function definition extracted from the real implementation.
class FunctionDef is Definition {
    has Param @.params;
    has Type  $.result is required;
    has Prop  @.result-premises;        #= from the return constraint, e.g. --> UInt:D
    has Expr  $.body is required;
    has Bool  $.recursive = False;
    has Str   @.callees;                #= identities called directly
    method arity() { @!params.elems }
    method sexpr() {
        sx-list(sx-sym($!recursive ?? 'defrec' !! 'def'), sx-sym(self.identity),
            sx-list(|@!params.map({ sx-list(.var.sexpr, |.premises.map(*.sexpr)) })),
            sx-sym($!result.Str), $!body.sexpr)
    }
}

class AlgebraicType is Definition {
    has @.constructors;   #= Pair name => [Type...]
}

#| An attribute of an analysed class.
class AttrDef {
    has Str  $.name is required;        #= without sigil/twigil
    has Type $.type is required;
    has Var  $.it is required;          #= the variable the premises are stated over
    has Prop @.premises;                #= type refinements and where clauses (invariants)
    has Bool $.required = False;
    has Expr $.default;                 #= closed default value, if any
    has Bool $.public = True;
    has Bool $.rw = False;              #= `is rw` (M9): assignable on a fresh local object
    has Str  $.raku-type = '';
    has Loc  $.loc = NOWHERE;
}

#| An analysed class or role (Milestone 7).
class ClassDef is Definition {
    has Str $.name is required;          #= short name
    has Str $.kind = 'class';            #= class | role
    has AttrDef @.attributes;
    has Str @.roles;                     #= identities of composed roles
    has Str $.parent;                    #= identity of the (single, analysed) parent class
    has %.methods;                       #= method name => identity of the effective definition (Mod::C.m)
    has Bool $.exported = False;
    method sexpr() {
        sx-list(sx-sym($!kind), sx-sym(self.identity),
            sx-list(|@!attributes.map({ sx-list(sx-sym(.name), sx-sym(.type.Str), |.premises.map(*.sexpr)) })),
            sx-list(|@!roles.map({ sx-sym($_) })), sx-list(|%!methods.sort(*.key).map({ sx-sym(.value) })))
    }
}

# --------------------------------------------------------------- theorems ----

#| A law or lemma: universally quantified over its params, premises imply
#| the conclusion.
class Theorem {
    has Str   $.identity is required;       #= Unit::name
    has Str   $.name is required;
    has Str   $.unit is required;
    has Str   $.kind = 'law';               #= law | lemma
    has Param @.params;
    has Prop  @.premises;                   #= domain premises of all params, in order
    has Prop  $.conclusion is required;
    has Bool  $.exported = False;
    has Loc   $.loc = NOWHERE;
    has Str   $.source-hash = '';
    method vars() { @!params.map(*.var) }
    #| The closed proposition: forall params. premises => conclusion
    method proposition(--> Prop) {
        my $body = p-implies(p-and(|@!premises), $!conclusion);
        @!params ?? ForAll.new(:vars(self.vars), :$body, :$!loc) !! $body
    }
    method sexpr() { sx-list(sx-sym($!kind), sx-sym(self.identity), self.proposition.sexpr) }
}

#| Something that must be established before a theorem counts as proven.
class Obligation {
    has Str  $.id is required;
    has Str  $.kind is required;    #= main safety premises-satisfiable termination induction-base induction-step have ...
    has Str  $.description = '';
    has Var  @.vars;                #= universally quantified
    has Prop @.hypotheses;
    has Prop $.goal is required;
    has Loc  $.loc = NOWHERE;
    has Str  @.uses;                #= identities of theorems allowed as facts
    has Str  @.definitions;         #= identities of definitions referenced
    has Bool $.expect-sat = False;  #= for satisfiability checks (premises-satisfiable)
    method sexpr() {
        sx-list(sx-sym('obligation'), sx-sym($!kind),
            sx-list(|@!vars.map(*.sexpr)), sx-list(|@!hypotheses.map(*.sexpr)), $!goal.sexpr)
    }
    method Str() { serialize-sexpr(self.sexpr) }
}

# ----------------------------------------------------------- operations ----

#| Free variables of an Expr or Prop (by name).
our proto free-vars($) is export {*}
multi free-vars(Var $v) { set($v.name) }
multi free-vars(Let $l) { free-vars($l.value) ∪ (free-vars($l.body) (-) set($l.var.name)) }
multi free-vars(Lambda $l) { free-vars($l.body) (-) set($l.params.map(*.name)) }
multi free-vars(Quantified $q) { free-vars($q.body) (-) set($q.vars.map(*.name)) }
multi free-vars(Holds $h) { free-vars($h.expr) }
multi free-vars($n where Expr | Prop) { [∪] set(), |$n.children.map({ free-vars($_) }) }

my $fresh-counter = 0;
my $fresh-lock = Lock.new;
sub fresh-name(Str $base, Set $avoid --> Str) is export {
    my $b = $base.subst(/ '%' \d+ $/, '');
    loop {
        my $n = $fresh-lock.protect: { "$b%" ~ ++$fresh-counter };
        return $n unless $n ∈ $avoid;
    }
}

#| Capture-avoiding substitution of variables (by name) with expressions.
our proto substitute($, %s) is export {*}
multi substitute(Var $v, %s) { %s{$v.name} // $v }
multi substitute(Let $l, %s) {
    my %inner = %s; %inner{$l.var.name}:delete;
    my $value = substitute($l.value, %s);
    my $avoid = [∪] set(), |%inner.values.map({ free-vars($_) });
    if $l.var.name ∈ $avoid {
        my $nv = Var.new(:name(fresh-name($l.var.name, $avoid ∪ free-vars($l.body))), :type($l.var.type), :loc($l.var.loc));
        %inner{$l.var.name} = $nv;
        return $l.clone(:var($nv), :$value, :body(substitute($l.body, %inner)));
    }
    $l.clone(:$value, :body(substitute($l.body, %inner)))
}
multi substitute(Quantified $q, %s) {
    my %inner = %s; %inner{$_}:delete for $q.vars.map(*.name);
    my $avoid = [∪] set(), |%inner.values.map({ free-vars($_) });
    my @vars;
    for $q.vars -> $v {
        if $v.name ∈ $avoid {
            my $nv = Var.new(:name(fresh-name($v.name, $avoid ∪ free-vars($q.body))), :type($v.type), :loc($v.loc));
            %inner{$v.name} = $nv;
            @vars.push($nv);
        } else { @vars.push($v) }
    }
    $q.clone(:@vars, :body(substitute($q.body, %inner)))
}
multi substitute(Lambda $l, %s) {
    my %inner = %s; %inner{$_}:delete for $l.params.map(*.name);
    my $avoid = [∪] set(), |%inner.values.map({ free-vars($_) });
    my @params;
    for $l.params -> $v {
        if $v.name ∈ $avoid {
            my $nv = Var.new(:name(fresh-name($v.name, $avoid ∪ free-vars($l.body))), :type($v.type), :loc($v.loc));
            %inner{$v.name} = $nv; @params.push($nv);
        } else { @params.push($v) }
    }
    $l.clone(:@params, :body(substitute($l.body, %inner)))
}
multi substitute(Holds $h, %s) { $h.clone(:expr(substitute($h.expr, %s))) }
multi substitute($n where Expr | Prop, %s) {
    my @c = $n.children;
    @c ?? $n.with-children(@c.map({ substitute($_, %s) }).Array) !! $n
}

#| Generic bottom-up map.
our sub transform($n, &f) is export {
    my $m = do given $n {
        when Holds { $n.clone(:expr(transform($n.expr, &f))) }
        default {
            my @c = $n.children;
            @c ?? $n.with-children(@c.map({ transform($_, &f) }).Array) !! $n
        }
    };
    f($m)
}

#| Visit every node (pre-order).
our sub walk($n, &f) is export {
    f($n);
    given $n {
        when Holds { walk($n.expr, &f) }
        when Let   { walk($n.var, &f); walk($_, &f) for $n.children }
        when Quantified { walk($_, &f) for $n.vars; walk($n.body, &f) }
        default    { walk($_, &f) for $n.children }
    }
}

#| Structural equality (ignores locations and provenance; bound variable
#| names matter -- see alpha-equivalent).
our sub structurally-equal($a, $b --> Bool) is export { $a.Str eq $b.Str }

#| Alpha-equivalence: equal up to consistent renaming of bound variables.
our sub alpha-equivalent($a, $b --> Bool) is export {
    canonical($a).Str eq canonical($b).Str
}

#| Rename bound variables to canonical positional names (deterministic).
our sub canonical($n) is export {
    my $i = 0;
    my sub go($x) {
        given $x {
            when Quantified {
                my %s; my @vars;
                for $x.vars -> $v {
                    my $nv = Var.new(:name('_b' ~ $i++), :type($v.type));
                    %s{$v.name} = $nv; @vars.push($nv);
                }
                $x.clone(:@vars, :body(go(substitute($x.body, %s))))
            }
            when Let {
                my $nv = Var.new(:name('_b' ~ $i++), :type($x.var.type));
                $x.clone(:var($nv), :value(go($x.value)), :body(go(substitute($x.body, %($x.var.name => $nv)))))
            }
            when Lambda {
                my %s; my @params;
                for $x.params -> $v { my $nv = Var.new(:name('_b' ~ $i++), :type($v.type)); %s{$v.name} = $nv; @params.push($nv) }
                $x.clone(:@params, :body(go(substitute($x.body, %s))))
            }
            when Holds { $x.clone(:expr(go($x.expr))) }
            default {
                my @c = $x.children;
                @c ?? $x.with-children(@c.map({ go($_) }).Array) !! $x
            }
        }
    }
    go($n)
}

#| Deterministic serialization (canonical S-expression text).
our sub serialize($n --> Str) is export { $n.Str }

#| Identities of user definitions referenced by a node.
our sub dependencies($n --> Set) is export {
    my @d;
    walk($n, -> $x { @d.push($x.fn) if $x ~~ Call });
    set(@d)
}

#| Type checking against primitive signatures supplied by the semantic
#| foundation (op => [arg types..., result type]) and definitions.
our sub type-check($n, %prim-sigs, %defs = {}, %env = {}) is export {
    given $n {
        when Const { return }
        when Var {
            with %env{$n.name} {
                die IRError.new(:detail("variable \${$n.name} used as {$n.type}, bound as {$_}"), :loc($n.loc)) unless .same($n.type);
            }
            else { die IRError.new(:detail("unbound variable \${$n.name}"), :loc($n.loc)) }
        }
        when Prim {
            my $sig = %prim-sigs{$n.op} // die IRError.new(:detail("unknown primitive {$n.op}"), :loc($n.loc));
            die IRError.new(:detail("{$n.op} expects {$sig.elems - 1} args"), :loc($n.loc)) unless $n.args == $sig.elems - 1;
            for $n.args.kv -> $i, $a {
                type-check($a, %prim-sigs, %defs, %env);
                die IRError.new(:detail("argument {$i + 1} of {$n.op} must be {$sig[$i]}, got {$a.type}"), :loc($a.loc))
                    unless $a.type.same($sig[$i]);
            }
            die IRError.new(:detail("{$n.op} yields {$sig[*-1]}, node typed {$n.type}"), :loc($n.loc)) unless $n.type.same($sig[*-1]);
        }
        when Call {
            my $d = %defs{$n.fn} // die IRError.new(:detail("unknown definition {$n.fn}"), :loc($n.loc));
            die IRError.new(:detail("{$n.fn} expects {$d.arity} args"), :loc($n.loc)) unless $n.args == $d.arity;
            for $n.args Z $d.params -> ($a, $p) {
                type-check($a, %prim-sigs, %defs, %env);
                die IRError.new(:detail("argument to {$n.fn} must be {$p.type}, got {$a.type}"), :loc($a.loc)) unless $a.type.same($p.type);
            }
            die IRError.new(:detail("{$n.fn} returns {$d.result}"), :loc($n.loc)) unless $n.type.same($d.result);
        }
        when If {
            type-check($_, %prim-sigs, %defs, %env) for $n.children;
            die IRError.new(:detail("condition must be Bool"), :loc($n.loc)) unless $n.cond.type.same(BoolT);
            die IRError.new(:detail("branches differ in type"), :loc($n.loc)) unless $n.then.type.same($n.else.type) && $n.then.type.same($n.type);
        }
        when Let {
            type-check($n.value, %prim-sigs, %defs, %env);
            die IRError.new(:detail("let binding type mismatch"), :loc($n.loc)) unless $n.value.type.same($n.var.type);
            type-check($n.body, %prim-sigs, %defs, %(|%env, $n.var.name => $n.var.type));
        }
        when Lambda {
            type-check($n.body, %prim-sigs, %defs, %(|%env, |$n.params.map({ .name => .type })));
            die IRError.new(:detail("lambda typed {$n.type}, has {FnT(|$n.params.map(*.type), $n.body.type)}"), :loc($n.loc))
                unless $n.type.same(FnT(|$n.params.map(*.type), $n.body.type));
        }
        when Quantified { type-check($n.body, %prim-sigs, %defs, %(|%env, |$n.vars.map({ .name => .type }))) }
        when Holds { type-check($n.expr, %prim-sigs, %defs, %env) }
        when Prop { type-check($_, %prim-sigs, %defs, %env) for $n.children }
        default { die IRError.new(:detail("cannot type-check {$n.^name}")) }
    }
}
