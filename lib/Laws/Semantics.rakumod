#| The trusted semantic foundation.
#|
#| THIS FILE IS PART OF THE TRUSTED COMPUTING BASE.  It is the only place
#| where Raku operations receive a mathematical meaning.  Every entry states:
#|   * which CORE routine it interprets (checked by object identity, so a
#|     user-defined or lexically overridden operator never matches),
#|   * the IR operand types for which the interpretation holds,
#|   * the primitive IR operation it denotes,
#|   * the precondition under which Raku does not fail (e.g. a non-zero
#|     divisor), which the verifier must prove at every use,
#|   * its SMT-LIB lowering, and
#|   * a reference evaluator used only for normalization of closed terms.
#| Proof files cannot reach or extend this table.  Changing it changes
#| VERSION, which is part of every cache key and theorem record.
use Laws::IR;
use Laws::Types;
use SMT::LIB;
unit module Laws::Semantics;

our constant VERSION = 'laws-foundation-0.7.0';
our constant RAKUDO-TESTED = 'v2026.09';
#| Modules of the trusted base that verified code may `use`: they are
#| loaded for real (never analysed as project code) and a project module
#| with the same name is refused.
our constant TRUSTED-MODULES = set <Laws::Types>;

constant I = Laws::IR::IntT;
constant B = Laws::IR::BoolT;

class Primitive {
    has Str   $.op is required;           #= IR operation name
    has       @.sig;                       #= argument IR types then result type
    has Str   $.raku is required;          #= the Raku operation it interprets
    has       &.pre;                       #= (@args --> Prop|Nil) failure-freedom condition
    has       &.smt is required;           #= (@smt-terms --> SMT term)
    has       &.eval is required;          #= (@values --> value) on closed values
    has Str   $.note = '';
    has Bool  $.lambda = False;            #= first argument is a lambda (defunctionalized when lowered)
}

sub div-floor-smt($a, $b) {
    # Raku Int div is floor division; SMT-LIB div is Euclidean.  For b > 0
    # they agree; for b < 0, floor(a/b) = floor((-a)/(-b)) = div(-a, -b).
    smt-app('ite', smt-app('>', $b, SMT::LIB::IntLit.new(:value(0))),
        smt-app('div', $a, $b),
        smt-app('div', smt-app('-', $a), smt-app('-', $b)))
}
sub mod-floor-smt($a, $b) {
    # Raku Int mod / % take the sign of the divisor:
    # b > 0: mod(a, b);  b < 0: -mod(-a, -b).
    smt-app('ite', smt-app('>', $b, SMT::LIB::IntLit.new(:value(0))),
        smt-app('mod', $a, $b),
        smt-app('-', smt-app('mod', smt-app('-', $a), smt-app('-', $b))))
}
sub nonzero(@a) { p-holds(ir-prim('int.ne', B, @a[1], ir-int(0))) }
sub zero-int() { SMT::LIB::IntLit.new(:value(0)) }

constant F = Laws::IR::FatRatT;
constant N = Laws::IR::NumT;
constant S = Laws::IR::StrT;
sub slit(Str $v) { SMT::LIB::StrLit.new(:value($v)) }
sub ilit(Int $v) { SMT::LIB::IntLit.new(:value($v)) }
sub rne() { SMT::LIB::smt-app('RNE') }
sub rnz(Int $i) { -> @a { p-holds(ir-prim('rat.ne', B, @a[$i], ir-prim('rat.from-int', F, ir-int(0)))) } }
sub inz(Int $i) { -> @a { p-holds(ir-prim('int.ne', B, @a[$i], ir-int(0))) } }
sub zero-real() { SMT::LIB::RealLit.new(:value(0)) }

our %PRIMITIVES = (
    'int.add' => Primitive.new(:op<int.add>, :sig(I, I, I), :raku('infix:<+>(Int:D, Int:D)'),
        :smt(-> @a { smt-app('+', |@a) }), :eval(-> @v { @v[0] + @v[1] })),
    'int.sub' => Primitive.new(:op<int.sub>, :sig(I, I, I), :raku('infix:<->(Int:D, Int:D)'),
        :smt(-> @a { smt-app('-', |@a) }), :eval(-> @v { @v[0] - @v[1] })),
    'int.mul' => Primitive.new(:op<int.mul>, :sig(I, I, I), :raku('infix:<*>(Int:D, Int:D)'),
        :smt(-> @a { smt-app('*', |@a) }), :eval(-> @v { @v[0] * @v[1] })),
    'int.neg' => Primitive.new(:op<int.neg>, :sig(I, I), :raku('prefix:<->(Int:D)'),
        :smt(-> @a { smt-app('-', |@a) }), :eval(-> @v { -@v[0] })),
    'int.abs' => Primitive.new(:op<int.abs>, :sig(I, I), :raku('abs(Int:D)'),
        :smt(-> @a { smt-app('ite', smt-app('<', @a[0], SMT::LIB::IntLit.new(:value(0))), smt-app('-', @a[0]), @a[0]) }),
        :eval(-> @v { @v[0].abs })),
    'int.div' => Primitive.new(:op<int.div>, :sig(I, I, I), :raku('infix:<div>(Int:D, Int:D)'),
        :pre(&nonzero), :smt(-> @a { div-floor-smt(|@a) }), :eval(-> @v { @v[0] div @v[1] }),
        :note('floor division; divisor 0 produces a Failure (X::Numeric::DivideByZero)')),
    'int.mod' => Primitive.new(:op<int.mod>, :sig(I, I, I), :raku('infix:<mod>(Int:D, Int:D) / infix:<%>(Int:D, Int:D)'),
        :pre(&nonzero), :smt(-> @a { mod-floor-smt(|@a) }), :eval(-> @v { @v[0] mod @v[1] }),
        :note('result has the sign of the divisor; divisor 0 produces a Failure')),
    'int.divisible' => Primitive.new(:op<int.divisible>, :sig(I, I, B), :raku('infix:<%%>(Int:D, Int:D)'),
        :pre(&nonzero), :smt(-> @a { smt-app('=', smt-app('mod', @a[0], @a[1]), SMT::LIB::IntLit.new(:value(0))) }),
        :eval(-> @v { @v[0] %% @v[1] }),
        :note('divisor 0 produces a Failure, which is False in Boolean context: treated as a failure, never as False')),
    'int.max' => Primitive.new(:op<int.max>, :sig(I, I, I), :raku('infix:<max>(Int:D, Int:D)'),
        :smt(-> @a { smt-app('ite', smt-app('>=', @a[0], @a[1]), @a[0], @a[1]) }), :eval(-> @v { @v[0] max @v[1] })),
    'int.min' => Primitive.new(:op<int.min>, :sig(I, I, I), :raku('infix:<min>(Int:D, Int:D)'),
        :smt(-> @a { smt-app('ite', smt-app('<=', @a[0], @a[1]), @a[0], @a[1]) }), :eval(-> @v { @v[0] min @v[1] })),
    'int.eq' => Primitive.new(:op<int.eq>, :sig(I, I, B), :raku('infix:<==>(Int:D, Int:D)'),
        :smt(-> @a { smt-app('=', |@a) }), :eval(-> @v { @v[0] == @v[1] })),
    'int.ne' => Primitive.new(:op<int.ne>, :sig(I, I, B), :raku('infix:<!=>(Int:D, Int:D)'),
        :smt(-> @a { smt-app('distinct', |@a) }), :eval(-> @v { @v[0] != @v[1] })),
    'int.lt' => Primitive.new(:op<int.lt>, :sig(I, I, B), :raku('infix:«<»(Int:D, Int:D)'),
        :smt(-> @a { smt-app('<', |@a) }), :eval(-> @v { @v[0] < @v[1] })),
    'int.le' => Primitive.new(:op<int.le>, :sig(I, I, B), :raku('infix:«<=»(Int:D, Int:D)'),
        :smt(-> @a { smt-app('<=', |@a) }), :eval(-> @v { @v[0] <= @v[1] })),
    'int.gt' => Primitive.new(:op<int.gt>, :sig(I, I, B), :raku('infix:«>»(Int:D, Int:D)'),
        :smt(-> @a { smt-app('>', |@a) }), :eval(-> @v { @v[0] > @v[1] })),
    'int.ge' => Primitive.new(:op<int.ge>, :sig(I, I, B), :raku('infix:«>=»(Int:D, Int:D)'),
        :smt(-> @a { smt-app('>=', |@a) }), :eval(-> @v { @v[0] >= @v[1] })),
    'bool.not' => Primitive.new(:op<bool.not>, :sig(B, B), :raku('prefix:<!>(Bool:D) / prefix:<not>(Bool:D)'),
        :smt(-> @a { smt-app('not', |@a) }), :eval(-> @v { !@v[0] })),
    'bool.and' => Primitive.new(:op<bool.and>, :sig(B, B, B), :raku('infix:<&&>(Bool:D, Bool:D) / infix:<and>'),
        :smt(-> @a { smt-app('and', |@a) }), :eval(-> @v { @v[0] && @v[1] }),
        :note('short-circuit: the right operand is only evaluated when the left is True')),
    'bool.or' => Primitive.new(:op<bool.or>, :sig(B, B, B), :raku('infix:<||>(Bool:D, Bool:D) / infix:<or>'),
        :smt(-> @a { smt-app('or', |@a) }), :eval(-> @v { @v[0] || @v[1] }),
        :note('short-circuit: the right operand is only evaluated when the left is False')),
    'bool.eq' => Primitive.new(:op<bool.eq>, :sig(B, B, B), :raku('infix:<===>(Bool:D, Bool:D); also infix:<==> on Bools (numeric: True is 1, False is 0)'),
        :smt(-> @a { smt-app('=', |@a) }), :eval(-> @v { @v[0] === @v[1] })),
);


# ------------------------------------------------- collections (M5) ----
#
# Values of IR type List[E] are exactly the values admitted by
# Laws::Types::IntList / BoolList: finite, eager Lists whose elements are
# exactly Int (Bool) and defined.  Seq[E] is the Seq produced by a CORE
# method from such a List; it denotes the same finite sequence of values,
# but is a different Raku type (eqv between a List and a Seq is False, and
# a Seq is not accepted where IntList is required).  Both lower to the SMT
# algebraic datatype  List.E = nil | cons(hd: E, tl: List.E);  the
# recursive functions over it are define-fun-rec definitions below, and
# lambdas are defunctionalized by Laws::Lower.  See experiments/m5.

our constant ELEMENT-TYPES = (I, B, Laws::IR::FatRatT, Laws::IR::NumT, Laws::IR::StrT);
#| Value types of hashes (keys are AsciiStr): Laws::Types::IntHash / BoolHash / StrHash.
our constant HASH-TYPES = (I, B, Laws::IR::StrT);
#| Types whose parameters may admit a type object (`Int $x`, `Int:U $x`), 0.7.0.
our constant MAYBE-TYPES = (I, B, Laws::IR::FatRatT, Laws::IR::NumT);

#| A type object as a value (a model value, an evaluation result): it is
#| *defined* as a Raku object so that it is not mistaken for "no value".
#| The model has one type object per type: the operations interpreted on
#| a Maybe (.defined, //, ?? !! on .defined) cannot tell the type objects
#| of subclasses (Bool ~~ Int:U, IntStr, ...) apart.
class TypeObject is export {
    has Str $.type is required;
    method gist() { "({$!type})" }
    method Str() { "({$!type})" }
    method raku() { $!type }
}

sub maybe-sort($e) { SMT::LIB::Sort.new(:name("Maybe.{$e.name}")) }
our sub maybe-datatype($e --> SMT::LIB::DeclareDatatype) is export {
    SMT::LIB::DeclareDatatype.new(:name("Maybe.{$e.name}"), :constructors(
        SMT::LIB::Constructor.new(:name("Maybe.{$e.name}.undef")),
        SMT::LIB::Constructor.new(:name("Maybe.{$e.name}.some"), :fields(["Maybe.{$e.name}.val" => smt-sort($e)]))))
}
our sub smt-undef($e) is export { SMT::LIB::Var.new(:name("Maybe.{$e.name}.undef"), :sort(maybe-sort($e))) }
sub L($e) { ListT($e) }
sub S($e) { SeqT($e) }

#| IR operation name of a collection primitive for element type(s).
our sub list-op(Str $base, *@types --> Str) is export { "list.$base:" ~ @types.map(*.name).join(':') }

#| SMT sort of an IR type (scalars and collections).
our sub obj-sort-name(Str $class --> Str) is export { 'Obj.' ~ $class.subst('::', '.', :g) }
our %CLASSES;     #= analysed class identity => %( datatype => DeclareDatatype, attrs => [AttrDef] )

our sub smt-sort(Laws::IR::Type $t --> SMT::LIB::Sort) is export {
    given $t.name {
        when 'Int'  { SMT::LIB::IntSort }
        when 'Bool' { SMT::LIB::BoolSort }
        when 'FatRat' { SMT::LIB::RealSort }
        when 'Num' { SMT::LIB::Float64Sort }
        when 'Str' { SMT::LIB::StringSort }
        when 'List' | 'Seq' | 'Array' { SMT::LIB::Sort.new(:name('List.' ~ $t.params[0].name)) }
        when 'Hash' { SMT::LIB::Sort.new(:name('Hash.' ~ $t.params[0].name)) }
        when 'Maybe' { SMT::LIB::Sort.new(:name('Maybe.' ~ $t.params[0].name)) }
        when .starts-with('Obj[') { SMT::LIB::Sort.new(:name(obj-sort-name(object-class($t)))) }
        default { die "no SMT sort for IR type $t" }
    }
}
sub esort($e) { smt-sort($e) }
sub lsort($e) { smt-sort(L($e)) }
sub nil-name($e)  { "List.{$e.name}.nil" }
sub cons-sig($e)  { SMT::LIB::FunSig.new(:name("List.{$e.name}.cons"), :args(esort($e), lsort($e)), :result(lsort($e))) }
sub hd-sig($e)    { SMT::LIB::FunSig.new(:name("List.{$e.name}.hd"), :args(lsort($e),), :result(esort($e))) }
sub tl-sig($e)    { SMT::LIB::FunSig.new(:name("List.{$e.name}.tl"), :args(lsort($e),), :result(lsort($e))) }
our sub smt-nil($e) is export { SMT::LIB::Var.new(:name(nil-name($e)), :sort(lsort($e))) }
our sub smt-cons($e, $h, $t) is export { smt-call(cons-sig($e), $h, $t) }
our sub smt-hd($e, $l) is export { smt-call(hd-sig($e), $l) }
our sub smt-tl($e, $l) is export { smt-call(tl-sig($e), $l) }
sub smt-is-nil($e, $l) { smt-app('=', $l, smt-nil($e)) }

#| The datatype declaration for List.E.
our sub list-datatype($e --> SMT::LIB::DeclareDatatype) is export {
    SMT::LIB::DeclareDatatype.new(:name("List.{$e.name}"), :constructors(
        SMT::LIB::Constructor.new(:name(nil-name($e))),
        SMT::LIB::Constructor.new(:name("List.{$e.name}.cons"),
            :fields(["List.{$e.name}.hd" => esort($e), "List.{$e.name}.tl" => lsort($e)]))))
}

# Foundation recursive functions (define-fun-rec), by name.
sub rec-sig(Str $name, @args, $result) { SMT::LIB::FunSig.new(:$name, :@args, :$result) }
our %RECURSIVE;    #= name => %( sig => FunSig, def => DefineFun )
sub def-rec(Str $name, @params, $result, &body) {
    my $sig = rec-sig($name, @params.map(*.value), $result);
    my @vars = @params.map({ SMT::LIB::Var.new(:name(.key), :sort(.value)) });
    %RECURSIVE{$name} = %( :$sig, def => SMT::LIB::DefineFun.new(:$name, :params(@params), :$result,
        :body(body($sig, |@vars)), :recursive) );
}
for ELEMENT-TYPES -> $e {
    my $n = $e.name;
    my $LS = lsort($e);
    def-rec("List.$n.elems", ['a' => $LS], SMT::LIB::IntSort, -> $f, $a {
        smt-app('ite', smt-is-nil($e, $a), zero-int(), smt-app('+', SMT::LIB::IntLit.new(:value(1)), smt-call($f, smt-tl($e, $a)))) });
    def-rec("List.$n.append", ['a' => $LS, 'b' => $LS], $LS, -> $f, $a, $b {
        smt-app('ite', smt-is-nil($e, $a), $b, smt-cons($e, smt-hd($e, $a), smt-call($f, smt-tl($e, $a), $b))) });
    def-rec("List.$n.reverse", ['a' => $LS], $LS, -> $f, $a {
        smt-app('ite', smt-is-nil($e, $a), smt-nil($e),
            smt-call(%RECURSIVE{"List.$n.append"}<sig>, smt-call($f, smt-tl($e, $a)), smt-cons($e, smt-hd($e, $a), smt-nil($e)))) });
    # element at index i (unspecified outside 0 <= i < elems: guarded by the precondition)
    def-rec("List.$n.at", ['a' => $LS, 'i' => SMT::LIB::IntSort], esort($e), -> $f, $a, $i {
        smt-app('ite', smt-app('<=', $i, zero-int()), smt-hd($e, $a), smt-call($f, smt-tl($e, $a), smt-app('-', $i, SMT::LIB::IntLit.new(:value(1))))) });
    def-rec("List.$n.drop", ['a' => $LS, 'k' => SMT::LIB::IntSort], $LS, -> $f, $a, $k {
        smt-app('ite', smt-app('or', smt-app('<=', $k, zero-int()), smt-is-nil($e, $a)), $a,
            smt-call($f, smt-tl($e, $a), smt-app('-', $k, SMT::LIB::IntLit.new(:value(1))))) });
    # @a[i] = v (0.6.0): replaces element i, or appends when i == elems
    # (the precondition 0 <= i <= elems excludes holes)
    def-rec("List.$n.store", ['a' => $LS, 'i' => SMT::LIB::IntSort, 'v' => esort($e)], $LS, -> $f, $a, $i, $v {
        smt-app('ite', smt-is-nil($e, $a), smt-cons($e, $v, smt-nil($e)),
            smt-app('ite', smt-app('<=', $i, zero-int()), smt-cons($e, $v, smt-tl($e, $a)),
                smt-cons($e, smt-hd($e, $a), smt-call($f, smt-tl($e, $a), smt-app('-', $i, SMT::LIB::IntLit.new(:value(1))), $v)))) });
    # all but the last element (@a.pop as a statement, 0.6.0)
    def-rec("List.$n.init", ['a' => $LS], $LS, -> $f, $a {
        smt-app('ite', smt-app('or', smt-is-nil($e, $a), smt-is-nil($e, smt-tl($e, $a))), smt-nil($e),
            smt-cons($e, smt-hd($e, $a), smt-call($f, smt-tl($e, $a)))) });
}
def-rec('List.Int.sum', ['a' => lsort(I)], SMT::LIB::IntSort, -> $f, $a {
    smt-app('ite', smt-is-nil(I, $a), zero-int(), smt-app('+', smt-hd(I, $a), smt-call($f, smt-tl(I, $a)))) });
def-rec('List.Int.product', ['a' => lsort(I)], SMT::LIB::IntSort, -> $f, $a {
    smt-app('ite', smt-is-nil(I, $a), SMT::LIB::IntLit.new(:value(1)), smt-app('*', smt-hd(I, $a), smt-call($f, smt-tl(I, $a)))) });

sub rec-call(Str $name, *@args) { smt-call(%RECURSIVE{$name}<sig>, |@args) }

#| Datatype and define-fun-rec commands needed by a set of SMT symbols and
#| sorts, in dependency order (datatypes first).
our sub smt-preamble(Set $symbols --> List) is export {
    my @cmds;
    for ELEMENT-TYPES -> $e {
        @cmds.push: list-datatype($e) if $symbols{"List.{$e.name}"} || ($e.same(S) && $symbols.keys.first({ .starts-with('Hash.') && .ends-with('.keys') }));
    }
    for HASH-TYPES -> $e {
        @cmds.push: hash-datatype($e) if $symbols{"Hash.{$e.name}"};
    }
    for MAYBE-TYPES -> $e {
        @cmds.push: maybe-datatype($e) if $symbols{"Maybe.{$e.name}"};
    }
    # class datatypes, fields' sorts first (attributes may be objects or lists)
    my %cdone;
    my sub cls(Str $id) {
        return if %cdone{$id}++;
        for %CLASSES{$id}<attrs>.list -> $at {
            cls(object-class($at.type)) if is-object($at.type);
            if is-collection($at.type) { my $e = $at.type.params[0]; @cmds.push: list-datatype($e) unless @cmds.first({ $_ ~~ SMT::LIB::DeclareDatatype && .name eq "List.{$e.name}" }) }
        }
        @cmds.push: %CLASSES{$id}<datatype>;
    }
    for %CLASSES.keys.sort -> $id { cls($id) if $symbols{obj-sort-name($id)} }
    my %done; my @order;
    my sub visit(Str $name) {
        return if %done{$name}++;
        my $def = %RECURSIVE{$name}<def>;
        visit($_) for smt-symbols($def.body).keys.grep({ %RECURSIVE{$_}:exists && $_ ne $name }).sort;
        @order.push: $def;
    }
    visit($_) for $symbols.keys.grep({ %RECURSIVE{$_}:exists }).sort;
    (|@cmds, |@order).List
}

#| Function symbols, constants and sort names occurring in an SMT term.
our sub smt-symbols(SMT::LIB::Term $t --> Set) is export {
    my %s;
    my sub sorts(SMT::LIB::Sort $s) { %s{$s.name} = True; sorts($_) for $s.params }
    my sub go($x) {
        sorts($x.sort);
        given $x {
            when SMT::LIB::App { %s{$x.op} = True; go($_) for $x.args }
            when SMT::LIB::Var { %s{$x.name} = True }
            when SMT::LIB::Quant | SMT::LIB::Lambda { sorts(.value) for $x.bindings; go($x.body) }
            when SMT::LIB::Let { go(.value) for $x.bindings; go($x.body) }
            default { }
        }
    }
    go($t);
    %s.keys.Set
}

my sub in-range(@a) {
    # 0 <= i < elems(xs)
    p-and(p-holds(ir-prim('int.le', B, ir-int(0), @a[1])),
          p-holds(ir-prim('int.lt', B, @a[1], ir-prim(list-op('elems', @a[0].type.params[0]), I, @a[0]))))
}
my sub store-range(@a) {
    # 0 <= i <= elems(xs)
    p-and(p-holds(ir-prim('int.le', B, ir-int(0), @a[1])),
          p-holds(ir-prim('int.le', B, @a[1], ir-prim(list-op('elems', @a[0].type.params[0]), I, @a[0]))))
}
my sub nonempty(@a) {
    p-holds(ir-prim('int.ge', B, ir-prim(list-op('elems', @a[0].type.params[0]), I, @a[0]), ir-int(1)))
}
my sub k-nonneg(@a) { p-holds(ir-prim('int.ge', B, @a[1], ir-int(0))) }
my sub at-least-two(@a) {
    p-holds(ir-prim('int.ge', B, ir-prim(list-op('elems', @a[1].type.params[0]), I, @a[1]), ir-int(2)))
}

for ELEMENT-TYPES -> $e {
    my $n = $e.name;
    %PRIMITIVES{list-op('nil', $e)} = Primitive.new(:op(list-op('nil', $e)), :sig(L($e),), :raku('() (empty List)'),
        :smt(-> @a { smt-nil($e) }), :eval(-> @v { () }));
    %PRIMITIVES{list-op('cons', $e)} = Primitive.new(:op(list-op('cons', $e)), :sig($e, L($e), L($e)), :raku('($x, |$xs)'),
        :smt(-> @a { smt-cons($e, @a[0], @a[1]) }), :eval(-> @v { (@v[0], |@v[1]).List }));
    %PRIMITIVES{list-op('elems', $e)} = Primitive.new(:op(list-op('elems', $e)), :sig(L($e), I), :raku('List.elems / prefix:<+>(List)'),
        :smt(-> @a { rec-call("List.$n.elems", @a[0]) }), :eval(-> @v { @v[0].elems }));
    %PRIMITIVES{list-op('append', $e)} = Primitive.new(:op(list-op('append', $e)), :sig(L($e), L($e), L($e)), :raku('(|$xs, |$ys)'),
        :smt(-> @a { rec-call("List.$n.append", @a[0], @a[1]) }), :eval(-> @v { (|@v[0], |@v[1]).List }));
    %PRIMITIVES{list-op('reverse', $e)} = Primitive.new(:op(list-op('reverse', $e)), :sig(L($e), S($e)), :raku('List.reverse (returns a Seq)'),
        :smt(-> @a { rec-call("List.$n.reverse", @a[0]) }), :eval(-> @v { @v[0].reverse.List }));
    %PRIMITIVES{list-op('seq-list', $e)} = Primitive.new(:op(list-op('seq-list', $e)), :sig(S($e), L($e)), :raku('Seq.List'),
        :smt(-> @a { @a[0] }), :eval(-> @v { @v[0] }), :note('the List of the values of a Seq; also used internally where a Seq is consumed'));
    # a read-only Array has the value of its List (same SMT term)
    %PRIMITIVES{list-op('array-list', $e)} = Primitive.new(:op(list-op('array-list', $e)), :sig(ArrayT($e), L($e)),
        :raku('Array.List'), :smt(-> @a { @a[0] }), :eval(-> @v { @v[0].List }));
    # local mutable Arrays (0.6.0): `my @a = LIST` copies the values into
    # fresh containers; each mutation statement is a new binding (SSA)
    %PRIMITIVES{list-op('to-array', $e)} = Primitive.new(:op(list-op('to-array', $e)), :sig(L($e), ArrayT($e)),
        :raku('my @a = LIST (a fresh Array holding copies of the values)'), :smt(-> @a { @a[0] }), :eval(-> @v { @v[0].List }));
    %PRIMITIVES{list-op('store', $e)} = Primitive.new(:op(list-op('store', $e)), :sig(L($e), I, $e, L($e)),
        :raku('@a[$i] = $v (statement)'), :pre(&store-range), :smt(-> @a { rec-call("List.$n.store", @a[0], @a[1], @a[2]) }),
        :eval(-> @v { @v[1] >= 0 && @v[1] <= @v[0].elems ?? (|@v[0].head(@v[1]), @v[2], |@v[0].skip(@v[1] + 1)).List !! Nil }),
        :note('i == elems appends; i > elems would leave holes (Any): outside the modelled semantics; a negative index is an X::OutOfRange failure'));
    %PRIMITIVES{list-op('pop', $e)} = Primitive.new(:op(list-op('pop', $e)), :sig(L($e), L($e)),
        :raku('@a.pop (statement): removes the last element'), :pre(&nonempty), :smt(-> @a { rec-call("List.$n.init", @a[0]) }),
        :eval(-> @v { @v[0].elems ?? @v[0].head(*-1).List !! Nil }), :note('on an empty Array: X::Cannot::Empty'));
    %PRIMITIVES{list-op('shift', $e)} = Primitive.new(:op(list-op('shift', $e)), :sig(L($e), L($e)),
        :raku('@a.shift (statement): removes the first element'), :pre(&nonempty), :smt(-> @a { smt-tl($e, @a[0]) }),
        :eval(-> @v { @v[0].elems ?? @v[0].skip(1).List !! Nil }), :note('on an empty Array: X::Cannot::Empty'));
    %PRIMITIVES{list-op('at', $e)} = Primitive.new(:op(list-op('at', $e)), :sig(L($e), I, $e), :raku('postcircumfix:<[ ]>(List, Int)'),
        :pre(&in-range), :smt(-> @a { rec-call("List.$n.at", @a[0], @a[1]) }),
        :eval(-> @v { @v[1] >= 0 && @v[1] < @v[0].elems ?? @v[0][@v[1]] !! Nil }),
        :note('past the end Raku returns Any (not a value of the element type); a negative index is an X::OutOfRange Failure: both are treated as failures'));
    %PRIMITIVES{list-op('drop', $e)} = Primitive.new(:op(list-op('drop', $e)), :sig(L($e), I, L($e)), :raku('postcircumfix:<[ ]>(List, Range k..*)'),
        :pre(&k-nonneg), :smt(-> @a { rec-call("List.$n.drop", @a[0], @a[1]) }),
        :eval(-> @v { @v[1] >= 0 ?? @v[0][@v[1]..*].List !! Nil }),
        :note('a negative start index dies with X::OutOfRange; a start past the end gives ()'));
    %PRIMITIVES{list-op('eq', $e)} = Primitive.new(:op(list-op('eq', $e)), :sig(L($e), L($e), B), :raku('infix:<eqv>(List, List)'),
        :smt(-> @a { smt-app('=', @a[0], @a[1]) }), :eval(-> @v { @v[0] eqv @v[1] }),
        :note('elements are exactly Int, Bool, FatRat or Num: eqv is structural equality (FatRat: equal rationals; Num: NaN eqv NaN, -0e0 not eqv 0e0, as SMT = on Float64)'));
    for ELEMENT-TYPES -> $r {
        %PRIMITIVES{list-op('map', $e, $r)} = Primitive.new(:op(list-op('map', $e, $r)), :sig(FnT($e, $r), L($e), S($r)),
            :raku('List.map(&f) with a supported lambda (returns a Seq)'), :lambda,
            :smt(-> @a { die 'map is lowered by defunctionalization (Laws::Lower)' }), :eval(-> @v { die 'map is evaluated by Laws::Eval' }));
    }
    for ELEMENT-TYPES -> $a {
        %PRIMITIVES{list-op('fold', $e, $a)} = Primitive.new(:op(list-op('fold', $e, $a)), :sig(FnT($a, $e, $a), L($e), $a, $a),
            :raku('for List -> $x { $acc = f($acc, $x) }: a serial for loop whose body only updates one local accumulator'), :lambda,
            :smt(-> @a { die 'fold is lowered by defunctionalization (Laws::Lower)' }), :eval(-> @v { die 'fold is evaluated by Laws::Eval' }),
            :note('arguments: the body as a lambda (acc, element), the list, the initial value; the elements are visited in order'));
    }
    %PRIMITIVES{list-op('grep', $e)} = Primitive.new(:op(list-op('grep', $e)), :sig(FnT($e, B), L($e), S($e)),
        :raku('List.grep(&f) with a supported Bool-valued lambda (returns a Seq)'), :lambda,
        :smt(-> @a { die 'grep is lowered by defunctionalization (Laws::Lower)' }), :eval(-> @v { die 'grep is evaluated by Laws::Eval' }));
    %PRIMITIVES{list-op('reduce', $e)} = Primitive.new(:op(list-op('reduce', $e)), :sig(FnT($e, $e, $e), L($e), $e),
        :raku('List.reduce(&f) with a supported 2-ary lambda'), :lambda, :pre(&at-least-two),
        :smt(-> @a { die 'reduce is lowered by defunctionalization (Laws::Lower)' }), :eval(-> @v { die 'reduce is evaluated by Laws::Eval' }),
        :note('with a 2-ary block, Raku dies on fewer than two elements ("Too few positionals")'));
}
# ------------------------------------------------- FatRat (M9) ----
#
# FatRat is exact: unlike Rat it never degrades to a Num
# (experiments/m9/08).  Every value produced here has a non-zero
# denominator (operations on such values keep it non-zero, and the only
# ways to get a zero denominator -- FatRat.new(n, 0) and division by zero --
# have preconditions), so values are finite rationals: SMT Real.  In Raku a
# zero denominator is not a failure (it behaves like +-Inf or NaN); the
# evaluator therefore marks those cases *unmodelled*, never confirmed.
%PRIMITIVES{'rat.add'} = Primitive.new(:op<rat.add>, :sig(F, F, F), :raku('infix:<+>(FatRat:D, FatRat:D)'),
    :smt(-> @a { smt-app('+', |@a) }), :eval(-> @v { @v[0] + @v[1] }));
%PRIMITIVES{'rat.sub'} = Primitive.new(:op<rat.sub>, :sig(F, F, F), :raku('infix:<->(FatRat:D, FatRat:D)'),
    :smt(-> @a { smt-app('-', |@a) }), :eval(-> @v { @v[0] - @v[1] }));
%PRIMITIVES{'rat.mul'} = Primitive.new(:op<rat.mul>, :sig(F, F, F), :raku('infix:<*>(FatRat:D, FatRat:D)'),
    :smt(-> @a { smt-app('*', |@a) }), :eval(-> @v { @v[0] * @v[1] }));
%PRIMITIVES{'rat.div'} = Primitive.new(:op<rat.div>, :sig(F, F, F), :raku('infix:</>(FatRat:D, FatRat:D)'),
    :pre(rnz(1)), :smt(-> @a { smt-app('/', |@a) }), :eval(-> @v { @v[1] == 0 ?? Nil !! @v[0] / @v[1] }),
    :note('dividing by zero gives a FatRat with zero denominator (not a failure in Raku): unmodelled'));
%PRIMITIVES{'rat.neg'} = Primitive.new(:op<rat.neg>, :sig(F, F), :raku('prefix:<->(FatRat:D)'),
    :smt(-> @a { smt-app('-', |@a) }), :eval(-> @v { -@v[0] }));
for (('eq', '==', '=',  -> $x, $y { $x == $y }), ('ne', '!=', 'distinct', -> $x, $y { $x != $y }),
     ('lt', '<',  '<',  -> $x, $y { $x <  $y }), ('le', '<=', '<=', -> $x, $y { $x <= $y }),
     ('gt', '>',  '>',  -> $x, $y { $x >  $y }), ('ge', '>=', '>=', -> $x, $y { $x >= $y })) -> ($n, $raku, $s, &f) {
    %PRIMITIVES{"rat.$n"} = Primitive.new(:op("rat.$n"), :sig(F, F, B), :raku("infix:<$raku>(FatRat:D, FatRat:D)"),
        :smt(-> @a { smt-app($s, |@a) }), :eval(-> @v { so f(@v[0], @v[1]) }));
}
%PRIMITIVES{'rat.from-int'} = Primitive.new(:op<rat.from-int>, :sig(I, F), :raku('Int.FatRat (also the promotion of an Int operand of FatRat arithmetic)'),
    :smt(-> @a { smt-app('to_real', |@a) }), :eval(-> @v { @v[0].FatRat }));
%PRIMITIVES{'rat.new'} = Primitive.new(:op<rat.new>, :sig(I, I, F), :raku('FatRat.new(Int:D, Int:D)'),
    :pre(inz(1)), :smt(-> @a { smt-app('/', smt-app('to_real', @a[0]), smt-app('to_real', @a[1])) }),
    :eval(-> @v { @v[1] == 0 ?? Nil !! FatRat.new(@v[0], @v[1]) }),
    :note('a zero denominator is not a failure in Raku (the value behaves like +-Inf/NaN): unmodelled'));
%PRIMITIVES{'rat.floor'} = Primitive.new(:op<rat.floor>, :sig(F, I), :raku('FatRat.floor'),
    :smt(-> @a { smt-app('to_int', |@a) }), :eval(-> @v { @v[0].floor }), :note('SMT-LIB to_int is the floor'));

# ---------------------------------------------------- Num (M9) ----
#
# Num is IEEE 754 binary64 with round-to-nearest-even: SMT Float64.  NaN,
# +-Inf and -0e0 are values like any other (== is IEEE equality: NaN is not
# == to itself, -0e0 == 0e0).  Division by zero, of any Num (even 0e0/0e0),
# is an actual failure in Raku (X::Numeric::DivideByZero): a precondition.
for (('add', '+', 'fp.add'), ('sub', '-', 'fp.sub'), ('mul', '*', 'fp.mul')) -> ($n, $raku, $fp) {
    %PRIMITIVES{"num.$n"} = Primitive.new(:op("num.$n"), :sig(N, N, N), :raku("infix:<$raku>(Num:D, Num:D)"),
        :smt(-> @a { smt-app($fp, rne(), |@a) }),
        :eval(-> @v { $n eq 'add' ?? @v[0] + @v[1] !! $n eq 'sub' ?? @v[0] - @v[1] !! @v[0] * @v[1] }));
}
%PRIMITIVES{'num.div'} = Primitive.new(:op<num.div>, :sig(N, N, N), :raku('infix:</>(Num:D, Num:D)'),
    :pre(-> @a { p-holds(ir-prim('bool.not', B, ir-prim('num.is-zero', B, @a[1]))) }),
    :smt(-> @a { smt-app('fp.div', rne(), |@a) }), :eval(-> @v { @v[1] == 0 ?? Nil !! @v[0] / @v[1] }));
%PRIMITIVES{'num.neg'} = Primitive.new(:op<num.neg>, :sig(N, N), :raku('prefix:<->(Num:D)'),
    :smt(-> @a { smt-app('fp.neg', |@a) }), :eval(-> @v { -@v[0] }));
%PRIMITIVES{'num.abs'} = Primitive.new(:op<num.abs>, :sig(N, N), :raku('abs(Num:D)'),
    :smt(-> @a { smt-app('fp.abs', |@a) }), :eval(-> @v { @v[0].abs }));
%PRIMITIVES{'num.sqrt'} = Primitive.new(:op<num.sqrt>, :sig(N, N), :raku('sqrt(Num:D)'),
    :smt(-> @a { smt-app('fp.sqrt', rne(), |@a) }), :eval(-> @v { @v[0].sqrt }), :note('correctly rounded; sqrt of a negative is NaN'));
for (('eq', '==', 'fp.eq', -> $x, $y { $x == $y }), ('lt', '<', 'fp.lt', -> $x, $y { $x < $y }), ('le', '<=', 'fp.leq', -> $x, $y { $x <= $y }),
     ('gt', '>', 'fp.gt', -> $x, $y { $x > $y }), ('ge', '>=', 'fp.geq', -> $x, $y { $x >= $y })) -> ($n, $raku, $fp, &f) {
    %PRIMITIVES{"num.$n"} = Primitive.new(:op("num.$n"), :sig(N, N, B), :raku("infix:<$raku>(Num:D, Num:D)"),
        :smt(-> @a { smt-app($fp, |@a) }), :eval(-> @v { so f(@v[0], @v[1]) }));
}
# != is the negation of == (so NaN != NaN is True), as in Raku
%PRIMITIVES{'num.ne'} = Primitive.new(:op<num.ne>, :sig(N, N, B), :raku('infix:<!=>(Num:D, Num:D)'),
    :smt(-> @a { smt-app('not', smt-app('fp.eq', |@a)) }), :eval(-> @v { so @v[0] != @v[1] }));
%PRIMITIVES{'num.is-nan'} = Primitive.new(:op<num.is-nan>, :sig(N, B), :raku('Num.isNaN'),
    :smt(-> @a { smt-app('fp.isNaN', |@a) }), :eval(-> @v { so @v[0].isNaN }));
%PRIMITIVES{'num.is-zero'} = Primitive.new(:op<num.is-zero>, :sig(N, B), :raku('Num == 0 (0e0 or -0e0)'),
    :smt(-> @a { smt-app('fp.isZero', |@a) }), :eval(-> @v { so @v[0] == 0 }));
%PRIMITIVES{'num.from-int'} = Primitive.new(:op<num.from-int>, :sig(I, N), :raku('Int.Num (also the promotion of an Int operand of Num arithmetic)'),
    :smt(-> @a { SMT::LIB::smt-to-fp(@a[0]) }), :eval(-> @v { @v[0].Num }), :note('correctly rounded; beyond the range: +-Inf'));

# ---------------------------------------------------- Str (M9) ----
#
# Laws::Types::AsciiStr: ASCII without "\r" (experiments/m9/10).  On such
# strings every grapheme is one code point and stays one under
# concatenation, so Raku's .chars, substr, ~ and the codepoint order of
# lt/le/gt/ge agree with SMT-LIB strings (sequences of code points).  The
# set is closed under every operation below, and string literals in
# verified code must belong to it (checked by the frontend).
our sub str-wf-smt($s) is export {
    smt-app('str.in_re', $s, smt-app('re.*', smt-app('re.union',
        smt-app('re.range', slit("\x[0]"), slit("\x[c]")), smt-app('re.range', slit("\x[e]"), slit("\x[7f]")))))
}
%PRIMITIVES{'str.wf'} = Primitive.new(:op<str.wf>, :sig(S, B), :raku('Laws::Types::AsciiStr membership'),
    :smt(-> @a { str-wf-smt(@a[0]) }), :eval(-> @v { Laws::Types::is-ascii-str(@v[0]) }));
%PRIMITIVES{'str.cat'} = Primitive.new(:op<str.cat>, :sig(S, S, S), :raku('infix:<~>(Str:D, Str:D)'),
    :smt(-> @a { smt-app('str.++', |@a) }), :eval(-> @v { @v[0] ~ @v[1] }));
%PRIMITIVES{'str.chars'} = Primitive.new(:op<str.chars>, :sig(S, I), :raku('Str.chars'),
    :smt(-> @a { smt-app('str.len', |@a) }), :eval(-> @v { @v[0].chars }), :note('graphemes = code points on AsciiStr'));
%PRIMITIVES{'str.eq'} = Primitive.new(:op<str.eq>, :sig(S, S, B), :raku('infix:<eq>(Str:D, Str:D)'),
    :smt(-> @a { smt-app('=', |@a) }), :eval(-> @v { @v[0] eq @v[1] }));
%PRIMITIVES{'str.ne'} = Primitive.new(:op<str.ne>, :sig(S, S, B), :raku('infix:<ne>(Str:D, Str:D)'),
    :smt(-> @a { smt-app('not', smt-app('=', |@a)) }), :eval(-> @v { @v[0] ne @v[1] }));
%PRIMITIVES{'str.lt'} = Primitive.new(:op<str.lt>, :sig(S, S, B), :raku('infix:<lt>(Str:D, Str:D)'),
    :smt(-> @a { smt-app('str.<', |@a) }), :eval(-> @v { @v[0] lt @v[1] }), :note('lexicographic by code point'));
%PRIMITIVES{'str.le'} = Primitive.new(:op<str.le>, :sig(S, S, B), :raku('infix:<le>(Str:D, Str:D)'),
    :smt(-> @a { smt-app('str.<=', |@a) }), :eval(-> @v { @v[0] le @v[1] }));
%PRIMITIVES{'str.gt'} = Primitive.new(:op<str.gt>, :sig(S, S, B), :raku('infix:<gt>(Str:D, Str:D)'),
    :smt(-> @a { smt-app('str.<', @a[1], @a[0]) }), :eval(-> @v { @v[0] gt @v[1] }));
%PRIMITIVES{'str.ge'} = Primitive.new(:op<str.ge>, :sig(S, S, B), :raku('infix:<ge>(Str:D, Str:D)'),
    :smt(-> @a { smt-app('str.<=', @a[1], @a[0]) }), :eval(-> @v { @v[0] ge @v[1] }));
%PRIMITIVES{'str.starts-with'} = Primitive.new(:op<str.starts-with>, :sig(S, S, B), :raku('Str.starts-with(Str:D)'),
    :smt(-> @a { smt-app('str.prefixof', @a[1], @a[0]) }), :eval(-> @v { so @v[0].starts-with(@v[1]) }));
%PRIMITIVES{'str.ends-with'} = Primitive.new(:op<str.ends-with>, :sig(S, S, B), :raku('Str.ends-with(Str:D)'),
    :smt(-> @a { smt-app('str.suffixof', @a[1], @a[0]) }), :eval(-> @v { so @v[0].ends-with(@v[1]) }));
%PRIMITIVES{'str.contains'} = Primitive.new(:op<str.contains>, :sig(S, S, B), :raku('Str.contains(Str:D)'),
    :smt(-> @a { smt-app('str.contains', @a[0], @a[1]) }), :eval(-> @v { so @v[0].contains(@v[1]) }));
# substr: a start outside 0..chars, or a negative length, is an
# X::OutOfRange Failure in Raku (an actual failure: a precondition); a
# length past the end is clipped, as str.substr does
sub substr-pre(@a) {
    my $from-ok = p-and(p-holds(ir-prim('int.ge', B, @a[1], ir-int(0))),
                        p-holds(ir-prim('int.le', B, @a[1], ir-prim('str.chars', I, @a[0]))));
    @a == 3 ?? p-and($from-ok, p-holds(ir-prim('int.ge', B, @a[2], ir-int(0)))) !! $from-ok
}
%PRIMITIVES{'str.substr-from'} = Primitive.new(:op<str.substr-from>, :sig(S, I, S), :raku('Str.substr(Int:D)'),
    :pre(&substr-pre),
    :smt(-> @a { smt-app('str.substr', @a[0], @a[1], smt-app('-', smt-app('str.len', @a[0]), @a[1])) }),
    :eval(-> @v { 0 <= @v[1] <= @v[0].chars ?? @v[0].substr(@v[1]) !! Nil }));
%PRIMITIVES{'str.substr'} = Primitive.new(:op<str.substr>, :sig(S, I, I, S), :raku('Str.substr(Int:D, Int:D)'),
    :pre(&substr-pre),
    :smt(-> @a { smt-app('str.substr', |@a) }),
    :eval(-> @v { 0 <= @v[1] <= @v[0].chars && @v[2] >= 0 ?? @v[0].substr(@v[1], @v[2]) !! Nil }));
%PRIMITIVES{'int.str'} = Primitive.new(:op<int.str>, :sig(I, S), :raku('Int.Str (also prefix:<~>, and an Int operand of ~)'),
    :smt(-> @a { smt-app('ite', smt-app('>=', @a[0], ilit(0)), smt-app('str.from_int', @a[0]),
                         smt-app('str.++', slit('-'), smt-app('str.from_int', smt-app('-', @a[0])))) }),
    :eval(-> @v { @v[0].Str }), :note('str.from_int is only defined on non-negative integers'));

# --------------------------------------------------- Hash (M9) ----
#
# Laws::Types::IntHash / StrHash / BoolHash: exactly Hash, AsciiStr keys,
# values exactly of one type (experiments/m9/10).  A hash is modelled by
# its pairs sorted by key (codepoint order, as Raku's .sort on Str):
#   Hash.V = nil | cons(k: String, v: V, t: Hash.V)    with keys ascending.
# Sorted, the representation is canonical, so SMT = is Raku eqv, and the
# (unspecified) iteration order of a Raku hash never enters the model:
# only order-independent operations are interpreted.  Every operation
# below keeps the keys ascending (set inserts in order; merge is a
# sequence of sets); t/laws/01 checks this against Raku on random hashes.
sub hsort($e) { SMT::LIB::Sort.new(:name("Hash.{$e.name}")) }
sub hnil($e) { SMT::LIB::Var.new(:name("Hash.{$e.name}.nil"), :sort(hsort($e))) }
sub hsel($e, $f, $h) {
    my %r = k => SMT::LIB::StringSort, v => esort($e), t => hsort($e);
    smt-call(SMT::LIB::FunSig.new(:name("Hash.{$e.name}.$f"), :args(hsort($e),), :result(%r{$f})), $h)
}
sub hcons($e, $k, $v, $t) {
    smt-call(SMT::LIB::FunSig.new(:name("Hash.{$e.name}.cons"), :args(SMT::LIB::StringSort, esort($e), hsort($e)), :result(hsort($e))), $k, $v, $t)
}
sub his-nil($e, $h) { smt-app('=', $h, hnil($e)) }
our sub hash-datatype($e --> SMT::LIB::DeclareDatatype) is export {
    SMT::LIB::DeclareDatatype.new(:name("Hash.{$e.name}"), :constructors(
        SMT::LIB::Constructor.new(:name("Hash.{$e.name}.nil")),
        SMT::LIB::Constructor.new(:name("Hash.{$e.name}.cons"),
            :fields(["Hash.{$e.name}.k" => SMT::LIB::StringSort, "Hash.{$e.name}.v" => esort($e), "Hash.{$e.name}.t" => hsort($e)]))))
}
our sub hash-op(Str $base, $e --> Str) is export { "hash.$base:{$e.name}" }
for HASH-TYPES -> $e {
    my $n = $e.name;
    my ($H, $K) = hsort($e), SMT::LIB::StringSort;
    def-rec("Hash.$n.elems", ['h' => $H], SMT::LIB::IntSort, -> $f, $h {
        smt-app('ite', his-nil($e, $h), zero-int(), smt-app('+', ilit(1), smt-call($f, hsel($e, 't', $h)))) });
    def-rec("Hash.$n.exists", ['h' => $H, 'key' => $K], SMT::LIB::BoolSort, -> $f, $h, $key {
        smt-app('ite', his-nil($e, $h), SMT::LIB::BoolLit.new(:!value),
            smt-app('or', smt-app('=', hsel($e, 'k', $h), $key), smt-call($f, hsel($e, 't', $h), $key))) });
    # unspecified for a missing key: guarded by the precondition
    def-rec("Hash.$n.get", ['h' => $H, 'key' => $K], esort($e), -> $f, $h, $key {
        smt-app('ite', smt-app('or', his-nil($e, $h), smt-app('=', hsel($e, 'k', $h), $key)), hsel($e, 'v', $h),
            smt-call($f, hsel($e, 't', $h), $key)) });
    def-rec("Hash.$n.set", ['h' => $H, 'key' => $K, 'val' => esort($e)], $H, -> $f, $h, $key, $val {
        smt-app('ite', his-nil($e, $h), hcons($e, $key, $val, hnil($e)),
            smt-app('ite', smt-app('=', $key, hsel($e, 'k', $h)), hcons($e, $key, $val, hsel($e, 't', $h)),
                smt-app('ite', smt-app('str.<', $key, hsel($e, 'k', $h)), hcons($e, $key, $val, $h),
                    hcons($e, hsel($e, 'k', $h), hsel($e, 'v', $h), smt-call($f, hsel($e, 't', $h), $key, $val))))) });
    def-rec("Hash.$n.merge", ['a' => $H, 'b' => $H], $H, -> $f, $a, $b {
        smt-app('ite', his-nil($e, $b), $a,
            smt-call($f, rec-call("Hash.$n.set", $a, hsel($e, 'k', $b), hsel($e, 'v', $b)), hsel($e, 't', $b))) });
    def-rec("Hash.$n.keys", ['h' => $H], lsort(S), -> $f, $h {
        smt-app('ite', his-nil($e, $h), smt-nil(S), smt-cons(S, hsel($e, 'k', $h), smt-call($f, hsel($e, 't', $h)))) });
    # keys strictly ascending (this alone makes the representation canonical)
    def-rec("Hash.$n.sorted", ['h' => $H], SMT::LIB::BoolSort, -> $f, $h {
        my $t = hsel($e, 't', $h);
        smt-app('ite', his-nil($e, $h), SMT::LIB::BoolLit.new(:value),
            smt-app('and', smt-app('or', his-nil($e, $t), smt-app('str.<', hsel($e, 'k', $h), hsel($e, 'k', $t))), smt-call($f, $t))) });
    # keys (and Str values) are AsciiStr
    def-rec("Hash.$n.ascii", ['h' => $H], SMT::LIB::BoolSort, -> $f, $h {
        smt-app('ite', his-nil($e, $h), SMT::LIB::BoolLit.new(:value),
            smt-app('and', str-wf-smt(hsel($e, 'k', $h)), |($n eq 'Str' ?? (str-wf-smt(hsel($e, 'v', $h)),) !! ()),
                smt-call($f, hsel($e, 't', $h)))) });
    my $HT = HashT($e);
    %PRIMITIVES{hash-op('empty', $e)} = Primitive.new(:op(hash-op('empty', $e)), :sig($HT,), :raku('%() (empty Hash)'),
        :smt(-> @a { hnil($e) }), :eval(-> @v { my %h; %h }));
    %PRIMITIVES{hash-op('set', $e)} = Primitive.new(:op(hash-op('set', $e)), :sig($HT, S, $e, $HT), :raku('%(|$h, $k => $v)'),
        :smt(-> @a { rec-call("Hash.$n.set", |@a) }), :eval(-> @v { my %c = @v[0]; %c{@v[1]} = @v[2]; %c }),
        :note('a new Hash: the later pair wins'));
    %PRIMITIVES{hash-op('merge', $e)} = Primitive.new(:op(hash-op('merge', $e)), :sig($HT, $HT, $HT), :raku('%(|$a, |$b)'),
        :smt(-> @a { rec-call("Hash.$n.merge", |@a) }), :eval(-> @v { my %c = @v[0]; %c{.key} = .value for @v[1].pairs; %c }),
        :note('a new Hash: on a common key the value of $b wins'));
    %PRIMITIVES{hash-op('get', $e)} = Primitive.new(:op(hash-op('get', $e)), :sig($HT, S, $e), :raku('postcircumfix:<{ }>(Hash, Str)'),
        :pre(-> @a { p-holds(ir-prim(hash-op('exists', $e), B, @a[0], @a[1])) }),
        :smt(-> @a { rec-call("Hash.$n.get", |@a) }), :eval(-> @v { @v[0]{@v[1]}:exists ?? @v[0]{@v[1]} !! Nil }),
        :note('a missing key gives Any (not a value of the type): a precondition'));
    %PRIMITIVES{hash-op('exists', $e)} = Primitive.new(:op(hash-op('exists', $e)), :sig($HT, S, B), :raku('postcircumfix:<{ }>(Hash, Str, :exists)'),
        :smt(-> @a { rec-call("Hash.$n.exists", |@a) }), :eval(-> @v { so @v[0]{@v[1]}:exists }));
    %PRIMITIVES{hash-op('elems', $e)} = Primitive.new(:op(hash-op('elems', $e)), :sig($HT, I), :raku('Hash.elems'),
        :smt(-> @a { rec-call("Hash.$n.elems", |@a) }), :eval(-> @v { @v[0].elems }));
    %PRIMITIVES{hash-op('keys', $e)} = Primitive.new(:op(hash-op('keys', $e)), :sig($HT, S(S)), :raku('Hash.keys.sort (returns a Seq)'),
        :smt(-> @a { rec-call("Hash.$n.keys", |@a) }), :eval(-> @v { @v[0].keys.sort.List }),
        :note('.keys alone is in an unspecified order and is not interpreted; sorted, it is the keys in codepoint order'));
    %PRIMITIVES{hash-op('eq', $e)} = Primitive.new(:op(hash-op('eq', $e)), :sig($HT, $HT, B), :raku('infix:<eqv>(Hash, Hash)'),
        :smt(-> @a { smt-app('=', |@a) }), :eval(-> @v { @v[0] eqv @v[1] }),
        :note('the same keys with eqv values; canonical (sorted) representations are equal exactly then'));
    # internal (no Raku syntax): the cases of structural induction over hashes
    %PRIMITIVES{hash-op('cons', $e)} = Primitive.new(:op(hash-op('cons', $e)), :sig(S, $e, $HT, $HT), :raku('(internal: a first pair and the rest)'),
        :smt(-> @a { hcons($e, |@a) }), :eval(-> @v { my %c = @v[2]; %c{@v[0]} = @v[1]; %c }));
    %PRIMITIVES{hash-op('sorted', $e)} = Primitive.new(:op(hash-op('sorted', $e)), :sig($HT, B), :raku('(internal: the representation is canonical)'),
        :smt(-> @a { rec-call("Hash.$n.sorted", |@a) }), :eval(-> @v { True }));
    %PRIMITIVES{hash-op('wf', $e)} = Primitive.new(:op(hash-op('wf', $e)), :sig($HT, B), :raku("Laws::Types::{$n}Hash membership"),
        # SMT: sortedness only.  That the keys (and Str values) are AsciiStr is
        # not asserted: it would make the solver unfold a regular expression
        # over every key of a symbolic hash.  A weaker premise only proves
        # more (sound); a model is reported as a counterexample only after
        # the evaluator, which checks the full membership, confirms it.
        :smt(-> @a { rec-call("Hash.$n.sorted", |@a) }),
        :eval(-> @v { $n eq 'Int' ?? Laws::Types::is-int-hash(@v[0]) !! $n eq 'Str' ?? Laws::Types::is-str-hash(@v[0]) !! Laws::Types::is-bool-hash(@v[0]) }));
}

%PRIMITIVES{'list.sum:Int'} = Primitive.new(:op<list.sum:Int>, :sig(L(I), I), :raku('[+] List / List.sum'),
    :smt(-> @a { rec-call('List.Int.sum', @a[0]) }), :eval(-> @v { [+] @v[0].list }), :note('[+] () is 0'));
%PRIMITIVES{'list.product:Int'} = Primitive.new(:op<list.product:Int>, :sig(L(I), I), :raku('[*] List'),
    :smt(-> @a { rec-call('List.Int.product', @a[0]) }), :eval(-> @v { [*] @v[0].list }), :note('[*] () is 1'));


# ---------------------------------------------------- objects (M7) ----
#
# An object of an analysed class C is the record of its attribute values.
# This holds because the verifier only accepts classes whose objects are
# immutable (no `is rw`, no assignment to attributes), constructed by the
# default constructor (no new / BUILD / TWEAK of their own), and only
# analyses method calls whose receiver's class is known exactly (see
# experiments/m7).  The SMT encoding is a datatype with one constructor:
#   (declare-datatypes ((Obj.C 0)) (((Obj.C.new (Obj.C.a1 S1) ...))))
# Construction  C.new(:a1(v1), ...)  is  obj.new:C(v1, ...), with the
# attribute constraints (types, where clauses) as its precondition (Raku
# dies with X::TypeCheck::Assignment otherwise); attribute access ($!a,
# and the generated accessor .a) is  obj.get:C:a.

#| An object value for evaluation and counterexamples.
class ObjVal is export {
    has Str $.class is required;
    has @.names;
    has %.fields;
    method gist() { $!class ~ '.new(' ~ @!names.map({ ":{$_}({%!fields{$_}.raku})" }).join(', ') ~ ')' }
    method raku() { self.gist }
    method Str() { self.gist }
}


#| CORE methods interpreted on Int receivers (method name => primitive).
our constant INT-METHODS = %( abs => 'int.abs', FatRat => 'rat.from-int', Num => 'num.from-int', Str => 'int.str' );
our constant FATRAT-METHODS = %( floor => 'rat.floor', FatRat => 'id' );
#| CORE methods interpreted on Str receivers: name => (arity => primitive).
our constant STR-METHODS = %( chars => %(0 => 'str.chars'), Str => %(0 => 'id'),
    starts-with => %(1 => 'str.starts-with'), ends-with => %(1 => 'str.ends-with'), contains => %(1 => 'str.contains'),
    substr => %(1 => 'str.substr-from', 2 => 'str.substr') );
our constant NUM-METHODS = %( isNaN => 'num.is-nan', abs => 'num.abs', sqrt => 'num.sqrt', Num => 'id' );

#| Register an analysed class: its datatype and its primitives.
our sub register-class($c) is export {
    my $id = $c.identity;
    my $sn = obj-sort-name($id);
    my $sort = SMT::LIB::Sort.new(:name($sn));
    my @attrs = $c.attributes;
    my $ctor = SMT::LIB::Constructor.new(:name("$sn.new"), :fields(@attrs.map({ "{$sn}.{.name}" => smt-sort(.type) }).Array));
    %CLASSES{$id} = %( datatype => SMT::LIB::DeclareDatatype.new(:name($sn), :constructors($ctor,)), :@attrs );
    my $T = ObjT($id);
    my $csig = $ctor.sig($sort);
    my @names = @attrs.map(*.name);
    %PRIMITIVES{"obj.new:$id"} = Primitive.new(:op("obj.new:$id"), :sig(|@attrs.map(*.type), $T), :raku("$id.new (default constructor)"),
        :pre(-> @a { p-and(|(@attrs Z @a).map(-> ($at, $v) { |$at.premises.map({ substitute($_, %($at.it.name => $v)) }) })) }),
        :smt(-> @a { smt-call($csig, |@a) }),
        :eval(-> @v { ObjVal.new(:class($id), :@names, :fields(%(@names Z=> @v))) }),
        :note('a constraint violation dies with X::TypeCheck::Assignment'));
    for @attrs -> $at {
        my $gsig = SMT::LIB::FunSig.new(:name("{$sn}.{$at.name}"), :args($sort,), :result(smt-sort($at.type)));
        %PRIMITIVES{"obj.get:$id:{$at.name}"} = Primitive.new(:op("obj.get:$id:{$at.name}"), :sig($T, $at.type),
            :raku("\$!{$at.name} / {$id}.{$at.name} (generated accessor)"),
            :smt(-> @a { smt-call($gsig, @a[0]) }), :eval(-> @v { @v[0].fields{$at.name} }));
    }
}

#| The object model of the classes a text mentions (for cache keys and
#| evidence: a change to an attribute's type, where clause or default
#| changes what a constructor or accessor means).
our sub class-models(Str $text --> Hash) is export {
    my %out;
    for %CLASSES.keys.sort -> $id {
        next unless $text.contains("Obj[$id]") || $text.contains("obj.new:$id") || $text.contains("obj.get:$id:");
        %out{$id} = %CLASSES{$id}<attrs>.map({ "{.public ?? '.' !! '!'}{.name} {.type} required={.required} "
            ~ "default={.default.defined ?? .default.Str !! '-'} premises={.premises.map(*.Str).join(' & ')}" }).join('; ');
    }
    %out
}

#| Invariants of an object of class $id (attribute constraints).
our sub object-premises(Str $id, Laws::IR::Expr $v --> List) is export {
    my $c = %CLASSES{$id} // return ();
    $c<attrs>.map(-> $at { |$at.premises.map({ substitute($_, %($at.it.name => ir-prim("obj.get:$id:{$at.name}", $at.type, $v))) }) }).List
}

#| Foundation operations whose SMT definition is expressed through other
#| operations (for relevance filtering of facts: a fact about append is
#| relevant to a goal about reverse).
our %OP-DEPENDS = |ELEMENT-TYPES.map({ list-op('reverse', $_) => [list-op('append', $_)] }),
    # a hash parameter's premise (wf) includes sortedness; merge is a sequence of sets
    |HASH-TYPES.map({ hash-op('wf', $_) => [hash-op('sorted', $_)] }),
    |HASH-TYPES.map({ hash-op('merge', $_) => [hash-op('set', $_)] });

#| Equality of two IR values of the same type, as the operation the
#| foundation uses for it (Int ==, Bool ===, List eqv; Seqs by their values).
our sub ir-eq(Laws::IR::Expr $a, Laws::IR::Expr $b --> Laws::IR::Expr) is export {
    my $t = $a.type;
    given $t.name {
        when 'Int'  { ir-prim('int.eq', B, $a, $b) }
        when 'Bool' { ir-prim('bool.eq', B, $a, $b) }
        when 'FatRat' { ir-prim('rat.eq', B, $a, $b) }
        when 'Num' { ir-prim('num.eq', B, $a, $b) }
        when 'Str' { ir-prim('str.eq', B, $a, $b) }
        when 'Hash' { ir-prim(hash-op('eq', $t.params[0]), B, $a, $b) }
        when 'List' { ir-prim(list-op('eq', $t.params[0]), B, $a, $b) }
        when 'Seq'  { my $e = $t.params[0];
                      ir-prim(list-op('eq', $e), B, ir-prim(list-op('seq-list', $e), L($e), $a), ir-prim(list-op('seq-list', $e), L($e), $b)) }
        default { die "no equality for IR type $t" }
    }
}
our sub is-equality-op(Str $op --> Bool) is export { $op eq 'int.eq' || $op eq 'bool.eq' || $op eq 'rat.eq' || $op eq 'num.eq' || $op eq 'str.eq' || $op.starts-with('list.eq:') || $op.starts-with('hash.eq:') }

#| CORE methods interpreted on List / Seq receivers.  Method dispatch is
#| decided by the receiver's class; the receiver's type is known exactly
#| (List from Laws::Types, Seq from a CORE method), and the method found
#| must come from the CORE setting (defence against run-time patching).
# ------------------------------------------------- type objects (0.7.0) ----
#
# `Int $x` admits the type object Int (and those of its subclasses);
# `Int:U $x` admits only type objects.  Raku arithmetic on a type object
# warns and treats it as 0; the foundation treats any use of the value as
# requiring it to be defined (maybe.val), and a violation is *unmodelled*
# (never a confirmed failure).  Only .defined, // and the branches of a
# condition on .defined look at the definedness itself.
for MAYBE-TYPES -> $e {
    my $n = $e.name;
    my $M = MaybeT($e);
    my $msort = maybe-sort($e);
    my $val = SMT::LIB::FunSig.new(:name("Maybe.$n.val"), :args($msort,), :result(smt-sort($e)));
    my $some = SMT::LIB::FunSig.new(:name("Maybe.$n.some"), :args(smt-sort($e),), :result($msort));
    %PRIMITIVES{"maybe.defined:$n"} = Primitive.new(:op("maybe.defined:$n"), :sig($M, B), :raku('.defined'),
        :smt(-> @a { smt-app('not', smt-app('=', @a[0], smt-undef($e))) }), :eval(-> @v { @v[0] !~~ TypeObject }));
    %PRIMITIVES{"maybe.val:$n"} = Primitive.new(:op("maybe.val:$n"), :sig($M, $e), :raku("the value of a defined $n"),
        :pre(-> @a { p-holds(ir-prim("maybe.defined:$n", B, @a[0])) }), :smt(-> @a { smt-call($val, @a[0]) }),
        :eval(-> @v { @v[0] ~~ TypeObject ?? Nil !! @v[0] }),
        :note('using a type object as a value (Raku: a warning, and 0 or ""): outside the modelled semantics'));
    %PRIMITIVES{"maybe.some:$n"} = Primitive.new(:op("maybe.some:$n"), :sig($e, $M), :raku("a defined $n passed where $n (or {$n}:_) is accepted"),
        :smt(-> @a { smt-call($some, @a[0]) }), :eval(-> @v { @v[0] }));
}

our constant LIST-METHODS = set <elems reverse List map grep reduce sum>;
our constant ARRAY-METHODS = set <elems List map grep reduce sum>;   #= read-only Array methods (reverse etc. via .List)
our constant MUTATING-METHODS = set <push pop shift unshift append prepend splice ASSIGN-POS BIND-POS STORE>;
our constant LAZY-METHODS = set <lazy Seq iterator eager hyper race cache>;
our sub core-method-intact(Str $class, Str $method --> Bool) is export {
    my $type = $class eq 'List' ?? List !! $class eq 'Seq' ?? Seq !! $class eq 'Int' ?? Int !! $class eq 'Bool' ?? Bool
             !! $class eq 'FatRat' ?? FatRat !! $class eq 'Num' ?? Num !! $class eq 'Str' ?? Str !! $class eq 'Hash' ?? Hash !! $class eq 'Array' ?? Array
             !! $class eq 'Mu' ?? Mu !! return False;
    my $m = $type.^find_method($method) // return False;
    so ($m.file // '').starts-with('SETTING::')
}

#| IR signature table for Laws::IR::type-check.
our sub prim-signatures(--> Hash) is export {
    %(%PRIMITIVES.map({ .key => .value.sig.List }))
}

#| Mapping from resolved CORE routines (by identity) to primitives, keyed by
#| the IR types of the operands.  A call whose resolved routine is not
#| identical to the CORE object listed here is NOT interpreted.
our sub core-interpretation(Str $raku-name, Mu $resolved, @arg-types --> Str) is export {
    state %table = (
        'infix:<+>'   => ('&infix:<+>',   [(I, I) => 'int.add', (F, F) => 'rat.add', (N, N) => 'num.add']),
        'infix:<->'   => ('&infix:<->',   [(I, I) => 'int.sub', (F, F) => 'rat.sub', (N, N) => 'num.sub']),
        'infix:<*>'   => ('&infix:<*>',   [(I, I) => 'int.mul', (F, F) => 'rat.mul', (N, N) => 'num.mul']),
        'prefix:<->'  => ('&prefix:<->',  [(I,)   => 'int.neg', (F,) => 'rat.neg', (N,) => 'num.neg']),
        'infix:</>'   => ('&infix:</>',   [(F, F) => 'rat.div', (N, N) => 'num.div']),
        'sqrt'        => ('&sqrt',        [(N,) => 'num.sqrt']),
        'infix:<div>' => ('&infix:<div>', [(I, I) => 'int.div']),
        'infix:<mod>' => ('&infix:<mod>', [(I, I) => 'int.mod']),
        'infix:<%>'   => ('&infix:<%>',   [(I, I) => 'int.mod']),
        'infix:<%%>'  => ('&infix:<%%>',  [(I, I) => 'int.divisible']),
        'infix:<max>' => ('&infix:<max>', [(I, I) => 'int.max']),
        'infix:<min>' => ('&infix:<min>', [(I, I) => 'int.min']),
        'abs'         => ('&abs',         [(I,)   => 'int.abs', (N,) => 'num.abs']),
        'infix:<==>'  => ('&infix:<==>',  [(I, I) => 'int.eq', (F, F) => 'rat.eq', (N, N) => 'num.eq', (B, B) => 'bool.eq']),
        'infix:<!=>'  => ('&infix:<!=>',  [(I, I) => 'int.ne', (F, F) => 'rat.ne', (N, N) => 'num.ne']),
        'infix:«<»'   => ('&infix:«<»',   [(I, I) => 'int.lt', (F, F) => 'rat.lt', (N, N) => 'num.lt']),
        'infix:«<=»'  => ('&infix:«<=»',  [(I, I) => 'int.le', (F, F) => 'rat.le', (N, N) => 'num.le']),
        'infix:«>»'   => ('&infix:«>»',   [(I, I) => 'int.gt', (F, F) => 'rat.gt', (N, N) => 'num.gt']),
        'infix:«>=»'  => ('&infix:«>=»',  [(I, I) => 'int.ge', (F, F) => 'rat.ge', (N, N) => 'num.ge']),
        'infix:<===>' => ('&infix:<===>', [(B, B) => 'bool.eq', (S, S) => 'str.eq']),
        'infix:<~>'   => ('&infix:<~>',   [(S, S) => 'str.cat']),
        'prefix:<~>'  => ('&prefix:<~>',  [(S,) => 'id', (I,) => 'int.str']),
        'infix:<eq>'  => ('&infix:<eq>',  [(S, S) => 'str.eq']),
        'infix:<ne>'  => ('&infix:<ne>',  [(S, S) => 'str.ne']),
        'infix:<lt>'  => ('&infix:<lt>',  [(S, S) => 'str.lt']),
        'infix:<le>'  => ('&infix:<le>',  [(S, S) => 'str.le']),
        'infix:<gt>'  => ('&infix:<gt>',  [(S, S) => 'str.gt']),
        'infix:<ge>'  => ('&infix:<ge>',  [(S, S) => 'str.ge']),
        'chars'       => ('&chars',       [(S,) => 'str.chars']),
        'prefix:<!>'  => ('&prefix:<!>',  [(B,)   => 'bool.not']),
        'prefix:<not>'=> ('&prefix:<not>',[(B,)   => 'bool.not']),
        'infix:<&&>'  => ('&infix:<&&>',  [(B, B) => 'bool.and']),
        'infix:<and>' => ('&infix:<and>', [(B, B) => 'bool.and']),
        'infix:<||>'  => ('&infix:<||>',  [(B, B) => 'bool.or']),
        'infix:<or>'  => ('&infix:<or>',  [(B, B) => 'bool.or']),
    );
    my $entry = %table{$raku-name} // return Str;
    my $core = CORE::{$entry[0]} // return Str;
    return Str unless $resolved === $core;          # identity, not name
    for $entry[1].list -> $p {
        my @want = $p.key.list;
        next unless @want == @arg-types;
        next unless so (@want Z @arg-types).map(-> ($w, $g) { $w.same($g) }).all;
        return $p.value;
    }
    Str
}

#| Names of CORE routines the frontend recognises at all (for diagnostics).
our sub known-core-operation(Str $name --> Bool) is export {
    $name eq any(<infix:<+> infix:<-> infix:<*> prefix:<-> infix:<div> infix:<mod> infix:<%> infix:<%%>
                  infix:<max> infix:<min> abs infix:<==> infix:<!=> prefix:<!> prefix:<not>
                  infix:<&&> infix:<and> infix:<||> infix:<or> infix:</> sqrt infix:<===>
                  infix:<~> prefix:<~> infix:<eq> infix:<ne> infix:<lt> infix:<le> infix:<gt> infix:<ge> chars>, 'infix:«<»', 'infix:«<=»', 'infix:«>»', 'infix:«>=»')
}

#| Domain of a parameter type written in a signature.  Returns a hash with
#| the IR type and premises on the variable, or a reason it is unsupported.
our sub parameter-domain(Str $base, Mu $resolved, Str $smiley, Laws::IR::Var $v --> Hash) is export {
    if $base eq 'IntArray' | 'BoolArray' {
        return %( :reason("$base does not resolve to Laws::Types::$base (only the trusted subset from Laws::Types is interpreted)") )
            unless $resolved === ($base eq 'IntArray' ?? Laws::Types::IntArray !! Laws::Types::BoolArray);
        return %( :reason("{$base}:U admits no value") ) if $smiley eq 'U';
        return %( :type(ArrayT($base eq 'IntArray' ?? I !! B)), :premises([]) );
    }
    if $base eq 'IntHash' | 'StrHash' | 'BoolHash' {
        my %t = IntHash => (Laws::Types::IntHash, I), StrHash => (Laws::Types::StrHash, S), BoolHash => (Laws::Types::BoolHash, B);
        return %( :reason("$base does not resolve to Laws::Types::$base (only the trusted subset from Laws::Types is interpreted)") )
            unless $resolved === %t{$base}[0];
        return %( :reason("{$base}:U admits no value") ) if $smiley eq 'U';
        my $e = %t{$base}[1];
        return %( :type(HashT($e)), :premises([p-holds(ir-prim(hash-op('wf', $e), B, $v))]) );
    }
    if $base eq 'AsciiStr' {
        # the subset's where clause requires a defined value: no :D needed
        return %( :reason('AsciiStr does not resolve to Laws::Types::AsciiStr (only the trusted subset is interpreted)') )
            unless $resolved === Laws::Types::AsciiStr;
        return %( :reason("AsciiStr:U admits no value") ) if $smiley eq 'U';
        return %( :type(S), :premises([p-holds(ir-prim('str.wf', B, $v))]) );
    }
    if $base eq 'IntList' | 'BoolList' | 'FatRatList' | 'NumList' | 'StrList' {
        my %t = IntList => (Laws::Types::IntList, I), BoolList => (Laws::Types::BoolList, B), StrList => (Laws::Types::StrList, S),
                FatRatList => (Laws::Types::FatRatList, Laws::IR::FatRatT), NumList => (Laws::Types::NumList, Laws::IR::NumT);
        return %( :reason("$base does not resolve to Laws::Types::$base (only the trusted subset from Laws::Types is interpreted)") )
            unless $resolved === %t{$base}[0];
        return %( :reason("{$base}:U admits no value") ) if $smiley eq 'U';
        return %( :type(L(%t{$base}[1])), :premises([]) );
    }
    return %( :reason("associative type $base is not supported: use IntHash \$h, StrHash \$h or BoolHash \$h from Laws::Types") )
        if $base eq 'Hash' | 'Map' | 'Associative' | 'Bag' | 'Set' | 'Mix';
    return %( :reason("positional type $base is not a supported collection: use IntList \$xs / BoolList \$xs from Laws::Types "
                      ~ "(Int:D @xs also admits lazy arrays and arrays with holes)") ) if $base eq 'List' | 'Array' | 'Seq' | 'Positional';
    if $smiley ne 'D' {
        # Int, Bool, FatRat, Num without :D (0.7.0): a value or a type object
        if $base eq any(MAYBE-TYPES.map(*.name)) {
            my %d = parameter-domain($base, $resolved, 'D', $v);
            return %d if %d<reason>;
            return %( :reason("$base:{$smiley || '_'} with a constrained $base is not supported") ) if %d<premises>;
            my $M = MaybeT(%d<type>);
            my $mv = Laws::IR::Var.new(:name($v.name), :type($M));
            return %( :type($M), :premises($smiley eq 'U'
                ?? [p-not(p-holds(ir-prim("maybe.defined:$base", B, $mv)))] !! []) );
        }
        return %( :reason("parameter type $base without :D admits the type object $base (an undefined value); "
                          ~ "only Int, Bool, FatRat and Num (and collections from Laws::Types) may be used without :D") );
    }
    given $base {
        when 'Int' {
            return %( :reason('Int does not resolve to CORE Int') ) unless $resolved === Int;
            return %( :type(I), :premises([]) );
        }
        when 'Nat' {
            return %( :reason('Nat does not resolve to Laws::Types::Nat (only the trusted subset is interpreted)') )
                unless $resolved === Laws::Types::Nat;
            # Laws::Types: subset Nat of Int where * >= 0
            return %( :type(I), :premises([p-holds(ir-prim('int.ge', B, $v, ir-int(0)))]) );
        }
        when 'UInt' {
            return %( :reason('UInt does not resolve to CORE UInt') ) unless $resolved === UInt;
            # CORE: subset UInt of Int where * >= 0
            return %( :type(I), :premises([p-holds(ir-prim('int.ge', B, $v, ir-int(0)))]) );
        }
        when 'Bool' {
            return %( :reason('Bool does not resolve to CORE Bool') ) unless $resolved === Bool;
            return %( :type(B), :premises([]) );
        }
        when 'FatRat' {
            return %( :reason('FatRat does not resolve to CORE FatRat') ) unless $resolved === FatRat;
            return %( :type(F), :premises([]) );
        }
        when 'Num' {
            return %( :reason('Num does not resolve to CORE Num') ) unless $resolved === Num;
            return %( :type(N), :premises([]) );
        }
        when 'Str' {
            return %( :reason('Str:D admits strings whose characters combine (e.g. "e" ~ "\x[301]" is 1 character, "\r" ~ "\n" too), '
                ~ 'which SMT strings do not model; use AsciiStr from Laws::Types (experiments/m9/10)') );
        }
        when 'Rat' {
            return %( :reason('Rat is not modelled: its arithmetic silently degrades to Num when a denominator exceeds 64 bits '
                ~ '(experiments/m9/08); use FatRat for exact rationals') );
        }
        default { return %( :reason("parameter type $base is not supported by foundation {VERSION}") ) }
    }
}

#| Literal values.
our sub literal-int(Mu $v --> Laws::IR::Const) is export { ir-int($v.Int) }
our sub bool-literal(Mu $resolved --> Laws::IR::Const) is export {
    return ir-bool(True)  if $resolved === Bool::True;
    return ir-bool(False) if $resolved === Bool::False;
    Laws::IR::Const
}

#| Human-readable precondition of a primitive.
our sub precondition-text(Str $op --> Str) is export {
    return 'the index must be in range (0 <= index < elems); otherwise Raku returns Any or an X::OutOfRange Failure' if $op.starts-with('list.at');
    return 'the slice start must not be negative (X::OutOfRange)' if $op.starts-with('list.drop');
    return 'the divisor must not be zero (Raku then yields a FatRat with zero denominator, which is not modelled)' if $op eq 'rat.div';
    return 'the denominator must not be zero (FatRat.new(n, 0) is not modelled)' if $op eq 'rat.new';
    return 'the divisor must not be zero, 0e0 or -0e0 (X::Numeric::DivideByZero)' if $op eq 'num.div';
    return 'the start must be in 0..chars (X::OutOfRange)' if $op eq 'str.substr-from';
    return 'the key must exist (a missing key gives Any, not a value of the hash\'s type)' if $op.starts-with('hash.get:');
    return 'the start must be in 0..chars and the length not negative (X::OutOfRange)' if $op eq 'str.substr';
    return 'reduce with a 2-ary block needs at least two elements (it dies with "Too few positionals")' if $op.starts-with('list.reduce');
    return 'the index must be in 0..elems: a negative index dies (X::OutOfRange) and one past the end leaves holes (Any)' if $op.starts-with('list.store');
    return 'the Array must not be empty (X::Cannot::Empty)' if $op.starts-with('list.pop') || $op.starts-with('list.shift');
    return 'the value must be defined (a type object used as a value: Raku warns and treats it as 0 or "", outside the modelled semantics)'
        if $op.starts-with('maybe.val');
    'divisor must not be zero'
}

#| Precondition (failure-freedom) of a primitive application, or Nil.
our sub precondition(Laws::IR::Prim $p) is export {
    my $prim = %PRIMITIVES{$p.op} // die "unknown primitive {$p.op}";
    $prim.pre ?? $prim.pre.($p.args) !! Nil
}

#| Lower a primitive application given already-lowered SMT arguments.
our sub lower-prim(Str $op, @args) is export {
    my $prim = %PRIMITIVES{$op} // die "unknown primitive $op";
    $prim.smt.(@args)
}

#| Evaluate a primitive on closed values (used for normalization only).
#| Returns Nil if the precondition fails (never folds a failure).
our sub eval-prim(Str $op, @values) is export {
    my $prim = %PRIMITIVES{$op} // die "unknown primitive $op";
    return Nil if $op eq 'int.div' | 'int.mod' | 'int.divisible' && @values[1] == 0;
    $prim.eval.(@values)   # list.at / list.drop return Nil when their precondition fails
}

#| Describe the foundation (for reports, docs and cache keys).
our sub describe(--> Hash) is export {
    %( version => VERSION, rakudo-tested => RAKUDO-TESTED,
       primitives => %PRIMITIVES.sort(*.key).map({ %( op => .key, raku => .value.raku,
            signature => .value.sig.map(*.Str).join(' -> '), note => .value.note,
            precondition => (.value.pre ?? (.key.starts-with('list.at') ?? '0 <= index < elems' !! .key.starts-with('list.drop') ?? 'start >= 0'
                             !! .key.starts-with('list.reduce') ?? 'elems >= 2' !! .key.starts-with('str.substr') ?? '0 <= start <= chars, length >= 0' !! .key.starts-with('hash.get') ?? 'the key exists'
                             !! 'divisor != 0') !! '') ) }).Array,
       types => %( 'Nat' => 'Laws::Types::Nat: subset of Int where * >= 0', 'IntList' => 'Laws::Types::IntList: exactly List, eager, every element defined and exactly Int',
                   'BoolList' => 'Laws::Types::BoolList: exactly List, eager, every element defined and exactly Bool',
                   'FatRatList' => 'Laws::Types::FatRatList: exactly List, eager, every element defined and exactly FatRat',
                   'NumList' => 'Laws::Types::NumList: exactly List, eager, every element defined and exactly Num',
                   'AsciiStr' => 'Laws::Types::AsciiStr: exactly Str, ASCII without "\r"',
                   'StrList' => 'Laws::Types::StrList: exactly List, eager, every element an AsciiStr',
                   'IntHash' => 'Laws::Types::IntHash: exactly Hash, AsciiStr keys, values defined and exactly Int',
                   'StrHash' => 'Laws::Types::StrHash: exactly Hash, AsciiStr keys, values AsciiStr',
                   'BoolHash' => 'Laws::Types::BoolHash: exactly Hash, AsciiStr keys, values defined and exactly Bool' ) )
}
