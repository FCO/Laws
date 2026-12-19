#| Structured SMT-LIB 2.6 representation: sorts, typed terms, commands and
#| solver responses, with sort checking and (de)serialization through
#| C<SExpression>.  Nothing in this module talks to a solver process.
use SExpression;
unit module SMT::LIB;

#| SMT-LIB 2.6 lexical rules (differ from generic Lisp: strings use "" for an
#| embedded quote and have no backslash escapes; numerals have no sign and no
#| leading zeros; #x / #b literals exist).
class Dialect does SExpression::Dialect {
    method name(--> Str) { 'smt-lib-2.6' }
    method string-style(--> Str) { 'doubled-quote' }
    method radix-literals(--> Bool) { True }
}
our constant DIALECT = Dialect.new;

class SortError is Exception {
    has Str $.detail is required;
    method message() { "SMT sort error: $!detail" }
}
class SyntaxError is Exception {
    has Str $.detail is required;
    has $.position;
    method message() { "SMT-LIB syntax error{$!position ?? " at $!position" !! ''}: $!detail" }
}

sub sym-ok(Str $name --> Str) {
    # Any non-empty name without | or \ can be represented (quoted if needed).
    die SyntaxError.new(:detail("invalid symbol name {$name.raku}"))
        if $name eq '' || $name.contains('|') || $name.contains('\\');
    $name
}

# ---------------------------------------------------------------- sorts ----

class Sort {
    has Str $.name is required;
    has Sort @.params;
    method sexpr() {
        @!params ?? sx-list(sx-sym($!name), |@!params.map(*.sexpr)) !! sx-sym($!name)
    }
    method Str() { serialize-sexpr(self.sexpr, :dialect(DIALECT)) }
    method gist() { self.Str }
    method same(Sort $o --> Bool) {
        $o.name eq $!name && $o.params.elems == @!params.elems
            && so (@!params Z $o.params).map(-> ($a, $b) { $a.same($b) }).all
    }
    method is-numeric(--> Bool) { ($!name eq 'Int' || $!name eq 'Real') && !@!params }
}

our constant BoolSort = Sort.new(:name<Bool>);
our constant IntSort  = Sort.new(:name<Int>);
our constant RealSort = Sort.new(:name<Real>);
our constant StringSort = Sort.new(:name<String>);
#| Regular languages over strings (SMT-LIB Strings theory).
our constant RegLanSort = Sort.new(:name<RegLan>);
#| IEEE 754 binary64 (SMT-LIB FloatingPoint theory) and its rounding modes.
our constant Float64Sort = Sort.new(:name<Float64>);
our constant RoundingModeSort = Sort.new(:name<RoundingMode>);
our sub ArraySort(Sort $index, Sort $elem --> Sort) is export { Sort.new(:name<Array>, :params($index, $elem)) }
#| Finite sequences (Z3 / cvc5 sequence theory).
our sub SeqSort(Sort $elem --> Sort) is export { Sort.new(:name<Seq>, :params($elem)) }

# ---------------------------------------------------------------- terms ----

class BoolCoercionError is Exception {
    has $.term;
    method message() {
        "A symbolic SMT proposition ({$!term.Str}) cannot be used as a Raku Bool. "
        ~ "Use it with \$solver.assert / check, or combine with ∧ ∨ ¬ ⇒ (or smt-and/smt-or/smt-not)."
    }
}

class Term {
    has Sort $.sort is required;
    method sexpr() { ... }
    method Str() { serialize-sexpr(self.sexpr, :dialect(DIALECT)) }
    method gist() { self.Str }
    method raku() { self.^name ~ '(' ~ self.Str ~ ')' }
    #| Symbolic terms never coerce to a Raku Bool: that would silently
    #| evaluate a proposition eagerly.
    method Bool() { die BoolCoercionError.new(:term(self)) }
    method same(Term $o --> Bool) { $o.WHAT === self.WHAT && $o.sort.same($!sort) && $o.Str eq self.Str }
}

class IntLit is Term {
    has Int $.value is required;
    method new(Int:D :$value) { self.bless(:$value, :sort(IntSort)) }
    method sexpr() {
        $!value < 0 ?? sx-list(sx-sym('-'), sx-num(-$!value)) !! sx-num($!value)
    }
}

class BoolLit is Term {
    has Bool $.value is required;
    method new(Bool:D :$value) { self.bless(:$value, :sort(BoolSort)) }
    method sexpr() { sx-sym($!value ?? 'true' !! 'false') }
}

class RealLit is Term {
    has FatRat $.value is required;     #= exact (a Rat would degrade to a Num on large denominators)
    method new(Real:D :$value) { self.bless(:value($value.FatRat), :sort(RealSort)) }
    method sexpr() {
        my $abs = $!value.abs;
        my $n = $abs.numerator;
        my $d = $abs.denominator;
        my $t = $d == 1
            ?? SExpression::Decimal.new(:text("$n.0"))
            !! sx-list(sx-sym('/'), SExpression::Decimal.new(:text("$n.0")), SExpression::Decimal.new(:text("$d.0")));
        $!value < 0 ?? sx-list(sx-sym('-'), $t) !! $t
    }
}

#| SMT-LIB 2.6 string literals denote sequences of code points; the
#| theory reads \u{h..h} (and \uhhhh) escapes in the literal text.  Every
#| character outside printable ASCII, and the backslash itself, is written
#| as an escape, so the literal text is unambiguous.
our sub smt-str-escape(Str:D $v --> Str) is export {
    $v.ords.map({ 0x20 <= $_ <= 0x7E && $_ != 0x5C ?? .chr !! '\\u{' ~ .base(16).lc ~ '}' }).join
}
our sub smt-str-unescape(Str:D $raw --> Str) is export {
    $raw.subst(/ '\\u{' (<xdigit> ** 1..5) '}' | '\\u' (<xdigit> ** 4) /, { :16(~$0).chr }, :g)
}
class StrLit is Term {
    has Str $.value is required;     #= the string value (code points), not the literal text
    method new(Str:D :$value) { self.bless(:$value, :sort(StringSort)) }
    method sexpr() { sx-str(smt-str-escape($!value)) }
}

#| Reference to a declared constant or bound variable.
class Var is Term {
    has Str $.name is required;
    method sexpr() { SExpression::Symbol.new(:name(sym-ok($!name))) }
}

#| Signature of a function symbol (builtin or declared).
class FunSig {
    has Str  $.name is required;
    has Sort @.args;
    has Sort $.result is required;
    method sexpr-decl() {
        sx-list(sx-sym('declare-fun'), SExpression::Symbol.new(:name(sym-ok($!name))),
            sx-list(|@!args.map(*.sexpr)), $!result.sexpr)
    }
}

#| A binary64 literal: (fp sign exponent significand), or the special values.
#| The bits are those of the Raku Num itself, so the literal is exact.
class FPLit is Term {
    has Num $.value is required;
    method new(Num:D :$value) { self.bless(:$value, :sort(Float64Sort)) }
    our sub bits(Num $n --> Int) { my $b = Buf.new(0 xx 8); $b.write-num64(0, $n, LittleEndian); $b.read-uint64(0, LittleEndian) }
    our sub from-bits(Int $u --> Num) { my $b = Buf.new(0 xx 8); $b.write-uint64(0, $u, LittleEndian); $b.read-num64(0, LittleEndian) }
    method sexpr() {
        my sub special($name) { sx-list(sx-sym('_'), sx-sym($name), sx-num(11), sx-num(53)) }
        return special('NaN') if $!value.isNaN;
        return special($!value > 0 ?? '+oo' !! '-oo') if $!value == Inf | -Inf;
        my $u = bits($!value);
        sx-list(sx-sym('fp'),
            SExpression::Numeral.new(:value($u +> 63), :radix(2), :digits(1)),
            SExpression::Numeral.new(:value(($u +> 52) +& 0x7FF), :radix(2), :digits(11)),
            SExpression::Numeral.new(:value($u +& (2**52 - 1)), :radix(2), :digits(52)))
    }
}

class App is Term {
    has Str  $.op is required;
    has Term @.args;
    has @.indices;     #= for indexed identifiers like (_ extract 7 0); Ints
    method sexpr() {
        my $head = @!indices
            ?? sx-list(sx-sym('_'), SExpression::Symbol.new(:name($!op)), |@!indices.map({ sx-num($_) }))
            !! SExpression::Symbol.new(:name(sym-ok($!op)));
        @!args ?? sx-list($head, |@!args.map(*.sexpr)) !! $head
    }
}

#| The empty sequence of a given sequence sort: (as seq.empty (Seq E)).
class SeqEmpty is Term {
    method new(Sort:D :$sort) {
        die SortError.new(:detail("seq.empty needs a Seq sort, got {$sort.Str}")) unless $sort.name eq 'Seq';
        self.bless(:$sort)
    }
    method sexpr() { sx-list(sx-sym('as'), sx-sym('seq.empty'), self.sort.sexpr) }
}

#| A lambda term (higher-order logic extension supported by Z3 and cvc5);
#| its sort is (Array P1 … Pn R).
class Lambda is Term {
    has @.bindings;   #= Pair name => Sort
    has Term $.body is required;
    method new(:@bindings!, Term:D :$body!) {
        die SortError.new(:detail("lambda needs at least one parameter")) unless @bindings;
        self.bless(:@bindings, :$body, :sort(Sort.new(:name<Array>, :params(|@bindings.map(*.value), $body.sort))))
    }
    method sexpr() {
        sx-list(sx-sym('lambda'),
            sx-list(|@!bindings.map({ sx-list(SExpression::Symbol.new(:name(sym-ok(.key))), .value.sexpr) })),
            $!body.sexpr)
    }
}

class Quant is Term {
    has Str $.kind is required where 'forall' | 'exists';
    has @.bindings;   #= list of Pair name => Sort
    has Term $.body is required;
    method sexpr() {
        sx-list(sx-sym($!kind),
            sx-list(|@!bindings.map({ sx-list(SExpression::Symbol.new(:name(sym-ok(.key))), .value.sexpr) })),
            $!body.sexpr)
    }
}

class Let is Term {
    has @.bindings;   #= list of Pair name => Term
    has Term $.body is required;
    method sexpr() {
        sx-list(sx-sym('let'),
            sx-list(|@!bindings.map({ sx-list(SExpression::Symbol.new(:name(sym-ok(.key))), .value.sexpr) })),
            $!body.sexpr)
    }
}

# Builtin operator typing.  Each entry returns the result sort or dies.
my sub all-same(@args, Str $op) {
    die SortError.new(:detail("'$op' needs at least 2 arguments")) if @args.elems < 2;
    my $s = @args[0].sort;
    for @args -> $a {
        die SortError.new(:detail("'$op' arguments must have the same sort, got {@args.map(*.sort.Str).join(', ')}"))
            unless $a.sort.same($s);
    }
    $s
}
my sub need(@args, Sort $s, Str $op, Int $min = 1) {
    die SortError.new(:detail("'$op' needs at least $min argument(s)")) if @args.elems < $min;
    for @args -> $a {
        die SortError.new(:detail("'$op' expects {$s.Str} arguments, got {$a.sort.Str} ({$a.Str})"))
            unless $a.sort.same($s);
    }
}
my sub numeric(@args, Str $op, Int $min = 1) {
    die SortError.new(:detail("'$op' needs at least $min argument(s)")) if @args.elems < $min;
    my $s = @args[0].sort;
    die SortError.new(:detail("'$op' expects Int or Real arguments, got {$s.Str}")) unless $s.is-numeric;
    need(@args, $s, $op, $min);
    $s
}

my sub seq-arg(@args, Str $op, Int $n) {
    for @args[^$n] -> $a {
        die SortError.new(:detail("'$op' expects a Seq argument, got {$a.sort.Str}")) unless $a.sort.name eq 'Seq';
    }
}

our %BUILTINS = (
    'not'      => -> @a { need(@a, BoolSort, 'not'); die SortError.new(:detail("'not' takes 1 argument")) unless @a == 1; BoolSort },
    'and'      => -> @a { need(@a, BoolSort, 'and', 1); BoolSort },
    'or'       => -> @a { need(@a, BoolSort, 'or', 1); BoolSort },
    'xor'      => -> @a { need(@a, BoolSort, 'xor', 2); BoolSort },
    '=>'       => -> @a { need(@a, BoolSort, '=>', 2); BoolSort },
    '='        => -> @a { all-same(@a, '='); BoolSort },
    'distinct' => -> @a { all-same(@a, 'distinct'); BoolSort },
    'ite'      => -> @a {
        die SortError.new(:detail("'ite' takes 3 arguments")) unless @a == 3;
        need([@a[0]], BoolSort, 'ite');
        all-same(@a[1, 2], 'ite')
    },
    # Strings theory (the subset Laws lowers to)
    'str.++'       => -> @a { need(@a, StringSort, 'str.++', 2); StringSort },
    'str.len'      => -> @a { die SortError.new(:detail("'str.len' takes 1 argument")) unless @a == 1; need(@a, StringSort, 'str.len'); IntSort },
    'str.<'        => -> @a { die SortError.new(:detail("'str.<' takes 2 arguments")) unless @a == 2; need(@a, StringSort, 'str.<', 2); BoolSort },
    'str.<='       => -> @a { die SortError.new(:detail("'str.<=' takes 2 arguments")) unless @a == 2; need(@a, StringSort, 'str.<=', 2); BoolSort },
    'str.substr'   => -> @a { die SortError.new(:detail("'str.substr' takes 3 arguments")) unless @a == 3;
                              need([@a[0]], StringSort, 'str.substr'); need(@a[1, 2], IntSort, 'str.substr', 2); StringSort },
    |(<str.prefixof str.suffixof str.contains>.map: -> $op { $op => -> @a {
        die SortError.new(:detail("'$op' takes 2 arguments")) unless @a == 2; need(@a, StringSort, $op, 2); BoolSort } }),
    'str.from_int' => -> @a { die SortError.new(:detail("'str.from_int' takes 1 argument")) unless @a == 1; need(@a, IntSort, 'str.from_int'); StringSort },
    'str.in_re'    => -> @a { die SortError.new(:detail("'str.in_re' takes 2 arguments")) unless @a == 2;
                              need([@a[0]], StringSort, 'str.in_re'); need([@a[1]], RegLanSort, 'str.in_re'); BoolSort },
    're.*'         => -> @a { die SortError.new(:detail("'re.*' takes 1 argument")) unless @a == 1; need(@a, RegLanSort, 're.*'); RegLanSort },
    're.union'     => -> @a { need(@a, RegLanSort, 're.union', 2); RegLanSort },
    're.range'     => -> @a { die SortError.new(:detail("'re.range' takes 2 arguments")) unless @a == 2; need(@a, StringSort, 're.range', 2); RegLanSort },
    '+'   => -> @a { numeric(@a, '+', 1) },
    '*'   => -> @a { numeric(@a, '*', 1) },
    '-'   => -> @a { numeric(@a, '-', 1) },
    '<'   => -> @a { numeric(@a, '<', 2); BoolSort },
    '<='  => -> @a { numeric(@a, '<=', 2); BoolSort },
    '>'   => -> @a { numeric(@a, '>', 2); BoolSort },
    '>='  => -> @a { numeric(@a, '>=', 2); BoolSort },
    'div' => -> @a { need(@a, IntSort, 'div', 2); IntSort },
    'mod' => -> @a { need(@a, IntSort, 'mod', 2); die SortError.new(:detail("'mod' takes 2 arguments")) unless @a == 2; IntSort },
    'abs' => -> @a { need(@a, IntSort, 'abs', 1); IntSort },
    '/'   => -> @a { need(@a, RealSort, '/', 2); RealSort },
    'to_real' => -> @a { need(@a, IntSort, 'to_real', 1); RealSort },
    'to_int'  => -> @a { need(@a, RealSort, 'to_int', 1); IntSort },
    'is_int'  => -> @a { need(@a, RealSort, 'is_int', 1); BoolSort },
    'seq.len'   => -> @a { seq-arg(@a, 'seq.len', 1); IntSort },
    'seq.++'    => -> @a { die SortError.new(:detail("'seq.++' needs at least 2 arguments")) if @a < 2; seq-arg(@a, 'seq.++', @a.elems); all-same(@a, 'seq.++') },
    'seq.unit'  => -> @a { die SortError.new(:detail("'seq.unit' takes 1 argument")) unless @a == 1; SeqSort(@a[0].sort) },
    'seq.nth'   => -> @a { die SortError.new(:detail("'seq.nth' takes 2 arguments")) unless @a == 2; seq-arg(@a, 'seq.nth', 1);
                           need([@a[1]], IntSort, 'seq.nth'); @a[0].sort.params[0] },
    'seq.extract' => -> @a { die SortError.new(:detail("'seq.extract' takes 3 arguments")) unless @a == 3; seq-arg(@a, 'seq.extract', 1);
                           need(@a[1, 2], IntSort, 'seq.extract'); @a[0].sort },
    'seq.map'   => -> @a {
        die SortError.new(:detail("'seq.map' takes a function and a sequence")) unless @a == 2 && @a[0].sort.name eq 'Array' && @a[0].sort.params == 2;
        seq-arg([@a[1]], 'seq.map', 1);
        die SortError.new(:detail("'seq.map' function domain does not match the sequence element sort"))
            unless @a[0].sort.params[0].same(@a[1].sort.params[0]);
        SeqSort(@a[0].sort.params[1])
    },
    'RNE'     => -> @a { die SortError.new(:detail("'RNE' takes no arguments")) if @a; RoundingModeSort },
    |(<fp.add fp.sub fp.mul fp.div>.map: -> $op { $op => -> @a {
        die SortError.new(:detail("'$op' takes a rounding mode and 2 arguments")) unless @a == 3;
        need([@a[0]], RoundingModeSort, $op); need(@a[1, 2], Float64Sort, $op, 2); Float64Sort } }),
    'fp.sqrt' => -> @a { die SortError.new(:detail("'fp.sqrt' takes a rounding mode and 1 argument")) unless @a == 2;
                         need([@a[0]], RoundingModeSort, 'fp.sqrt'); need([@a[1]], Float64Sort, 'fp.sqrt'); Float64Sort },
    |(<fp.neg fp.abs>.map: -> $op { $op => -> @a { die SortError.new(:detail("'$op' takes 1 argument")) unless @a == 1; need(@a, Float64Sort, $op); Float64Sort } }),
    |(<fp.eq fp.lt fp.leq fp.gt fp.geq>.map: -> $op { $op => -> @a { need(@a, Float64Sort, $op, 2); BoolSort } }),
    |(<fp.isNaN fp.isInfinite fp.isZero fp.isNormal fp.isSubnormal fp.isNegative fp.isPositive>.map: -> $op {
        $op => -> @a { die SortError.new(:detail("'$op' takes 1 argument")) unless @a == 1; need(@a, Float64Sort, $op); BoolSort } }),
    'select'  => -> @a {
        die SortError.new(:detail("'select' takes 2 arguments")) unless @a == 2 && @a[0].sort.name eq 'Array';
        need([@a[1]], @a[0].sort.params[0], 'select'); @a[0].sort.params[1]
    },
    'store'   => -> @a {
        die SortError.new(:detail("'store' takes 3 arguments")) unless @a == 3 && @a[0].sort.name eq 'Array';
        need([@a[1]], @a[0].sort.params[0], 'store'); need([@a[2]], @a[0].sort.params[1], 'store'); @a[0].sort
    },
);

#| ((_ to_fp 11 53) RNE x) for a Real or Int x (Int via to_real): the
#| correctly rounded binary64 value.
our sub smt-to-fp(Term $x --> App) is export {
    my $r = $x.sort.same(IntSort) ?? smt-app('to_real', $x) !! $x;
    die SortError.new(:detail("to_fp expects Int or Real, got {$x.sort.Str}")) unless $r.sort.same(RealSort);
    App.new(:op<to_fp>, :indices(11, 53), :args(smt-app('RNE'), $r), :sort(Float64Sort))
}

#| Build a builtin application with sort checking.
our sub smt-app(Str:D $op, *@args --> App) is export {
    my &typer = %BUILTINS{$op} // die SortError.new(:detail("unknown builtin '$op'"));
    my @t = @args.map: { $_ ~~ Term ?? $_ !! lift($_) };
    App.new(:$op, :args(@t), :sort(typer(@t)))
}

#| Apply a declared function symbol, checking argument sorts.
our sub smt-call(FunSig:D $f, *@args --> App) is export {
    my @t = @args.map: { $_ ~~ Term ?? $_ !! lift($_) };
    die SortError.new(:detail("'{$f.name}' expects {$f.args.elems} argument(s), got {@t.elems}"))
        unless @t.elems == $f.args.elems;
    for @t Z $f.args -> ($a, $s) {
        die SortError.new(:detail("argument of '{$f.name}' must be {$s.Str}, got {$a.sort.Str}"))
            unless $a.sort.same($s);
    }
    App.new(:op($f.name), :args(@t), :sort($f.result))
}

#| Convert an ordinary Raku value into a literal term.  Only plain data is
#| accepted, so interpolated values can never become solver commands.
our sub lift($v --> Term) is export {
    given $v {
        when Term  { $v }
        when Bool  { BoolLit.new(:value($v)) }
        when Int   { IntLit.new(:value($v)) }
        when Rat | FatRat { RealLit.new(:value($v)) }
        when Num   { FPLit.new(:value($v)) }
        when Str   { StrLit.new(:value($v)) }
        default    { die SortError.new(:detail("cannot use a {$v.^name} as an SMT term")) }
    }
}

our sub smt-forall(@bindings, Term:D $body --> Quant) is export {
    need([$body], BoolSort, 'forall');
    Quant.new(:kind<forall>, :@bindings, :$body, :sort(BoolSort))
}
our sub smt-exists(@bindings, Term:D $body --> Quant) is export {
    need([$body], BoolSort, 'exists');
    Quant.new(:kind<exists>, :@bindings, :$body, :sort(BoolSort))
}

# ------------------------------------------------------------- commands ----

class Command {
    method sexpr() { ... }
    method Str() { serialize-sexpr(self.sexpr, :dialect(DIALECT)) }
    method gist() { self.Str }
    #| What response this command produces: 'check-sat', 'model', 'values',
    #| 'info', 'unsat-core', 'echo' or 'none' (only "success" with :print-success)
    method response-kind(--> Str) { 'none' }
}

#| A value usable as an SMT-LIB attribute value: literal or symbol.
sub attr-value($v) {
    given $v {
        when Bool { sx-sym($v ?? 'true' !! 'false') }
        when Int  { die SyntaxError.new(:detail("negative option value")) if $v < 0; sx-num($v) }
        when Str  { sx-str($v) }
        when SExpression::Node { $v }
        default   { die SyntaxError.new(:detail("unsupported option value {$v.^name}")) }
    }
}
sub kw-ok(Str $k --> Str) {
    die SyntaxError.new(:detail("invalid keyword {$k.raku}")) unless DIALECT.is-simple-symbol($k);
    $k
}

class SetLogic is Command {
    has Str $.logic is required;
    method sexpr() { sx-list(sx-sym('set-logic'), sx-sym(kw-ok($!logic))) }
}
class SetOption is Command {
    has Str $.option is required;
    has $.value is required;
    method sexpr() { sx-list(sx-sym('set-option'), sx-kw(kw-ok($!option)), attr-value($!value)) }
}
class SetInfo is Command {
    has Str $.key is required;
    has $.value is required;
    method sexpr() { sx-list(sx-sym('set-info'), sx-kw(kw-ok($!key)), attr-value($!value)) }
}
class DeclareSort is Command {
    has Str $.name is required;
    has Int $.arity = 0;
    method sexpr() { sx-list(sx-sym('declare-sort'), SExpression::Symbol.new(:name(sym-ok($!name))), sx-num($!arity)) }
}
class DeclareConst is Command {
    has Str  $.name is required;
    has Sort $.sort is required;
    method sexpr() { sx-list(sx-sym('declare-const'), SExpression::Symbol.new(:name(sym-ok($!name))), $!sort.sexpr) }
}
class DeclareFun is Command {
    has FunSig $.sig is required;
    method sexpr() { $!sig.sexpr-decl }
}
class DefineFun is Command {
    has Str  $.name is required;
    has @.params;          #= Pair name => Sort
    has Sort $.result is required;
    has Term $.body is required;
    has Bool $.recursive = False;
    method sexpr() {
        sx-list(sx-sym($!recursive ?? 'define-fun-rec' !! 'define-fun'),
            SExpression::Symbol.new(:name(sym-ok($!name))),
            sx-list(|@!params.map({ sx-list(SExpression::Symbol.new(:name(sym-ok(.key))), .value.sexpr) })),
            $!result.sexpr, $!body.sexpr)
    }
}
#| A constructor of an algebraic datatype: name and named fields (selectors).
class Constructor {
    has Str $.name is required;
    has @.fields;          #= Pair selector-name => Sort
    method sig(Sort $dt --> FunSig) { FunSig.new(:$!name, :args(@!fields.map(*.value)), :result($dt)) }
    method selector-sigs(Sort $dt) { @!fields.map({ FunSig.new(:name(.key), :args($dt,), :result(.value)) }) }
}
#| (declare-datatypes ((Name 0)) ((constructors…))): one non-parametric
#| algebraic datatype, possibly recursive.
class DeclareDatatype is Command {
    has Str $.name is required;
    has Constructor @.constructors;
    method sort(--> Sort) { Sort.new(:name($!name)) }
    method sexpr() {
        sx-list(sx-sym('declare-datatypes'),
            sx-list(sx-list(SExpression::Symbol.new(:name(sym-ok($!name))), sx-num(0))),
            sx-list(sx-list(|@!constructors.map(-> $c {
                $c.fields
                    ?? sx-list(SExpression::Symbol.new(:name(sym-ok($c.name))),
                           |$c.fields.map({ sx-list(SExpression::Symbol.new(:name(sym-ok(.key))), .value.sexpr) }))
                    !! sx-list(SExpression::Symbol.new(:name(sym-ok($c.name))))
            }))))
    }
}

class Assert is Command {
    has Term $.term is required;
    has Str  $.label;       #= optional :named label for unsat cores
    submethod TWEAK() {
        die SortError.new(:detail("assert needs a Bool term, got {$!term.sort.Str}: {$!term.Str}"))
            unless $!term.sort.same(BoolSort);
    }
    method sexpr() {
        my $t = $!label
            ?? sx-list(sx-sym('!'), $!term.sexpr, sx-kw('named'), SExpression::Symbol.new(:name(sym-ok($!label))))
            !! $!term.sexpr;
        sx-list(sx-sym('assert'), $t)
    }
}
class CheckSat is Command {
    method sexpr() { sx-list(sx-sym('check-sat')) }
    method response-kind(--> Str) { 'check-sat' }
}
class CheckSatAssuming is Command {
    has Term @.assumptions;
    method sexpr() { sx-list(sx-sym('check-sat-assuming'), sx-list(|@!assumptions.map(*.sexpr))) }
    method response-kind(--> Str) { 'check-sat' }
}
class GetModel is Command {
    method sexpr() { sx-list(sx-sym('get-model')) }
    method response-kind(--> Str) { 'model' }
}
class GetValue is Command {
    has Term @.terms;
    method sexpr() { sx-list(sx-sym('get-value'), sx-list(|@!terms.map(*.sexpr))) }
    method response-kind(--> Str) { 'values' }
}
class GetInfo is Command {
    has Str $.key is required;
    method sexpr() { sx-list(sx-sym('get-info'), sx-kw(kw-ok($!key))) }
    method response-kind(--> Str) { 'info' }
}
class GetUnsatCore is Command {
    method sexpr() { sx-list(sx-sym('get-unsat-core')) }
    method response-kind(--> Str) { 'unsat-core' }
}
class GetProof is Command {
    method sexpr() { sx-list(sx-sym('get-proof')) }
    method response-kind(--> Str) { 'proof' }
}
class Push is Command {
    has Int $.n = 1;
    method sexpr() { sx-list(sx-sym('push'), sx-num($!n)) }
}
class Pop is Command {
    has Int $.n = 1;
    method sexpr() { sx-list(sx-sym('pop'), sx-num($!n)) }
}
class Reset is Command { method sexpr() { sx-list(sx-sym('reset')) } }
class ResetAssertions is Command { method sexpr() { sx-list(sx-sym('reset-assertions')) } }
class Exit  is Command { method sexpr() { sx-list(sx-sym('exit')) } }
class Echo  is Command {
    has Str $.text is required;
    method sexpr() { sx-list(sx-sym('echo'), sx-str($!text)) }
    method response-kind(--> Str) { 'echo' }
}

#| A script is an ordered list of commands.
class Script {
    has Command @.commands;
    method Str() { @!commands.map(*.Str).join("\n") ~ "\n" }
    method gist() { self.Str }
}

# ------------------------------------------------------------ responses ----

class Model {
    has %.values;        #= name => Term (literal) for constants
    has %.functions;     #= name => SExpression node of the definition
    method value(Str $name) { %!values{$name} }
    method raku-value(Str $name) {
        my $t = %!values{$name} // return Nil;
        literal-to-raku($t)
    }
    method gist() {
        %!values.sort(*.key).map({ "{.key} = {.value.Str}" }).join(', ')
    }
}

our sub literal-to-raku(Term $t) is export {
    given $t {
        when IntLit  { $t.value }
        when BoolLit { $t.value }
        when RealLit { $t.value }
        when FPLit   { $t.value }
        when StrLit  { $t.value }
        when SeqEmpty { () }
        when App {
            given $t.op {
                when 'seq.unit' { my $v = literal-to-raku($t.args[0]); $v.defined ?? ($v,) !! Nil }
                when 'seq.++'   {
                    my @parts = $t.args.map({ literal-to-raku($_) });
                    @parts.grep(!*.defined) ?? Nil !! @parts.map(*.list).flat.List
                }
                default { Nil }
            }
        }
        default      { Nil }
    }
}

class Response {
    has Str $.kind is required;  #= success unsupported error sat unsat unknown model values info echo unsat-core proof other
    has $.payload;
    has SExpression::Node $.raw;
    method gist() { $!kind ~ ($!payload.defined ?? " {$!payload.gist}" !! '') }
}

# ------------------------------------------------- SExpression -> AST -------

#| Tracks declared symbols (with push/pop scopes) for sort checking.
class Context {
    has @!frames = [{ consts => {}, funs => {}, sorts => {} },];

    method push-frame() { @!frames.push: { consts => {}, funs => {}, sorts => {} } }
    method pop-frame(Int $n = 1) {
        die SyntaxError.new(:detail("pop {$n} exceeds push depth {@!frames.elems - 1}")) if $n > @!frames.elems - 1;
        @!frames.pop for ^$n;
    }
    method depth(--> Int) { @!frames.elems - 1 }
    method declare-const(Str $name, Sort $sort) { self!fresh($name); @!frames[*-1]<consts>{$name} = $sort }
    method declare-fun(FunSig $f) {
        self!fresh($f.name);
        if $f.args { @!frames[*-1]<funs>{$f.name} = $f }
        else { @!frames[*-1]<consts>{$f.name} = $f.result }
    }
    method declare-sort(Str $name, Int $arity) { @!frames[*-1]<sorts>{$name} = $arity }
    method !fresh(Str $name) {
        die SyntaxError.new(:detail("symbol '$name' is already declared")) if self.lookup-const($name) || self.lookup-fun($name);
        die SyntaxError.new(:detail("'$name' is a builtin")) if %BUILTINS{$name}:exists || $name eq 'true' | 'false';
    }
    method lookup-const(Str $name) { for @!frames.reverse { return .<consts>{$name} if .<consts>{$name}:exists }; Nil }
    method lookup-fun(Str $name)   { for @!frames.reverse { return .<funs>{$name}   if .<funs>{$name}:exists };   Nil }
    method lookup-sort(Str $name)  { for @!frames.reverse { return .<sorts>{$name}  if .<sorts>{$name}:exists };  Nil }
    method apply(Command $c) {
        given $c {
            when DeclareConst { self.declare-const(.name, .sort) }
            when DeclareFun   { self.declare-fun(.sig) }
            when DefineFun    { self.declare-fun(FunSig.new(:name(.name), :args(.params.map(*.value)), :result(.result))) }
            when DeclareSort  { self.declare-sort(.name, .arity) }
            when DeclareDatatype {
                self.declare-sort(.name, 0);
                my $dt = .sort;
                for .constructors -> $c {
                    self.declare-fun($c.sig($dt));
                    self.declare-fun($_) for $c.selector-sigs($dt);
                }
            }
            when Push         { self.push-frame for ^.n }
            when Pop          { self.pop-frame(.n) }
            when Reset        { @!frames = [{ consts => {}, funs => {}, sorts => {} },] }
        }
    }
}

sub syn(Str $detail, $node?) { SyntaxError.new(:$detail, :position($node ?? $node.position !! Nil)) }

our sub parse-sort(SExpression::Node $n, Context $ctx? --> Sort) is export {
    given $n {
        when SExpression::Symbol {
            given $n.name {
                when 'Bool' { return BoolSort }
                when 'Int'  { return IntSort }
                when 'Real' { return RealSort }
                when 'String' { return StringSort }
                when 'RegLan' { return RegLanSort }
                when 'Float64' { return Float64Sort }
                when 'RoundingMode' { return RoundingModeSort }
                default {
                    return Sort.new(:name($n.name)) if $ctx && $ctx.lookup-sort($n.name).defined;
                    die syn("unknown sort '{$n.name}'", $n);
                }
            }
        }
        when SExpression::List {
            die syn("bad sort", $n) unless $n.items && $n.items[0] ~~ SExpression::Symbol;
            if $n.items[0].name eq '_' && $n.items == 4 && $n.items[1] ~~ SExpression::Symbol && $n.items[1].name eq 'FloatingPoint' {
                return Float64Sort if $n.items[2] ~~ SExpression::Numeral && $n.items[2].value == 11 && $n.items[3].value == 53;
                die syn("only binary64 ((_ FloatingPoint 11 53)) is supported", $n);
            }
            my @p = $n.items[1..*].map({ parse-sort($_, $ctx) });
            return ArraySort(|@p) if $n.items[0].name eq 'Array' && @p == 2;
            return SeqSort(|@p) if $n.items[0].name eq 'Seq' && @p == 1;
            return Sort.new(:name($n.items[0].name), :params(@p)) if $ctx && $ctx.lookup-sort($n.items[0].name).defined;
            die syn("unknown sort constructor '{$n.items[0].name}'", $n);
        }
        default { die syn("bad sort", $n) }
    }
}

#| Parse a term.  %bound maps locally bound names (quantifier/let) to sorts.
#| &splice resolves interpolation placeholders (see SMT DSL) to Terms.
our sub parse-term(SExpression::Node $n, Context $ctx, %bound = {}, :&splice --> Term) is export {
    given $n {
        when SExpression::Numeral {
            die syn("bit-vector literals are not supported", $n) if $n.radix != 10;
            return IntLit.new(:value($n.value));
        }
        when SExpression::Decimal { return RealLit.new(:value($n.value)) }
        when SExpression::String  { return StrLit.new(:value(smt-str-unescape($n.value))) }
        when SExpression::Symbol {
            my $name = $n.name;
            if &splice && !$n.quoted && $name.starts-with('?interp-') {
                return splice($name);
            }
            return BoolLit.new(:value(True))  if $name eq 'true'  && !$n.quoted;
            return BoolLit.new(:value(False)) if $name eq 'false' && !$n.quoted;
            return smt-app($name) if $name eq 'RNE' && !$n.quoted && !(%bound{$name}:exists);
            return Var.new(:$name, :sort(%bound{$name})) if %bound{$name}:exists;
            with $ctx.lookup-const($name) { return Var.new(:$name, :sort($_)) }
            die syn("undeclared symbol '$name'", $n);
        }
        when SExpression::List {
            die syn("empty application", $n) unless $n.items;
            my $head = $n.items[0];
            if $head ~~ SExpression::List && $head.items == 4 && $head.items[0] ~~ SExpression::Symbol && $head.items[0].name eq '_'
                    && $head.items[1] ~~ SExpression::Symbol && $head.items[1].name eq 'to_fp' {
                # ((_ to_fp 11 53) RNE x): the only indexed function used (binary64)
                die syn("only (_ to_fp 11 53) is supported", $n) unless $head.items[2].value == 11 && $head.items[3].value == 53;
                my @args = $n.items[1..*].map({ parse-term($_, $ctx, %bound, :&splice) });
                die syn("to_fp takes a rounding mode and a value", $n) unless @args == 2 && @args[0].sort.same(RoundingModeSort);
                return smt-to-fp(@args[1]);
            }
            die syn("unsupported term head", $n) unless $head ~~ SExpression::Symbol;
            my $h = $head.name;
            if $h eq '_' && !$head.quoted && $n.items == 4 && $n.items[1] ~~ SExpression::Symbol
                    && $n.items[1].name eq any(<+zero -zero +oo -oo NaN>) {
                die syn("only binary64 special values are supported", $n) unless $n.items[2].value == 11 && $n.items[3].value == 53;
                return FPLit.new(:value(%( '+zero' => 0e0, '-zero' => -0e0, '+oo' => Inf, '-oo' => -Inf, 'NaN' => NaN ){$n.items[1].name}));
            }
            if $h eq 'fp' && !$head.quoted && $n.items == 4 && $n.items[1..3].all ~~ SExpression::Numeral {
                my ($sg, $ex, $mt) = $n.items[1..3];
                my sub width($x) { ($x.digits // 0) * ($x.radix == 16 ?? 4 !! $x.radix == 2 ?? 1 !! 0) }
                die syn("only binary64 fp literals are supported", $n) unless width($sg) == 1 && width($ex) == 11 && width($mt) == 52;
                return FPLit.new(:value(FPLit::from-bits(($sg.value +< 63) +| ($ex.value +< 52) +| $mt.value)));
            }
            if $h eq 'forall' | 'exists' && !$head.quoted {
                die syn("$h needs bindings and a body", $n) unless $n.items == 3 && $n.items[1] ~~ SExpression::List;
                my %inner = %bound;
                my @b;
                for $n.items[1].items -> $b {
                    die syn("bad binding", $b) unless $b ~~ SExpression::List && $b.items == 2 && $b.items[0] ~~ SExpression::Symbol;
                    my $s = parse-sort($b.items[1], $ctx);
                    %inner{$b.items[0].name} = $s;
                    @b.push: $b.items[0].name => $s;
                }
                my $body = parse-term($n.items[2], $ctx, %inner, :&splice);
                return $h eq 'forall' ?? smt-forall(@b, $body) !! smt-exists(@b, $body);
            }
            if $h eq 'let' && !$head.quoted {
                die syn("let needs bindings and a body", $n) unless $n.items == 3 && $n.items[1] ~~ SExpression::List;
                my %inner = %bound;
                my @b;
                for $n.items[1].items -> $b {
                    die syn("bad let binding", $b) unless $b ~~ SExpression::List && $b.items == 2 && $b.items[0] ~~ SExpression::Symbol;
                    my $t = parse-term($b.items[1], $ctx, %bound, :&splice);
                    @b.push: $b.items[0].name => $t;
                }
                %inner{.key} = .value.sort for @b;
                my $body = parse-term($n.items[2], $ctx, %inner, :&splice);
                return Let.new(:bindings(@b), :$body, :sort($body.sort));
            }
            if $h eq 'as' && !$head.quoted && $n.items == 3 && $n.items[1] ~~ SExpression::Symbol && $n.items[1].name eq 'seq.empty' {
                return SeqEmpty.new(:sort(parse-sort($n.items[2], $ctx)));
            }
            if $h eq 'lambda' && !$head.quoted {
                die syn("lambda needs bindings and a body", $n) unless $n.items == 3 && $n.items[1] ~~ SExpression::List;
                my %inner = %bound;
                my @b;
                for $n.items[1].items -> $b {
                    die syn("bad binding", $b) unless $b ~~ SExpression::List && $b.items == 2 && $b.items[0] ~~ SExpression::Symbol;
                    my $s = parse-sort($b.items[1], $ctx);
                    %inner{$b.items[0].name} = $s;
                    @b.push: $b.items[0].name => $s;
                }
                return Lambda.new(:bindings(@b), :body(parse-term($n.items[2], $ctx, %inner, :&splice)));
            }
            if $h eq '!' && !$head.quoted {
                # annotation: keep the term, drop attributes
                return parse-term($n.items[1], $ctx, %bound, :&splice);
            }
            my @args = $n.items[1..*].map({ parse-term($_, $ctx, %bound, :&splice) });
            if %BUILTINS{$h}:exists && !$head.quoted {
                # '-' with one numeral literal argument is a negative literal
                if $h eq '-' && @args == 1 && @args[0] ~~ IntLit { return IntLit.new(:value(-@args[0].value)) }
                if $h eq '-' && @args == 1 && @args[0] ~~ RealLit { return RealLit.new(:value(-@args[0].value)) }
                if $h eq '/' && @args == 2 && @args.all ~~ RealLit { return RealLit.new(:value(@args[0].value / @args[1].value)) }
                return smt-app($h, |@args);
            }
            with $ctx.lookup-fun($h) { return smt-call($_, |@args) }
            die syn("undeclared function '$h'", $n);
        }
        default { die syn("unsupported term", $n) }
    }
}

sub expect-symbol(SExpression::Node $n, Str $what --> Str) {
    die syn("expected $what", $n) unless $n ~~ SExpression::Symbol;
    $n.name
}

#| Parse one command; updates $ctx for declarations.
our sub parse-command(SExpression::Node $n, Context $ctx, :&splice --> Command) is export {
    die syn("a command must be a list", $n) unless $n ~~ SExpression::List && $n.items && $n.items[0] ~~ SExpression::Symbol;
    my @i = $n.items;
    my $c = do given @i[0].name {
        when 'set-logic'     { SetLogic.new(:logic(expect-symbol(@i[1], 'logic'))) }
        when 'set-option'    {
            die syn("set-option needs :keyword value", $n) unless @i == 3 && @i[1] ~~ SExpression::Keyword;
            SetOption.new(:option(@i[1].name), :value(@i[2]))
        }
        when 'set-info'      {
            die syn("set-info needs :keyword value", $n) unless @i == 3 && @i[1] ~~ SExpression::Keyword;
            SetInfo.new(:key(@i[1].name), :value(@i[2]))
        }
        when 'declare-sort'  { DeclareSort.new(:name(expect-symbol(@i[1], 'sort name')), :arity(@i[2] ?? @i[2].value !! 0)) }
        when 'declare-const' {
            die syn("declare-const needs a name and a sort", $n) unless @i == 3;
            DeclareConst.new(:name(expect-symbol(@i[1], 'constant name')), :sort(parse-sort(@i[2], $ctx)))
        }
        when 'declare-fun'   {
            die syn("declare-fun needs name, argument sorts and result sort", $n) unless @i == 4 && @i[2] ~~ SExpression::List;
            DeclareFun.new(:sig(FunSig.new(:name(expect-symbol(@i[1], 'function name')),
                :args(@i[2].items.map({ parse-sort($_, $ctx) })), :result(parse-sort(@i[3], $ctx)))))
        }
        when 'define-fun' | 'define-fun-rec' {
            die syn("{@i[0].name} needs name, params, sort and body", $n) unless @i == 5 && @i[2] ~~ SExpression::List;
            my $name = expect-symbol(@i[1], 'function name');
            my @params = @i[2].items.map: -> $p {
                die syn("bad parameter", $p) unless $p ~~ SExpression::List && $p.items == 2;
                expect-symbol($p.items[0], 'parameter') => parse-sort($p.items[1], $ctx)
            };
            my $result = parse-sort(@i[3], $ctx);
            my $rec = @i[0].name eq 'define-fun-rec';
            $ctx.declare-fun(FunSig.new(:$name, :args(@params.map(*.value)), :$result)) if $rec;
            my $body = parse-term(@i[4], $ctx, %(@params.map({ .key => .value })), :&splice);
            die SortError.new(:detail("body of '$name' has sort {$body.sort.Str}, declared {$result.Str}"))
                unless $body.sort.same($result);
            my $cmd = DefineFun.new(:$name, :@params, :$result, :$body, :recursive($rec));
            return $cmd if $rec;   # already declared in context
            $cmd
        }
        when 'declare-datatypes' {
            # one non-parametric datatype: ((Name 0)) ((ctor (sel Sort) ...) ...)
            die syn("declare-datatypes: only one non-parametric datatype is supported", $n)
                unless @i == 3 && @i[1] ~~ SExpression::List && @i[1].items == 1 && @i[1].items[0] ~~ SExpression::List
                    && @i[1].items[0].items == 2 && (@i[1].items[0].items[1] ~~ SExpression::Numeral) && @i[1].items[0].items[1].value == 0
                    && @i[2] ~~ SExpression::List && @i[2].items == 1 && @i[2].items[0] ~~ SExpression::List;
            my $name = expect-symbol(@i[1].items[0].items[0], 'datatype name');
            my sub fsort($x) { $x ~~ SExpression::Symbol && $x.name eq $name ?? Sort.new(:$name) !! parse-sort($x, $ctx) }
            my @ctors = @i[2].items[0].items.map: -> $c {
                die syn("bad constructor", $c) unless $c ~~ SExpression::List && $c.items && $c.items[0] ~~ SExpression::Symbol;
                Constructor.new(:name(expect-symbol($c.items[0], 'constructor')), :fields($c.items[1..*].map(-> $f {
                    die syn("bad selector", $f) unless $f ~~ SExpression::List && $f.items == 2;
                    expect-symbol($f.items[0], 'selector') => fsort($f.items[1])
                }).Array))
            };
            DeclareDatatype.new(:$name, :constructors(@ctors))
        }
        when 'assert'        {
            die syn("assert takes one term", $n) unless @i == 2;
            Assert.new(:term(parse-term(@i[1], $ctx, :&splice)))
        }
        when 'check-sat'     { CheckSat.new }
        when 'check-sat-assuming' { CheckSatAssuming.new(:assumptions(@i[1].items.map({ parse-term($_, $ctx, :&splice) }))) }
        when 'get-model'     { GetModel.new }
        when 'get-value'     {
            die syn("get-value takes a list of terms", $n) unless @i == 2 && @i[1] ~~ SExpression::List;
            GetValue.new(:terms(@i[1].items.map({ parse-term($_, $ctx, :&splice) })))
        }
        when 'get-info'      { GetInfo.new(:key(@i[1].name)) }
        when 'get-unsat-core' { GetUnsatCore.new }
        when 'push'          { Push.new(:n(@i[1] ?? @i[1].value !! 1)) }
        when 'pop'           { Pop.new(:n(@i[1] ?? @i[1].value !! 1)) }
        when 'reset'         { Reset.new }
        when 'reset-assertions' { ResetAssertions.new }
        when 'exit'          { Exit.new }
        when 'echo'          { Echo.new(:text(@i[1].value)) }
        default { die syn("unsupported command '{@i[0].name}'", $n) }
    };
    $ctx.apply($c);
    $c
}

#| Parse SMT-LIB script text into commands.
our sub parse-script(Str:D $src, Context :$ctx = Context.new, :&splice --> Script) is export {
    Script.new(:commands(parse-sexprs($src, :dialect(DIALECT)).map({ parse-command($_, $ctx, :&splice) })))
}

#| Interpret a solver response node given the command that produced it.
our sub parse-response(SExpression::Node $n, Str $expected, Context $ctx? --> Response) is export {
    if $n ~~ SExpression::Symbol {
        given $n.name {
            when 'success' | 'unsupported' { return Response.new(:kind($_), :raw($n)) }
            when 'sat' | 'unsat' | 'unknown' {
                return Response.new(:kind($_), :raw($n)) if $expected eq 'check-sat';
            }
        }
    }
    if $n ~~ SExpression::List && $n.head-symbol eq 'error' && $n.items == 2 && $n.items[1] ~~ SExpression::String {
        return Response.new(:kind<error>, :payload($n.items[1].value), :raw($n));
    }
    given $expected {
        when 'model' {
            if $n ~~ SExpression::List {
                my @defs = $n.items;
                @defs.shift if @defs && @defs[0] ~~ SExpression::Symbol && @defs[0].name eq 'model';  # older z3 form
                my %values; my %functions;
                my $mctx = $ctx // Context.new;
                for @defs -> $d {
                    next unless $d ~~ SExpression::List && $d.head-symbol eq 'define-fun' && $d.items == 5;
                    my $name = $d.items[1].name;
                    if $d.items[2].items == 0 {
                        my $t = try parse-term($d.items[4], $mctx);
                        if $t ~~ IntLit | BoolLit | RealLit | StrLit || ($t.defined && literal-to-raku($t).defined) { %values{$name} = $t }
                        else { %functions{$name} = $d }
                    } else {
                        %functions{$name} = $d;
                    }
                }
                return Response.new(:kind<model>, :payload(Model.new(:%values, :%functions)), :raw($n));
            }
        }
        when 'values' {
            if $n ~~ SExpression::List {
                my @pairs = $n.items.map: -> $p {
                    my $v = try parse-term($p.items[1], $ctx // Context.new);
                    serialize-sexpr($p.items[0], :dialect(DIALECT)) => ($v // $p.items[1])
                };
                return Response.new(:kind<values>, :payload(@pairs), :raw($n));
            }
        }
        when 'info'  { return Response.new(:kind<info>, :payload($n), :raw($n)) }
        when 'echo'  { return Response.new(:kind<echo>, :payload($n ~~ SExpression::String ?? $n.value !! $n.gist), :raw($n)) }
        when 'unsat-core' { return Response.new(:kind<unsat-core>, :payload($n), :raw($n)) }
        when 'proof' { return Response.new(:kind<proof>, :payload($n), :raw($n)) }
    }
    Response.new(:kind<other>, :payload($n), :raw($n))
}
