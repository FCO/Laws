#| RakuAST -> Laws IR.
#|
#| Works on the compiler's own resolution: a variable is identified by the
#| declaration the compiler resolved it to, an operator or call by the
#| routine object it resolved to.  Only constructs with an entry in the
#| trusted semantic foundation, or calls to definitions analysed here, are
#| translated; everything else raises UnsupportedError with its location.
#|
#| Compiler-internal details are isolated in the small adapter section
#| below (RakuAST is experimental and version-sensitive).
use experimental :rakuast;
use Laws::IR;
use Laws::Diagnostic;
use Laws::Semantics;
use Laws::Frontend::Source;
use Digest::SHA256::Native;
unit module Laws::Frontend::Extract;

constant I = Laws::IR::IntT;
constant B = Laws::IR::BoolT;
constant F = Laws::IR::FatRatT;
constant N = Laws::IR::NumT;
constant S = Laws::IR::StrT;

# ------------------------------------------------------ RakuAST adapter ----
# Everything that touches RakuAST APIs whose shape may change between
# Rakudo releases is collected here.

our sub compile-source(Str:D $src --> Mu) is export {
    # NB: the caller must have run the lexical pre-screen first: .AST
    # executes compile-time code.
    $src.AST
}
sub origin-from(Mu $node --> Int) {
    my $o = try $node.origin;
    $o ?? $o.from !! -1
}
sub resolved(Mu $node) {
    return Nil unless $node.^can('resolution');
    my $r = try $node.resolution;
    $r // Nil
}
sub ctv(Mu $decl) {
    return Nil unless $decl.defined;
    my $v = try $decl.compile-time-value;
    $v
}
sub is-setting(Mu $decl --> Bool) { $decl ~~ RakuAST::Declaration::External::Setting }

#| An expression statement without a statement modifier (`if`, `unless`,
#| `with`, `for`, `while`, ...).  A modifier changes the meaning of the
#| statement; only plain statements are interpreted (statement-level
#| assignments handle `if` / `unless` themselves).
our sub plain-stmt(Mu $s --> Bool) is export {
    $s ~~ RakuAST::Statement::Expression && !$s.condition-modifier.defined && !$s.loop-modifier.defined
}

sub infix-name(Str $op --> Str) { $op ~~ /<[<>]>/ ?? "infix:«$op»" !! "infix:<$op>" }
sub prefix-name(Str $op --> Str) { "prefix:<$op>" }
our constant CHAINING = set('==', '!=', '<', '<=', '>', '>=', 'eq', 'ne', 'lt', 'le', 'gt', 'ge', '===', 'eqv', '!eqv');

# ------------------------------------------------------------ context ----

#| Maps compiler declarations to IR variables and routines to identities.
class Context is export {
    has Rewrite $.rewrite is required;
    has Str $.unit is required;               #= qualified unit name
    has %.vars;                               #= declaration WHICH => Laws::IR::Var
    has %.subs;                               #= RakuAST::Sub WHICH => identity
    has %.sub-results;                        #= identity => Laws::IR::Type (return type)
    has %.sub-problems;                       #= identity => message (routines outside the subset)
    has Str $.provenance = '';
    has Str $.current;                        #= identity of the routine being extracted
    has %.used-names;                         #= names already given to IR variables
    has %.classes;                            #= type object WHICH => class/role identity (Milestone 7)
    has %.class-info;                         #= class/role identity => analysis (see analyse-classes)
    has Laws::IR::Var $.self-var;             #= `self` inside a method
    has Str $.self-class;                     #= the exact class of `self`
    has %.role-instance;                      #= role identity => class identity (role law instances)

    method loc(Mu $node --> Laws::IR::Loc) {
        my $f = origin-from($node);
        $f < 0 ?? Laws::IR::Loc.new(:file($!rewrite.file)) !! $!rewrite.loc($f)
    }
    method unsupported(Mu $node, Str $construct, Str $reason, Str :$capability = '') {
        die UnsupportedError.new(:$construct, :$reason, :loc(self.loc($node)), :$capability);
    }
    method fresh-var(Str $name, Laws::IR::Type $type, Mu $decl, Laws::IR::Loc $loc --> Laws::IR::Var) {
        # distinct declarations get distinct IR names (shadowing-safe)
        my $n = $name;
        if %!used-names{$name}:exists { $n = $name ~ '%' ~ ++%!used-names{$name} }
        else { %!used-names{$name} = 0 }
        my $v = Laws::IR::Var.new(:name($n), :$type, :$loc, :$!provenance);
        %!vars{$decl.WHICH} = $v;
        $v
    }
    method with-provenance(Str $p) { self.clone(:provenance($p)) }
    #| A fresh scope for one routine or theorem (shares routine tables).
    method scope(Str :$provenance = '', Str :$current --> Context) {
        self.clone(:vars({}), :used-names({}), :$provenance, :$current)
    }
}

#| A parameter typed by a role: the law is verified once per analysed class
#| doing the role (the frontend catches this and instantiates it).
class RoleParam is Exception is export {
    has Str $.role is required;
    method message() { "parameter typed by role {$!role}" }
}

#| The analysed class or role a type node denotes (its identity), if any.
sub class-of(Mu $resolved, Context $ctx --> Str) {
    return Str unless $ctx.classes;
    (try $ctx.classes{$resolved.WHICH}) // Str
}

#| `where { .WHAT === C }` (or =:=): the value's class is exactly C.
sub exactness-clause(Mu $w, Mu $class-type --> Bool) {
    return False unless $w ~~ RakuAST::Block;
    my @st = $w.body.statement-list.statements;
    return False unless @st == 1 && plain-stmt(@st[0]);
    my $e = @st[0].expression;
    return False unless $e ~~ RakuAST::ApplyInfix && $e.infix ~~ RakuAST::Infix && $e.infix.operator eq '===' | '=:=';
    my $d = resolved($e.infix);
    return False unless $d.defined && is-setting($d) && ctv($d) === CORE::{'&' ~ infix-name($e.infix.operator)};
    my $l = $e.left;
    return False unless $l ~~ RakuAST::Term::TopicCall && $l.call ~~ RakuAST::Call::Method
        && ($l.call.name ~~ Str ?? $l.call.name !! $l.call.name.canonicalize) eq 'WHAT';
    my $r = $e.right;
    return False unless $r ~~ RakuAST::Type::Simple;
    ctv(resolved($r)) === $class-type
}
sub curried-what(Mu $w --> Bool) {
    # *.WHAT === C : the * is not curried through .WHAT (it is the WHAT of
    # Whatever), so the clause rejects every value
    $w ~~ RakuAST::ApplyInfix && $w.left ~~ RakuAST::ApplyPostfix && $w.left.operand ~~ RakuAST::Term::Whatever
        && $w.left.postfix ~~ RakuAST::Call::Method && ($w.left.postfix.name ~~ Str ?? $w.left.postfix.name !! $w.left.postfix.name.canonicalize) eq 'WHAT'
}

#| IR type (and premises over $v) of a parameter/attribute/return whose type
#| is an analysed class or role; Nil if the type is not one.
sub object-domain(Mu $node, Str $base, Str $smiley, Mu $resolved, @where, Laws::IR::Var $v, Context $ctx, Str $what --> Hash) {
    my $cid = class-of($resolved, $ctx) // return Nil;
    my $info = $ctx.class-info{$cid};
    $ctx.unsupported($node, "$what type", "class $cid is not in the supported subset: {$info<problem>}",
        :capability('analysis of the class')) if $info<problem>;
    $ctx.unsupported($node, "$what type", "{$base}:{$smiley || '_'}: only defined objects ({$base}:D) are supported") unless $smiley eq 'D';
    my @rest = @where;
    if $info<kind> eq 'role' {
        with $ctx.role-instance{$cid} -> $c {
            return %( :type(ObjT($c)), :premises(object-premises($c, $v).Array), :where(@rest), :exact );
        }
        die RoleParam.new(:role($cid));
    }
    my $exact = @rest.first({ exactness-clause($_, $resolved) });
    if @rest.first(&curried-what) {
        $ctx.unsupported($node, 'where clause', "*.WHAT === $base does not constrain the class: the * is not curried through "
            ~ ".WHAT, so the clause rejects every value; write where \{ .WHAT === $base \}");
    }
    unless $exact.defined {
        $ctx.unsupported($node, "$what type", "a {$base}:D value may be an instance of a subclass, which can override any method "
            ~ "(accessors included), so its behaviour is unknown; state the exact class with "
            ~ "{$base}:D \$x where \{ .WHAT === $base \}, or construct the object with {$base}.new",
            :capability('open-world dispatch (subclasses)'));
    }
    @rest = @rest.grep({ !($_ === $exact) });
    %( :type(ObjT($cid)), :premises(object-premises($cid, $v).Array), :where(@rest), :exact )
}

#| Dispatch of a method call on an object whose class is known exactly.
sub object-method(Mu $n, Laws::IR::Expr $recv, Str $m, @args, Context $ctx, Bool :$private = False --> Laws::IR::Expr) {
    my $cid = object-class($recv.type);
    my $info = $ctx.class-info{$cid} // $ctx.unsupported($n, "method .$m", "class $cid has not been analysed");
    my $table = $private ?? $info<private> !! $info<methods>;
    my $what = $private ?? "private method !$m" !! "method .$m";
    my %mi = $table{$m} // $ctx.unsupported($n, $what,
        ($private || $m ∉ <WHAT HOW WHO VAR WHERE WHICH defined raku gist Str Numeric Bool so not new clone bless>)
            ?? "class $cid has no method $m (Raku would die with X::Method::NotFound)"
            !! "methods inherited from Any / Mu are not interpreted", :capability('methods of Any / Mu'));
    my $loc = $ctx.loc($n);
    if %mi<accessor> {
        $ctx.unsupported($n, $what, 'an accessor takes no arguments') if @args;
        return ir-prim("obj.get:$cid:{%mi<accessor>}", %mi<result>, $recv).clone(:$loc, :provenance($ctx.provenance));
    }
    $ctx.unsupported($n, $what, "{%mi<id>} is not in the supported subset: {%mi<problem>}", :capability('analysis of the method'))
        if %mi<problem>;
    Laws::IR::Call.new(:fn(%mi<id>), :args($recv, |@args), :type(%mi<result>), :$loc, :provenance($ctx.provenance))
}

#| C.new(:a(...), ...) with the default constructor.
sub construct(Mu $n, Str $cid, Mu $pf, Context $ctx, &rec --> Laws::IR::Expr) {
    my $info = $ctx.class-info{$cid};
    $ctx.unsupported($n, "$cid.new", "class $cid is not in the supported subset: {$info<problem>}") if $info<problem>;
    $ctx.unsupported($n, "$cid.new", "$cid is a role; punning a role into a class is not supported") if $info<kind> eq 'role';
    my %given;
    for $pf.args.args -> $a {
        my ($k, $v);
        given $a {
            when RakuAST::ColonPair::Value | RakuAST::FatArrow { $k = $a.key; $v = rec($a.value) }
            when RakuAST::ColonPair::Variable { $k = $a.key; $v = rec($a.value) }
            when RakuAST::ColonPair::True { $k = $a.key; $v = Laws::IR::Const.new(:value(True), :type(B)) }
            default {
                $ctx.unsupported($n, "$cid.new", "the default constructor takes only named arguments (a positional argument dies with X::Constructor::Positional)")
            }
        }
        $k = $k ~~ Str ?? $k !! $k.literal-value;
        $ctx.unsupported($n, "$cid.new", "named argument :$k given twice") if %given{$k}:exists;
        %given{$k} = $v;
    }
    my @args;
    for $info<attrs>.list -> $at {
        if %given{$at.name}:exists {
            $ctx.unsupported($n, "$cid.new", "\$!{$at.name} is private: the default constructor does not set it from :{$at.name}(...)")
                unless $at.public;
            my $v = %given{$at.name}:delete;
            $ctx.unsupported($n, "$cid.new", ":{$at.name} must be {$at.type} (got {$v.type})") unless $v.type.same($at.type);
            @args.push: $v;
        } elsif $at.default.defined {
            @args.push: $at.default.clone(:loc($ctx.loc($n)));
        } else {
            $ctx.unsupported($n, "$cid.new", "required attribute \$.{$at.name} is not given (dies with X::Attribute::Required)");
        }
    }
    $ctx.unsupported($n, "$cid.new", "{%given.keys.sort.map({ ":$_" }).join(', ')}: $cid has no such public attribute "
        ~ "(the default constructor silently ignores unknown named arguments; this is almost certainly a mistake)") if %given;
    ir-prim("obj.new:$cid", ObjT($cid), |@args).clone(:loc($ctx.loc($n)), :provenance($ctx.provenance))
}

# ------------------------------------------------------------ signatures ----

#| Translate a parameter list.  Returns Param objects (with premises from
#| types and where clauses).  Dependent where clauses may refer to earlier
#| parameters.
our sub extract-signature(Mu $sig, Context $ctx, Str :$what = 'parameter' --> Array) is export {
    my @params;
    for $sig.parameters -> $p {
        my $loc = $ctx.loc($p);
        $ctx.unsupported($p, 'named parameter', 'only positional parameters are supported')
            if $p.^can('named') && $p.named;
        $ctx.unsupported($p, 'optional parameter', 'optional parameters and defaults are not supported')
            if ($p.^can('optional') && $p.optional) || ($p.^can('default') && $p.default.defined);
        $ctx.unsupported($p, 'slurpy parameter', 'slurpy parameters are not supported')
            if $p.^can('slurpy') && $p.slurpy.^name ne 'RakuAST::Parameter::Slurpy';
        my $target = $p.target;
        $ctx.unsupported($p, 'parameter target', "unsupported parameter form {$target.^name}")
            unless $target ~~ RakuAST::ParameterTarget::Var;
        my $name = $target.name;
        $ctx.unsupported($p, 'parameter sigil', "parameter $name: only scalar (\$) parameters are supported; for a hash use "
            ~ "IntHash \$h, StrHash \$h or BoolHash \$h from Laws::Types (a %h parameter admits any Associative: Map, Bag, "
            ~ "object hashes, typed hashes; and it aliases the caller's hash)", :capability('associative (%) parameters'))
            if $name.starts-with('%');
        $ctx.unsupported($p, 'parameter sigil', "parameter $name: only scalar (\$) parameters are supported; for a finite list "
            ~ "use IntList \$xs or BoolList \$xs from Laws::Types (Int:D @xs also admits lazy arrays and arrays with holes)",
            :capability('positional (@) parameters')) unless $name.starts-with('$');
        my $bare = $name.substr(1);
        my ($base, $smiley, $resolved) = parameter-type($p, $ctx);
        my $probe = Laws::IR::Var.new(:name($bare), :type(I));
        with object-domain($p, $base, $smiley, $resolved, where-clauses($p.where), $probe, $ctx, $what) -> %od {
            my $var = $ctx.fresh-var($bare, %od<type>, $target, $loc);
            my @premises = %od<premises>.map({ substitute($_, %($bare => $var)) });
            @premises.push: where-premise($_, $var, $ctx) for %od<where>.list;
            @params.push: Laws::IR::Param.new(:$var, :raku-type($base ~ ":$smiley"), :@premises, :$loc);
            next;
        }
        my %dom = parameter-domain($base, $resolved, $smiley, $probe);
        $ctx.unsupported($p, "parameter type", "\$$bare: {%dom<reason>}",
            :capability('additional types in the semantic foundation')) if %dom<reason>;
        my $var = $ctx.fresh-var($bare, %dom<type>, $target, $loc);
        my @premises = %dom<premises>.map({ substitute($_, %($bare => $var)) });
        # where constraints
        my $w = $p.where;
        if $w.defined {
            for ($w ~~ Positional ?? $w.list !! ($w,)) -> $wc {
                @premises.push: where-premise($wc, $var, $ctx);
            }
        }
        @params.push: Laws::IR::Param.new(:$var, :raku-type($base ~ ($smiley ?? ":$smiley" !! '')), :@premises, :$loc);
    }
    @params
}

#| The individual where clauses of a parameter (several compile to all(...)).
sub where-clauses(Mu $w --> List) {
    return () unless $w.defined;
    my @out;
    for ($w ~~ Positional ?? $w.list !! ($w,)) -> $c {
        if $c ~~ RakuAST::Call::Name && $c.name.canonicalize eq 'all' && (my $r = resolved($c)).defined && is-setting($r) && ctv($r) === &CORE::all {
            @out.append: $c.args.args.map({ |where-clauses($_) });
        } else { @out.push: $c }
    }
    @out.List
}

sub parameter-type(Mu $p, Context $ctx) {
    my $t = $p.type;
    return ('Any', '', Any) unless $t.defined;
    given $t {
        when RakuAST::Type::Definedness {
            my $base = $t.base-type;
            my $res = ctv(resolved($base));
            return ($base.name.canonicalize, $t.definite ?? 'D' !! 'U', $res);
        }
        when RakuAST::Type::Simple {
            return ($t.name.canonicalize, '', ctv(resolved($t)));
        }
        when RakuAST::Type::AnyDefinedness {   # Int:_ (the same as Int)
            my $base = $t.base-type;
            return ($base.name.canonicalize, '_', ctv(resolved($base)));
        }
        when RakuAST::Type::Setting {
            return ($t.name.canonicalize, '', ctv(resolved($t)));
        }
        default { $ctx.unsupported($p, 'parameter type', "type form {$t.^name} is not supported") }
    }
}

#| A where clause, translated as a premise on $var.  Only WhateverCode with
#| exactly one * and blocks whose topic is the parameter are supported.  The
#| predicate is translated, never executed.
sub where-premise(Mu $w, Laws::IR::Var $var, Context $ctx --> Laws::IR::Prop) {
    # several where clauses on one parameter compile to all(C1, C2, ...):
    # the value must smartmatch every clause
    if $w ~~ RakuAST::Call::Name && $w.name.canonicalize eq 'all' {
        my $r = resolved($w);
        if $r.defined && is-setting($r) && ctv($r) === &CORE::all {
            return p-and(|$w.args.args.map({ where-premise($_, $var, $ctx) }));
        }
    }
    if $w ~~ RakuAST::Block {
        my $body = $w.body.statement-list.statements;
        $ctx.unsupported($w, 'where block', 'a where block must be a single expression') unless $body.elems == 1 && plain-stmt($body[0]);
        my $e = extract-expr($body[0].expression, $ctx, :topic($var));
        $ctx.unsupported($w, 'where clause', 'a where clause must be a Bool expression') unless $e.type.same(B);
        return p-holds($e);
    }
    my $stars = count-whatever($w);
    $ctx.unsupported($w, 'where clause', "a where clause must use exactly one * (found $stars)",
        :capability('where predicates other than single-* WhateverCode and topic blocks')) unless $stars == 1;
    my $e = extract-expr($w, $ctx, :whatever($var));
    $ctx.unsupported($w, 'where clause', 'a where clause must be a Bool expression (smartmatching against values is not supported)')
        unless $e.type.same(B);
    p-holds($e)
}

sub count-whatever(Mu $n --> Int) {
    return 1 if $n ~~ RakuAST::WhateverCode::Argument || $n ~~ RakuAST::Term::Whatever;
    given $n {
        when RakuAST::ApplyInfix   { count-whatever($n.left) + count-whatever($n.right) }
        when RakuAST::ApplyListInfix { [+] $n.operands.map(&count-whatever) }
        when RakuAST::ApplyPrefix  { count-whatever($n.operand) }
        when RakuAST::ApplyPostfix { count-whatever($n.operand) }
        when RakuAST::Ternary      { count-whatever($n.condition) + count-whatever($n.then) + count-whatever($n.else) }
        when RakuAST::Circumfix::Parentheses { [+] $n.semilist.statements.map({ count-whatever(.expression) }) }
        when RakuAST::Call::Name   { [+] $n.args.args.map(&count-whatever) }
        default { 0 }
    }
}

# ----------------------------------------------------------- expressions ----

#| Translate an expression.  :$whatever / :$topic bind * / $_ in where clauses.
our sub extract-expr(Mu $n, Context $ctx, :$whatever, Laws::IR::Var :$topic --> Laws::IR::Expr) is export {
    my &rec = -> Mu $x { extract-expr($x, $ctx, :$whatever, :$topic) };
    my $loc = $ctx.loc($n);
    my $prov = $ctx.provenance;
    given $n {
        when RakuAST::IntLiteral { return Laws::IR::Const.new(:value($n.value.Int), :type(I), :$loc, :provenance($prov)) }
        when RakuAST::Term::Enum {
            my $c = bool-literal(ctv(resolved($n)));
            return $c.clone(:$loc, :provenance($prov)) if $c.defined;
            $ctx.unsupported($n, 'enum value', "only CORE True and False are supported");
        }
        when RakuAST::WhateverCode::Argument | RakuAST::Term::Whatever {
            if $whatever ~~ Positional {
                $ctx.unsupported($n, 'Whatever *', 'more * than lambda parameters') unless $whatever.elems;
                return $whatever.shift.clone(:$loc);
            }
            return $whatever.clone(:$loc) if $whatever;
            $ctx.unsupported($n, 'Whatever *', 'a * outside a where clause is not supported', :capability('WhateverCode semantics'));
        }
        when RakuAST::Term::Self {
            return $ctx.self-var.clone(:$loc) if $ctx.self-var;
            $ctx.unsupported($n, 'self', 'self outside a method');
        }
        when RakuAST::Var::Attribute::Public {
            # $.x is a method call on self
            $ctx.unsupported($n, $n.name, 'an attribute outside a method') unless $ctx.self-var;
            return object-method($n, $ctx.self-var.clone(:$loc), $n.name.substr(2), (), $ctx);
        }
        when RakuAST::Var::Attribute {
            $ctx.unsupported($n, $n.name, 'an attribute outside a method') unless $ctx.self-var;
            my $an = $n.name.substr(2);
            my $at = $ctx.class-info{$ctx.self-class}<attrs>.first(*.name eq $an)
                // $ctx.unsupported($n, $n.name, "class {$ctx.self-class} has no attribute \$!$an");
            return ir-prim("obj.get:{$ctx.self-class}:$an", $at.type, $ctx.self-var.clone(:$loc)).clone(:$loc, :provenance($prov));
        }
        when RakuAST::Term::TopicCall {
            $ctx.unsupported($n, 'method call on $_', 'a method call on the topic outside a where block') unless $topic;
            my $c = $n.call;
            $ctx.unsupported($n, 'method call on $_', 'only method calls are supported on the topic') unless $c ~~ RakuAST::Call::Method;
            my $mname = $c.name ~~ Str ?? $c.name !! $c.name.canonicalize;
            return object-method($n, $topic.clone(:$loc), $mname, method-args($n, $c, $ctx).map(&rec).List, $ctx) if is-object($topic.type);
            return collection-method($n, $c, $mname, $topic.clone(:$loc), $ctx, &rec) if is-collection($topic.type);
            $ctx.unsupported($n, "method .$mname", "method calls on {$topic.type} are not supported");
        }
        when RakuAST::Var::Lexical {
            my $d = resolved($n);
            if $topic && $n.name eq '$_' { return $topic.clone(:$loc) }
            with $d { with $ctx.vars{$d.WHICH} {
                # a parameter that may hold a type object (Int $x, Int:U $x):
                # its value, which requires it to be defined; .defined, //
                # and calls with such parameters take the variable itself
                return maybe-read($_.clone(:$loc), $ctx) if is-maybe(.type);
                return $_.clone(:$loc)
            } }
            $ctx.unsupported($n, 'variable ' ~ $n.name,
                'not a parameter or supported local binding (outer lexicals, closures, dynamic and mutable variables have no established value)',
                :capability('captured-variable semantics'));
        }
        when RakuAST::Circumfix::Parentheses {
            my @st = $n.semilist.statements;
            return list-literal($n, Nil, (), $ctx, &rec) unless @st;
            $ctx.unsupported($n, 'parenthesized list', 'only a single parenthesized expression is supported') unless @st == 1 && plain-stmt(@st[0]);
            my $x = @st[0].expression;
            return list-literal($x, $x.infix, $x.operands, $ctx, &rec)
                if $x ~~ RakuAST::ApplyListInfix && $x.infix ~~ RakuAST::Infix && $x.infix.operator eq ',';
            return rec($x);
        }
        when RakuAST::Term::Reduce {
            my $infix = $n.infix;
            $ctx.unsupported($n, 'reduction', 'only [+] and [*] are supported', :capability('reduction meta-operator semantics'))
                unless $infix ~~ RakuAST::Infix && $infix.operator eq '+' | '*';
            my $decl = resolved($infix);
            $ctx.unsupported($n, "reduction [{$infix.operator}]", 'the operator does not resolve to CORE')
                unless $decl.defined && is-setting($decl) && ctv($decl) === CORE::{'&' ~ infix-name($infix.operator)};
            my @a = $n.args.args;
            $ctx.unsupported($n, "reduction [{$infix.operator}]", 'needs exactly one list operand') unless @a == 1;
            # A reduction iterates its operand unless the operand is an item:
            # [+] $xs where $xs holds a List in a scalar container reduces a
            # single item (the result is $xs.elems, not the sum), and whether
            # a routine's result is itemized depends on its callers.  Only
            # operands that are certainly not itemized are accepted.
            my $op0 = @a[0];
            my $plain = ($op0 ~~ RakuAST::Circumfix::Parentheses
                            && ($op0.semilist.statements.elems == 0
                                || ($op0.semilist.statements.elems == 1 && $op0.semilist.statements[0].expression ~~ RakuAST::ApplyListInfix)))
                     || ($op0 ~~ RakuAST::ApplyPostfix && $op0.postfix ~~ RakuAST::Call::Method | RakuAST::Postcircumfix::ArrayIndex)
                     || ($op0 ~~ RakuAST::ApplyPrefix && $op0.prefix ~~ RakuAST::Prefix && $op0.prefix.operator eq '|');
            $ctx.unsupported($n, "reduction [{$infix.operator}]", "the operand may be an itemized list: [{$infix.operator}] \$xs reduces "
                ~ "the single item \$xs (its result is \$xs.elems), not its elements; write \$xs.sum, [{$infix.operator}] |\$xs "
                ~ "or [{$infix.operator}] \$xs.List", :capability('itemization semantics')) unless $plain;
            if $op0 ~~ RakuAST::ApplyPrefix {
                my $d = resolved($op0.prefix);
                $ctx.unsupported($n, 'slip |', 'the slip operator does not resolve to CORE')
                    unless $d.defined && is-setting($d) && ctv($d) === &CORE::prefix:<|>;
                my $xs0 = as-list(rec($op0.operand), $n, $ctx);
                $ctx.unsupported($n, "reduction [{$infix.operator}]", "only Int lists are supported (got {$xs0.type})") unless $xs0.type.params[0].same(I);
                return Laws::IR::Prim.new(:op($infix.operator eq '+' ?? 'list.sum:Int' !! 'list.product:Int'), :type(I), :args($xs0), :$loc, :provenance($prov));
            }
            my $xs = as-list(rec(@a[0]), $n, $ctx);
            $ctx.unsupported($n, "reduction [{$infix.operator}]", "only Int lists are supported (got {$xs.type})")
                unless $xs.type.params[0].same(I);
            return Laws::IR::Prim.new(:op($infix.operator eq '+' ?? 'list.sum:Int' !! 'list.product:Int'), :type(I), :args($xs), :$loc, :provenance($prov));
        }
        when RakuAST::ApplyInfix {
            my $infix = $n.infix;
            $ctx.unsupported($n, "meta-operator {$infix.DEPARSE}", 'meta-operators are not supported', :capability('meta-operator semantics'))
                unless $infix ~~ RakuAST::Infix;
            my $op = $infix.operator;
            $ctx.unsupported($n, "operator $op", 'ranges and sequence operators are not supported: they can be lazy or infinite, '
                ~ 'and Range semantics are not modelled (collections are finite IntList / BoolList values)',
                :capability('Range semantics')) if $op eq any('..', '..^', '^..', '^..^', '...', '...^', 'xx', 'X', 'Z');
            # chained comparison: a < b <= c  ==>  a < b && b <= c
            if $op ∈ CHAINING && $n.left ~~ RakuAST::ApplyInfix && $n.left.infix ~~ RakuAST::Infix && $n.left.infix.operator ∈ CHAINING {
                my $left = rec($n.left);
                my $mid = rec($n.left.right);
                my $right = rec($n.right);
                my $cmp = binary($n, $infix, $op, $mid, $right, $ctx);
                return Laws::IR::Prim.new(:op<bool.and>, :type(B), :args($left, $cmp), :$loc, :provenance($prov));
            }
            # $x ~~ Int:D / Int:U on a parameter that admits a type object
            # (Int $x): its definedness.  Only the parameter's own type: a
            # match against another type (Bool:U, a subclass) could tell
            # type objects apart, which the model does not.
            if $op eq '~~' && $n.right ~~ RakuAST::Type::Definedness {
                my $decl = resolved($infix);
                $ctx.unsupported($n, 'smartmatch', 'the ~~ operator does not resolve to CORE')
                    unless $decl.defined && is-setting($decl) && ctv($decl) === &CORE::infix:<~~>;
                my $raw = maybe-raw(rec($n.left));
                $ctx.unsupported($n, 'smartmatch', 'only $x ~~ T:D / T:U on a parameter declared T $x, T:_ $x or T:U $x is supported')
                    unless $raw;
                my $base = $raw.type.params[0].name;
                my $t = try ctv(resolved($n.right.base-type));
                $ctx.unsupported($n, 'smartmatch', "~~ against a type other than the parameter's own ($base) is not modelled")
                    unless $t.defined.not && $t.^name eq $base && $t === ::($base);
                my $d = Laws::IR::Prim.new(:op("maybe.defined:$base"), :type(B), :args($raw), :$loc, :provenance($prov));
                return $n.right.definite ?? $d !! Laws::IR::Prim.new(:op<bool.not>, :type(B), :args($d), :$loc, :provenance($prov));
            }
            my $l = rec($n.left);
            my $r = rec($n.right);
            if $op eq '//' {
                my $decl = resolved($infix);
                $ctx.unsupported($n, 'operator //', 'resolves to a non-CORE routine')
                    unless $decl.defined && is-setting($decl) && ctv($decl) === &CORE::infix:<//>;
                my $raw = maybe-raw($l);
                my $t = $raw ?? $raw.type.params[0] !! $l.type;
                $ctx.unsupported($n, 'operator //', "the alternative is {$r.type} where {$t} is expected") unless $r.type.same($t);
                # a defined left side is the result; a type object yields the right side
                return $l unless $raw;
                return Laws::IR::If.new(:cond(Laws::IR::Prim.new(:op("maybe.defined:{$t.name}"), :type(B), :args($raw), :$loc, :provenance($prov))),
                    :then($l), :else($r), :type($t), :$loc, :provenance($prov));
            }
            return binary($n, $infix, $op, $l, $r, $ctx);
        }
        when RakuAST::ApplyListInfix {
            my $infix = $n.infix;
            $ctx.unsupported($n, "list operator {$infix.DEPARSE}", 'meta-operators are not supported') unless $infix ~~ RakuAST::Infix;
            my $op = $infix.operator;
            return list-literal($n, $infix, $n.operands, $ctx, &rec) if $op eq ',';
            $ctx.unsupported($n, "list operator $op", "list infix '$op' is not supported", :capability('list semantics'))
                unless $op eq any(<max min>);
            my @ops = $n.operands.map(&rec);
            $ctx.unsupported($n, "operator $op", 'needs at least two operands') unless @ops >= 2;
            my $acc = @ops.shift;
            $acc = binary($n, $infix, $op, $acc, $_, $ctx) for @ops;
            return $acc;
        }
        when RakuAST::ApplyPrefix {
            my $prefix = $n.prefix;
            $ctx.unsupported($n, 'prefix meta-operator', 'not supported') unless $prefix ~~ RakuAST::Prefix;
            my $op = $prefix.operator;
            $ctx.unsupported($n, 'slip |', 'a slip is only supported as an element of a list literal, e.g. (|$xs, |$ys)') if $op eq '|';
            my $a = rec($n.operand);
            my $name = prefix-name($op);
            if is-collection($a.type) {
                my $decl = resolved($prefix);
                $ctx.unsupported($n, "operator $name on a list", 'only prefix + (the number of elements) is supported on lists')
                    unless $op eq '+' && $decl.defined && is-setting($decl) && ctv($decl) === &CORE::prefix:<+>;
                my $xs = as-list($a, $n, $ctx);
                return Laws::IR::Prim.new(:op(list-op('elems', $xs.type.params[0])), :type(I), :args($xs), :$loc, :provenance($prov));
            }
            my $decl = resolved($prefix);
            $ctx.unsupported($n, "operator $name", "resolves to a non-CORE routine (user-defined or lexically overridden operators are not interpreted)")
                unless $decl.defined && is-setting($decl);
            my $prim = core-interpretation($name, ctv($decl), [$a.type]);
            $ctx.unsupported($n, "operator $name", "no semantics for $name on ({$a.type})",
                :capability("semantic foundation entry for $name")) unless $prim;
            return $a if $prim eq 'id';
            return Laws::IR::Prim.new(:op($prim), :type(prim-result($prim)), :args($a), :$loc, :provenance($prov));
        }
        when RakuAST::Ternary {
            my $c = rec($n.condition);
            $ctx.unsupported($n.condition, 'condition', "a ?? !! condition must be Bool (truthiness of {$c.type} is not modelled)")
                unless $c.type.same(B);
            my $t = rec($n.then);
            my $e = rec($n.else);
            $ctx.unsupported($n, 'conditional', "branches have different types ({$t.type} / {$e.type})") unless $t.type.same($e.type);
            return Laws::IR::If.new(:cond($c), :then($t), :else($e), :type($t.type), :$loc, :provenance($prov));
        }
        when RakuAST::Call::Name {
            my $name = $n.name.canonicalize;
            my $decl = resolved($n);
            my @args = call-args($n, $ctx).map(&rec);
            if $decl ~~ RakuAST::Sub {
                my $id = $ctx.subs{$decl.WHICH};
                $ctx.unsupported($n, "call to $name", 'quantifiers (exists/forall) are only allowed where a proposition is expected')
                    if $id && $id.starts-with('LAWS-');
                $ctx.unsupported($n, "call to $name", 'the routine is not a supported top-level definition (nested or unanalysable)',
                    :capability('nested routine analysis')) unless $id;
                my $rt = $ctx.sub-results{$id} // $ctx.unsupported($n, "call to $name", 'return type unknown');
                $ctx.unsupported($n, "call to $name", "$id is not in the supported subset: {$ctx.sub-problems{$id} // 'see its diagnostics'}",
                    :capability('analysis of the called routine')) if $rt.name eq 'Unsupported';
                @args = coerce-maybe-args($decl, @args, $ctx);
                return Laws::IR::Call.new(:fn($id), :args(@args), :type($rt), :$loc, :provenance($prov));
            }
            if $decl.defined && is-setting($decl) {
                my $prim = core-interpretation($name, ctv($decl), @args.map(*.type).list);
                return Laws::IR::Prim.new(:op($prim), :type(prim-result($prim)), :args(@args), :$loc, :provenance($prov)) if $prim;
                $ctx.unsupported($n, "call to $name", "CORE routine '$name' has no semantics in foundation {Laws::Semantics::VERSION}"
                    ~ " for ({@args.map(*.type.Str).join(', ')})", :capability("semantic foundation entry for $name"));
            }
            $ctx.unsupported($n, "call to $name", "the call resolves to {$decl.^name}; only analysed routines and CORE operations with established semantics can be used",
                :capability('dynamic dispatch / imported non-subroutine symbols'));
        }
        when RakuAST::ApplyPostfix {
            my $pf = $n.postfix;
            if $pf ~~ RakuAST::Call::Method {
                my $mname = $pf.name ~~ Str ?? $pf.name !! $pf.name.canonicalize;
                $ctx.unsupported($n, "method .$mname", "method .$mname mutates its invocant; only pure operations are supported",
                    :capability('controlled mutable state')) if $mname ∈ Laws::Semantics::MUTATING-METHODS;
                $ctx.unsupported($n, "method .$mname", "method .$mname produces or depends on lazy evaluation; collections must be finite and eager",
                    :capability('lazy collection semantics')) if $mname ∈ Laws::Semantics::LAZY-METHODS;
                if $n.operand ~~ RakuAST::Type::Simple && $mname eq 'new' && (try ctv(resolved($n.operand))) === FatRat {
                    $ctx.unsupported($n, 'FatRat.new', 'FatRat.new is not the CORE method') unless core-method-intact('FatRat', 'new');
                    my @a = method-args($n, $pf, $ctx).map(&rec);
                    $ctx.unsupported($n, 'FatRat.new', 'FatRat.new needs two Int arguments (numerator, denominator)')
                        unless @a == 2 && @a.all.type.same(I);
                    return Laws::IR::Prim.new(:op<rat.new>, :type(F), :args(@a), :$loc, :provenance($prov));
                }
                if $n.operand ~~ RakuAST::Type::Simple && (my $cid = class-of(ctv(resolved($n.operand)), $ctx)) {
                    return construct($n, $cid, $pf, $ctx, &rec) if $mname eq 'new';
                    $ctx.unsupported($n, "method call .$mname", "calling .$mname on the type object $cid is not supported");
                }
                # $h.keys.sort: the keys in codepoint order (.keys alone has an unspecified order)
                if $mname eq 'sort' && $n.operand ~~ RakuAST::ApplyPostfix && $n.operand.postfix ~~ RakuAST::Call::Method
                        && ($n.operand.postfix.name ~~ Str ?? $n.operand.postfix.name !! $n.operand.postfix.name.canonicalize) eq 'keys' {
                    my $h = rec($n.operand.operand);
                    if is-hash($h.type) {
                        $ctx.unsupported($n, 'method .keys.sort', '.keys and .sort take no arguments here')
                            if method-args($n, $pf, $ctx) || method-args($n.operand, $n.operand.postfix, $ctx);
                        $ctx.unsupported($n, 'method .keys.sort', 'Hash.keys or Seq.sort is not the CORE method')
                            unless core-method-intact('Hash', 'keys') && core-method-intact('Seq', 'sort');
                        return Laws::IR::Prim.new(:op(hash-op('keys', $h.type.params[0])), :type(SeqT(S)), :args($h), :$loc, :provenance($prov));
                    }
                }
                my $recv = rec($n.operand);
                if $mname eq 'defined' {
                    $ctx.unsupported($n, 'method .defined', '.defined takes no arguments') if method-args($n, $pf, $ctx);
                    my $raw = maybe-raw($recv);
                    my $cls = $raw ?? $raw.type.params[0].name !! $recv.type.name;
                    if $cls eq any(<Int Bool FatRat Num Str List Seq Array Hash>) {
                        # the receiver's class must not override Mu.defined
                        $ctx.unsupported($n, 'method .defined', "$cls.defined is not the CORE method (Mu.defined)")
                            unless core-method-intact($cls, 'defined') && $cls.&{ ::($_).^find_method('defined') } === Mu.^find_method('defined');
                        return Laws::IR::Prim.new(:op("maybe.defined:$cls"), :type(B), :args($raw), :$loc, :provenance($prov)) if $raw;
                        # every other value of the IR is a defined object
                        return Laws::IR::Const.new(:value(True), :type(B), :$loc, :provenance($prov));
                    }
                }
                return collection-method($n, $pf, $mname, $recv, $ctx, &rec) if is-collection($recv.type);
                if is-hash($recv.type) {
                    $ctx.unsupported($n, "method .$mname", "Hash.$mname is in an unspecified order (it differs between runs); "
                        ~ 'only order-independent operations are modelled: .elems, \{$k\}, \{$k\}:exists, .keys.sort, eqv',
                        :capability('hash iteration order')) if $mname eq any(<keys values pairs kv list antipairs invert iterator map grep head tail first>);
                    $ctx.unsupported($n, "method .$mname", "Hash.$mname is not supported on hashes (only .elems and .keys.sort)",
                        :capability('hash methods')) unless $mname eq 'elems';
                    $ctx.unsupported($n, "method .$mname", "Hash.elems is not the CORE method") unless core-method-intact('Hash', 'elems');
                    $ctx.unsupported($n, "method .$mname", '.elems takes no arguments') if method-args($n, $pf, $ctx);
                    return Laws::IR::Prim.new(:op(hash-op('elems', $recv.type.params[0])), :type(I), :args($recv), :$loc, :provenance($prov));
                }
                return object-method($n, $recv, $mname, method-args($n, $pf, $ctx).map(&rec).List, $ctx) if is-object($recv.type);
                if $recv.type.same(I) && (Laws::Semantics::INT-METHODS{$mname}:exists) {
                    $ctx.unsupported($n, "method .$mname", "Int.$mname is not the CORE method (the class was modified at run time)")
                        unless core-method-intact('Int', $mname);
                    $ctx.unsupported($n, "method .$mname", "Int.$mname takes no arguments here") if method-args($n, $pf, $ctx);
                    my $op = Laws::Semantics::INT-METHODS{$mname};
                    return Laws::IR::Prim.new(:$op, :type(prim-result($op)), :args($recv), :$loc, :provenance($prov));
                }
                if $recv.type.same(N) && (Laws::Semantics::NUM-METHODS{$mname}:exists) {
                    $ctx.unsupported($n, "method .$mname", "Num.$mname is not the CORE method (the class was modified at run time)")
                        unless core-method-intact('Num', $mname);
                    $ctx.unsupported($n, "method .$mname", "Num.$mname takes no arguments here") if method-args($n, $pf, $ctx);
                    my $op = Laws::Semantics::NUM-METHODS{$mname};
                    return $recv if $op eq 'id';
                    return Laws::IR::Prim.new(:$op, :type(prim-result($op)), :args($recv), :$loc, :provenance($prov));
                }
                if $recv.type.same(S) && (Laws::Semantics::STR-METHODS{$mname}:exists) {
                    $ctx.unsupported($n, "method .$mname", "Str.$mname is not the CORE method (the class was modified at run time)")
                        unless core-method-intact('Str', $mname);
                    my @a = method-args($n, $pf, $ctx).map(&rec);
                    my $op = Laws::Semantics::STR-METHODS{$mname}{@a.elems}
                        // $ctx.unsupported($n, "method .$mname", "Str.$mname with {@a.elems} argument(s) is not supported");
                    return $recv if $op eq 'id';
                    my @want = %Laws::Semantics::PRIMITIVES{$op}.sig.head(*-1).skip;
                    $ctx.unsupported($n, "method .$mname", "Str.$mname expects ({@want.join(', ')}), got ({@a.map(*.type).join(', ')})")
                        unless (@want Z @a).map(-> ($w, $x) { $w.same($x.type) }).all;
                    return Laws::IR::Prim.new(:$op, :type(prim-result($op)), :args($recv, |@a), :$loc, :provenance($prov));
                }
                if $recv.type.same(F) && (Laws::Semantics::FATRAT-METHODS{$mname}:exists) {
                    $ctx.unsupported($n, "method .$mname", "FatRat.$mname is not the CORE method (the class was modified at run time)")
                        unless core-method-intact('FatRat', $mname);
                    $ctx.unsupported($n, "method .$mname", "FatRat.$mname takes no arguments here") if method-args($n, $pf, $ctx);
                    my $op = Laws::Semantics::FATRAT-METHODS{$mname};
                    return $recv if $op eq 'id';
                    return Laws::IR::Prim.new(:$op, :type(prim-result($op)), :args($recv), :$loc, :provenance($prov));
                }
                $ctx.unsupported($n, "method call .$mname", "method dispatch on {$recv.type} is not supported in this milestone",
                    :capability('method dispatch analysis (Milestone 7)'));
            }
            if $pf ~~ RakuAST::Call::PrivateMethod {
                my $mname = $pf.name ~~ Str ?? $pf.name !! $pf.name.canonicalize;
                my $recv = rec($n.operand);
                $ctx.unsupported($n, "private method !$mname", 'private methods can only be called on objects of the class being analysed')
                    unless $ctx.self-class && is-object($recv.type) && object-class($recv.type) eq $ctx.self-class;
                return object-method($n, $recv, $mname, method-args($n, $pf, $ctx).map(&rec).List, $ctx, :private);
            }
            # `x[i] = v` / `h{k} = v` parse as a subscript with an assignee: an
            # assignment, never a read
            $ctx.unsupported($n, 'assignment', 'an element assignment inside an expression is not modelled; '
                ~ 'only statement-level assignments to elements of local `my @a` / `my %h` containers are',
                :capability('mutable state'))
                if $pf ~~ RakuAST::Postcircumfix && $pf.^can('assignee') && $pf.assignee.defined;
            if $pf ~~ RakuAST::Postcircumfix::HashIndex | RakuAST::Postcircumfix::LiteralHashIndex {
                my $decl = resolved($pf);
                $ctx.unsupported($n, 'hash subscript', 'postcircumfix { } does not resolve to CORE')
                    unless $decl.defined && is-setting($decl) && ctv($decl) === &CORE::postcircumfix:<{ }>;
                my $h = rec($n.operand);
                $ctx.unsupported($n, 'hash subscript', "subscripting {$h.type} with \{ \} is not supported (only IntHash, StrHash and BoolHash)")
                    unless is-hash($h.type);
                my $key;
                if $pf ~~ RakuAST::Postcircumfix::LiteralHashIndex {
                    my $k = try $pf.index.literal-value;
                    $ctx.unsupported($n, 'hash subscript', 'only a single key is supported (slices are not)') unless $k ~~ Str;
                    $ctx.unsupported($n, 'hash subscript', 'keys must be AsciiStr') unless Laws::Types::is-ascii-str($k);
                    $key = Laws::IR::Const.new(:value($k), :type(S), :$loc, :provenance($prov));
                } else {
                    my @ix = $pf.index.statements;
                    $ctx.unsupported($n, 'hash subscript', 'only a single key is supported (slices are not)') unless @ix == 1 && plain-stmt(@ix[0]);
                    $key = rec(@ix[0].expression);
                    $ctx.unsupported($n, 'hash subscript', "the key must be an AsciiStr (got {$key.type}; other keys are coerced to Str, which is not modelled)")
                        unless $key.type.same(S);
                }
                my $e = $h.type.params[0];
                my @cp = $pf.colonpairs.list;
                return Laws::IR::Prim.new(:op(hash-op('get', $e)), :type($e), :args($h, $key), :$loc, :provenance($prov)) unless @cp;
                $ctx.unsupported($n, 'hash subscript adverb', 'only one adverb is supported') unless @cp == 1;
                my $cp = @cp[0];
                $ctx.unsupported($n, "hash subscript :{$cp.key}", ":{$cp.key} " ~ ($cp.key eq 'delete'
                        ?? 'mutates the hash (a hash parameter is the caller\'s hash); only :exists is supported'
                        !! 'is not supported; only :exists is'), :capability('hash subscript adverbs'))
                    unless $cp.key eq 'exists' && $cp ~~ RakuAST::ColonPair::True | RakuAST::ColonPair::False;
                my $ex = Laws::IR::Prim.new(:op(hash-op('exists', $e)), :type(B), :args($h, $key), :$loc, :provenance($prov));
                return $cp ~~ RakuAST::ColonPair::False ?? Laws::IR::Prim.new(:op<bool.not>, :type(B), :args($ex), :$loc, :provenance($prov)) !! $ex;
            }
            if $pf ~~ RakuAST::Postcircumfix::ArrayIndex {
                my $decl = resolved($pf);
                $ctx.unsupported($n, 'indexing', 'postcircumfix [ ] does not resolve to CORE')
                    unless $decl.defined && is-setting($decl) && ctv($decl) === &CORE::postcircumfix:<[ ]>;
                my $xs = as-list(rec($n.operand), $n, $ctx);
                my @ix = $pf.index.statements;
                $ctx.unsupported($n, 'indexing', 'only a single index or a k..* slice is supported') unless @ix == 1 && plain-stmt(@ix[0]);
                my $ix = @ix[0].expression;
                my $e = $xs.type.params[0];
                if $ix ~~ RakuAST::ApplyInfix && $ix.infix ~~ RakuAST::Infix && $ix.infix.operator eq '..' && $ix.right ~~ RakuAST::Term::Whatever {
                    my $rd = resolved($ix.infix);
                    $ctx.unsupported($n, 'slice', 'the range operator does not resolve to CORE')
                        unless $rd.defined && is-setting($rd) && ctv($rd) === &CORE::infix:<..>;
                    my $k = rec($ix.left);
                    $ctx.unsupported($n, 'slice', 'the slice start must be an Int') unless $k.type.same(I);
                    return Laws::IR::Prim.new(:op(list-op('drop', $e)), :type(ListT($e)), :args($xs, $k), :$loc, :provenance($prov));
                }
                my $i = rec($ix);
                $ctx.unsupported($n, 'indexing', "the index must be an Int (got {$i.type}); slices other than k..* are not supported") unless $i.type.same(I);
                return Laws::IR::Prim.new(:op(list-op('at', $e)), :type($e), :args($xs, $i), :$loc, :provenance($prov));
            }
            $ctx.unsupported($n, "postfix {$pf.^name.subst('RakuAST::', '')}", 'not supported');
        }
        when RakuAST::Contextualizer::Hash { return hash-composer($n, $ctx, &rec) }
        when RakuAST::Circumfix::HashComposer {
            $ctx.unsupported($n, 'hash composer { }', 'a { ... } hash composer can also be parsed as a block; write %( ... )',
                :capability('hash composer'));
        }
        when RakuAST::StrLiteral | RakuAST::QuotedString {
            my $v = $n ~~ RakuAST::StrLiteral ?? $n.value !! (try $n.literal-value);
            $ctx.unsupported($n, 'string', 'interpolating strings are not supported (write the parts with ~)', :capability('Str interpolation'))
                unless $v ~~ Str;
            $ctx.unsupported($n, 'string', 'string literals must be ASCII without "\\r" (Laws::Types::AsciiStr): other characters can '
                ~ 'combine with their neighbours into one grapheme, which SMT strings do not model (experiments/m9/10)', :capability('Unicode Str semantics'))
                unless Laws::Types::is-ascii-str($v);
            return Laws::IR::Const.new(:value($v), :type(S), :$loc, :provenance($prov));
        }
        when RakuAST::NumLiteral {
            # Num literals (1.5e0, Inf, NaN): IEEE binary64, foundation 0.5.0
            return Laws::IR::Const.new(:value($n.value.Num), :type(N), :$loc, :provenance($prov));
        }
        when RakuAST::RatLiteral {
            $ctx.unsupported($n, 'numeric literal', 'a decimal literal like 0.5 is a Rat, which is not modelled (it degrades to Num); '
                ~ 'write 0.5e0 for a Num or FatRat.new(1, 2) for an exact rational', :capability('Rat semantics'));
        }
        when RakuAST::StatementPrefix {
            $ctx.unsupported($n, $n.^name.subst('RakuAST::', ''), 'statement prefixes (lazy, gather, eager, do, try, …) are not supported; '
                ~ 'lazy constructs are outside the finite collection subset', :capability('lazy collection semantics'));
        }
        default {
            $ctx.unsupported($n, $n.^name.subst('RakuAST::', ''), "this construct has no established semantics in the verifier",
                :capability('extended Raku subset'));
        }
    }
}

#| The value of a Maybe variable: maybe.val (pre: defined).
sub maybe-read(Laws::IR::Var $v, Context $ctx --> Laws::IR::Expr) {
    my $e = $v.type.params[0];
    Laws::IR::Prim.new(:op("maybe.val:{$e.name}"), :type($e), :args($v), :loc($v.loc), :provenance($ctx.provenance))
}
#| The Maybe variable behind a maybe-read, if the expression is one.
sub maybe-raw(Laws::IR::Expr $x) {
    $x ~~ Laws::IR::Prim && $x.op.starts-with('maybe.val:') && $x.args[0] ~~ Laws::IR::Var ?? $x.args[0] !! Nil
}
#| The base type names of a routine's positional parameters that admit a
#| type object (Int $x, Int:U $x), by position (Nil for the others).
sub maybe-params(Mu $decl, Context $ctx) {
    $decl.signature.parameters.map(-> $p {
        my ($base, $smiley) = parameter-type($p, $ctx);
        $smiley ne 'D' && $base eq any(Laws::Semantics::MAYBE-TYPES.map(*.name)) ?? $base !! Nil
    }).List
}
#| Arguments for a call: a Maybe parameter takes a Maybe variable as is,
#| and a defined value wrapped as one.
sub coerce-maybe-args(Mu $decl, @args, Context $ctx) {
    my @m = maybe-params($decl, $ctx);
    (@args.kv.map(-> $i, $a {
        my $b = @m[$i];
        if !$b.defined { $a }
        orwith maybe-raw($a) -> $raw { $raw }
        else { Laws::IR::Prim.new(:op("maybe.some:$b"), :type(MaybeT($a.type)), :args($a), :loc($a.loc), :provenance($ctx.provenance)) }
    })).List
}

sub call-args(Mu $n, Context $ctx) {
    my @a = $n.args.args;
    for @a -> $a {
        $ctx.unsupported($n, 'named argument', 'named arguments are not supported') if $a ~~ RakuAST::ColonPair || $a ~~ RakuAST::FatArrow;
        $ctx.unsupported($n, 'argument flattening', 'slips/flattening are not supported') if $a ~~ RakuAST::ApplyPrefix && $a.prefix.operator eq '|';
    }
    @a
}

sub method-args(Mu $n, Mu $call, Context $ctx) {
    my @a = $call.args.defined ?? $call.args.args !! ();
    for @a -> $a {
        $ctx.unsupported($n, 'named argument', 'named arguments are not supported') if $a ~~ RakuAST::ColonPair || $a ~~ RakuAST::FatArrow;
        $ctx.unsupported($n, 'argument flattening', 'slips/flattening are not supported') if $a ~~ RakuAST::ApplyPrefix && $a.prefix.operator eq '|';
    }
    @a
}

sub prim-result(Str $op --> Laws::IR::Type) { %Laws::Semantics::PRIMITIVES{$op}.sig[*-1] }

sub binary(Mu $n, Mu $infix, Str $op, Laws::IR::Expr $l, Laws::IR::Expr $r, Context $ctx --> Laws::IR::Expr) {
    my $name = infix-name($op);
    my $decl = resolved($infix);
    $ctx.unsupported($n, "operator $name", "resolves to a non-CORE routine (user-defined or lexically overridden operators are not interpreted)",
        :capability('user-defined operator analysis')) unless $decl.defined && is-setting($decl);
    if is-hash($l.type) || is-hash($r.type) {
        $ctx.unsupported($n, "operator $name on hashes", ($op eq '==' | '!=' ?? "$op compares the numbers of pairs; use eqv" !! 'only eqv is supported between hashes'),
            :capability("semantic foundation entry for $name on hashes")) unless $op eq 'eqv' && ctv($decl) === &CORE::infix:<eqv>;
        $ctx.unsupported($n, 'eqv', "eqv between {$l.type} and {$r.type} is not supported") unless $l.type.same($r.type);
        return ir-eq($l, $r).clone(:loc($ctx.loc($n)), :provenance($ctx.provenance));
    }
    if is-collection($l.type) || is-collection($r.type) {
        my $loc = $ctx.loc($n);
        $ctx.unsupported($n, "operator $name on lists", ($op eq '==' | '!='
                ?? "$op compares the numbers of elements of lists; use eqv for equality or compare .elems explicitly"
                !! "only eqv is supported between lists"), :capability("semantic foundation entry for $name on lists"))
            unless $op eq 'eqv' && ctv($decl) === &CORE::infix:<eqv>;
        $ctx.unsupported($n, 'eqv', "eqv between {$l.type} and {$r.type} is not supported (both operands must be lists)")
            unless is-collection($l.type) && is-collection($r.type);
        $ctx.unsupported($n, 'eqv', "eqv between lists of different element types ({$l.type}, {$r.type}) is not supported")
            unless $l.type.params[0].same($r.type.params[0]);
        # eqv first compares the exact types: a List is never eqv to a Seq
        return Laws::IR::Const.new(:value(False), :type(B), :$loc, :provenance($ctx.provenance)) unless $l.type.name eq $r.type.name;
        return ir-eq($l, $r).clone(:$loc, :provenance($ctx.provenance));
    }
    # Int ** literal: for a non-negative exponent the result is the Int
    # product (a negative exponent gives a Rat, a variable one is not
    # modelled); expanded into multiplications, at most 16 factors
    if $op eq '**' && ctv($decl) === &CORE::infix:<**> && $l.type.same(I) {
        $ctx.unsupported($n, 'operator **', 'only a literal exponent 0..16 is supported (a variable exponent has no '
            ~ 'polynomial meaning; a negative one gives a Rat)', :capability('exponentiation'))
            unless $r ~~ Laws::IR::Const && $r.type.same(I) && 0 <= $r.value <= 16;
        my $loc = $ctx.loc($n);
        return Laws::IR::Const.new(:value(1), :type(I), :$loc, :provenance($ctx.provenance)) if $r.value == 0;
        my $acc = $l;
        $acc = Laws::IR::Prim.new(:op<int.mul>, :type(I), :args($acc, $l), :$loc, :provenance($ctx.provenance)) for 1..^$r.value;
        return $acc;
    }
    # FatRat arithmetic with an Int operand: Raku promotes the Int (the
    # result is a FatRat); comparisons are numeric either way
    my ($L, $R) = $l, $r;
    if $l.type.same(F) && $r.type.same(I) { $R = Laws::IR::Prim.new(:op<rat.from-int>, :type(F), :args($r), :loc($r.loc), :provenance($r.provenance)) }
    elsif $l.type.same(I) && $r.type.same(F) { $L = Laws::IR::Prim.new(:op<rat.from-int>, :type(F), :args($l), :loc($l.loc), :provenance($l.provenance)) }
    elsif $l.type.same(N) && $r.type.same(I) { $R = Laws::IR::Prim.new(:op<num.from-int>, :type(N), :args($r), :loc($r.loc), :provenance($r.provenance)) }
    elsif $l.type.same(I) && $r.type.same(N) { $L = Laws::IR::Prim.new(:op<num.from-int>, :type(N), :args($l), :loc($l.loc), :provenance($l.provenance)) }
    # ~ stringifies an Int operand
    if $op eq '~' {
        $L = Laws::IR::Prim.new(:op<int.str>, :type(S), :args($l), :loc($l.loc), :provenance($l.provenance)) if $l.type.same(I);
        $R = Laws::IR::Prim.new(:op<int.str>, :type(S), :args($r), :loc($r.loc), :provenance($r.provenance)) if $r.type.same(I);
    }
    if $op eq '/' && $l.type.same(I) && $r.type.same(I) {
        $ctx.unsupported($n, 'operator /', 'Int / Int is a Rat, which is not modelled (it degrades to Num on large denominators); '
            ~ 'use div for integer division or FatRat for exact rationals', :capability('Rat semantics'));
    }
    my $prim = core-interpretation($name, ctv($decl), [$L.type, $R.type]);
    if $prim && ($L !=== $l || $R !=== $r) {
        return Laws::IR::Prim.new(:op($prim), :type(prim-result($prim)), :args($L, $R), :loc($ctx.loc($n)), :provenance($ctx.provenance));
    }
    $ctx.unsupported($n, "operator $name", "no semantics for $name on ({$l.type}, {$r.type})",
        :capability("semantic foundation entry for $name")) unless $prim;
    Laws::IR::Prim.new(:op($prim), :type(prim-result($prim)), :args($l, $r), :loc($ctx.loc($n)), :provenance($ctx.provenance))
}


# ---------------------------------------------------------------- hashes ----

#| %( |$h, $k => $v, key => $v, ... ): a new Hash; pairs and slipped hashes
#| are stored in order, so a later pair wins (Hash.STORE).  Slipping a hash
#| is order-independent: its keys are distinct.
sub hash-composer(Mu $n, Context $ctx, &rec --> Laws::IR::Expr) {
    my $loc = $ctx.loc($n);
    my $prov = $ctx.provenance;
    my @st = $n.target.statements;
    $ctx.unsupported($n, '%( )', 'the empty hash %() has no value type here; build it from a typed hash') unless @st;
    $ctx.unsupported($n, '%( )', 'only a single list of pairs is supported') unless @st == 1 && plain-stmt(@st[0]);
    my $x = @st[0].expression;
    my @items = $x ~~ RakuAST::ApplyListInfix && $x.infix ~~ RakuAST::Infix && $x.infix.operator eq ',' ?? $x.operands.list !! ($x,);
    my @parts;   # ('slip', expr) | ('pair', key, value)
    for @items -> $it {
        if $it ~~ RakuAST::ApplyPrefix && $it.prefix ~~ RakuAST::Prefix && $it.prefix.operator eq '|' {
            my $d = resolved($it.prefix);
            $ctx.unsupported($it, 'slip |', 'the slip operator does not resolve to CORE') unless $d.defined && is-setting($d) && ctv($d) === &CORE::prefix:<|>;
            my $h = rec($it.operand);
            $ctx.unsupported($it, 'slip |', "only a hash can be slipped into %( ) here (got {$h.type})") unless is-hash($h.type);
            @parts.push: ('slip', $h);
        } elsif $it ~~ RakuAST::FatArrow {
            $ctx.unsupported($it, 'pair', 'keys must be AsciiStr') unless Laws::Types::is-ascii-str($it.key);
            @parts.push: ('pair', Laws::IR::Const.new(:value($it.key), :type(S), :loc($ctx.loc($it)), :provenance($prov)), rec($it.value));
        } elsif $it ~~ RakuAST::ApplyInfix && $it.infix ~~ RakuAST::Infix && $it.infix.operator eq '=>' {
            my $d = resolved($it.infix);
            $ctx.unsupported($it, 'pair', 'the pair constructor does not resolve to CORE') unless $d.defined && is-setting($d) && ctv($d) === &CORE::infix:«=>»;
            my $k = rec($it.left);
            $ctx.unsupported($it, 'pair', "the key must be an AsciiStr (got {$k.type}; other keys are coerced to Str, which is not modelled)") unless $k.type.same(S);
            @parts.push: ('pair', $k, rec($it.right));
        } else {
            $ctx.unsupported($it, '%( )', 'only pairs (k => v) and slipped hashes (|$h) are supported in %( )', :capability('hash construction'));
        }
    }
    my @vt = @parts.map({ .[0] eq 'slip' ?? .[1].type.params[0] !! .[2].type });
    my $e = @vt[0];
    $ctx.unsupported($n, '%( )', "the values have different types ({@vt.map(*.Str).unique.join(', ')})") unless @vt.all.same($e);
    $ctx.unsupported($n, '%( )', "hash values must be Int, Bool or AsciiStr (got $e)") unless Laws::Semantics::HASH-TYPES.first(*.same($e));
    my $H = HashT($e);
    my $acc = Laws::IR::Prim.new(:op(hash-op('empty', $e)), :type($H), :args(()), :$loc, :provenance($prov));
    # %(|$h, ...) starts from $h itself: %(|$h) is a new Hash with exactly
    # the pairs of $h, and the model of a hash is canonical (its pairs
    # sorted by key), so it is the same model value
    if @parts[0][0] eq 'slip' { $acc = @parts[0][1]; @parts.shift }
    for @parts -> $p {
        $acc = $p[0] eq 'slip'
            ?? Laws::IR::Prim.new(:op(hash-op('merge', $e)), :type($H), :args($acc, $p[1]), :$loc, :provenance($prov))
            !! Laws::IR::Prim.new(:op(hash-op('set', $e)), :type($H), :args($acc, $p[1], $p[2]), :$loc, :provenance($prov));
    }
    $acc
}

# ---------------------------------------------------------- collections ----

#| A List-typed view of a collection expression (a Seq is consumed into
#| the List of its values).
sub as-list(Laws::IR::Expr $x, Mu $n, Context $ctx --> Laws::IR::Expr) {
    given $x.type.name {
        when 'List' { $x }
        when 'Seq'  { my $e = $x.type.params[0];
                      Laws::IR::Prim.new(:op(list-op('seq-list', $e)), :type(ListT($e)), :args($x), :loc($x.loc), :provenance($x.provenance)) }
        when 'Array' { my $e = $x.type.params[0];
                      Laws::IR::Prim.new(:op(list-op('array-list', $e)), :type(ListT($e)), :args($x), :loc($x.loc), :provenance($x.provenance)) }
        default { $ctx.unsupported($n, 'list operation', "expected a list, got {$x.type}") }
    }
}

#| (a, b, |$xs, ...) and (): a List built from elements and slipped lists.
sub list-literal(Mu $n, Mu $comma, @operands, Context $ctx, &rec --> Laws::IR::Expr) {
    my $loc = $ctx.loc($n);
    if $comma.defined {
        my $d = resolved($comma);
        $ctx.unsupported($n, 'list', 'the comma operator does not resolve to CORE')
            unless $d.defined && is-setting($d) && ctv($d) === &CORE::infix:<,>;
    }
    my @items;   # [kind, expr]
    for @operands -> $o {
        if $o ~~ RakuAST::ApplyPrefix && $o.prefix ~~ RakuAST::Prefix && $o.prefix.operator eq '|' {
            my $d = resolved($o.prefix);
            $ctx.unsupported($o, 'slip |', 'the slip operator does not resolve to CORE')
                unless $d.defined && is-setting($d) && ctv($d) === &CORE::prefix:<|>;
            my $x = rec($o.operand);
            $ctx.unsupported($o, 'slip |', "only lists can be slipped (got {$x.type})") unless is-collection($x.type);
            @items.push: ['slip', as-list($x, $o, $ctx)];
        } else {
            my $x = rec($o);
            $ctx.unsupported($o, 'list element', 'nested lists are not supported (a list element that is itself a list stays a single item; use | to flatten)',
                :capability('nested collections')) if is-collection($x.type);
            @items.push: ['elem', $x];
        }
    }
    # a slipped () has no elements: it takes the element type of the others
    my sub empty-literal($x) { $x ~~ Laws::IR::Prim && $x.op.starts-with('list.nil:') }
    my @etypes = @items.grep(-> [$k, $x] { !($k eq 'slip' && empty-literal($x)) })
                       .map(-> [$k, $x] { $k eq 'slip' ?? $x.type.params[0] !! $x.type });
    my $e = @etypes ?? @etypes[0] !! I;   # () has no elements: typed as an Int list (eqv () with any list compares by value)
    @items = @items.map(-> [$k, $x] {
        $k eq 'slip' && empty-literal($x) ?? ['slip', $x.clone(:op(list-op('nil', $e)), :type(ListT($e)))] !! [$k, $x]
    });
    for @etypes -> $t {
        $ctx.unsupported($n, 'list', "a list must have elements of a single type (found {@etypes.map(*.Str).unique.join(', ')})")
            unless $t.same($e);
    }
    my $LT = ListT($e);
    my $acc = Laws::IR::Prim.new(:op(list-op('nil', $e)), :type($LT), :args(()), :$loc, :provenance($ctx.provenance));
    my $empty = True;
    for @items.reverse -> [$k, $x] {
        if $k eq 'elem' {
            $acc = Laws::IR::Prim.new(:op(list-op('cons', $e)), :type($LT), :args($x, $acc), :$loc, :provenance($ctx.provenance));
        } else {
            $acc = $empty ?? $x !! Laws::IR::Prim.new(:op(list-op('append', $e)), :type($LT), :args($x, $acc), :$loc, :provenance($ctx.provenance));
        }
        $empty = False;
    }
    $acc
}

#| A lambda argument of map / grep / reduce, with the given parameter types.
sub extract-lambda(Mu $a, Context $ctx, @types --> Laws::IR::Lambda) {
    my $loc = $ctx.loc($a);
    my $arity = @types.elems;
    my @params;
    my $body;
    if $a ~~ RakuAST::PointyBlock {
        my @ps = $a.signature.parameters;
        $ctx.unsupported($a, 'block', "the block must take exactly $arity parameter(s)") unless @ps == $arity;
        for @ps Z @types -> ($p, $t) {
            $ctx.unsupported($p, 'block parameter', 'only plain $name parameters are supported in blocks')
                unless $p.target ~~ RakuAST::ParameterTarget::Var && $p.target.name.starts-with('$') && !$p.where.defined
                       && !($p.^can('named') && $p.named) && !($p.^can('optional') && $p.optional);
            if $p.type.defined {
                my ($base, $smiley, $res) = parameter-type($p, $ctx);
                $ctx.unsupported($p, 'block parameter', "a parameter typed $base cannot receive the {$t} elements of the list")
                    unless $base eq $t.name && ($res === Int || $res === Bool);
            }
            @params.push: $ctx.fresh-var($p.target.name.substr(1), $t, $p.target, $ctx.loc($p));
        }
        my @st = $a.body.statement-list.statements;
        $ctx.unsupported($a, 'block', 'the block body must be a single expression') unless @st == 1 && plain-stmt(@st[0]);
        $body = extract-expr(@st[0].expression, $ctx);
    } elsif $a ~~ RakuAST::Block {
        $ctx.unsupported($a, 'block', "a block using the topic \$_ takes one argument, $arity needed") unless $arity == 1;
        my @st = $a.body.statement-list.statements;
        $ctx.unsupported($a, 'block', 'the block body must be a single expression') unless @st == 1 && plain-stmt(@st[0]);
        my $v = $ctx.fresh-var('_', @types[0], $a, $loc);
        @params.push: $v;
        $body = extract-expr(@st[0].expression, $ctx, :topic($v));
    } elsif $a ~~ RakuAST::Var::Lexical && $a.name.starts-with('&') {
        my $decl = resolved($a);
        my $id = $decl ~~ RakuAST::Sub ?? $ctx.subs{$decl.WHICH} !! Nil;
        $ctx.unsupported($a, "function {$a.name}", 'only analysed top-level routines can be passed') unless $id && !$id.starts-with('LAWS-');
        for ^$arity { @params.push: $ctx.fresh-var("arg$_", @types[$_], $a.WHICH ~ "-$_", $loc) }
        my $rt = $ctx.sub-results{$id} // $ctx.unsupported($a, "function {$a.name}", 'return type unknown');
        $body = Laws::IR::Call.new(:fn($id), :args(@params), :type($rt), :$loc, :provenance($ctx.provenance));
    } else {
        my $stars = count-whatever($a);
        $ctx.unsupported($a, 'lambda', "expected a block, a WhateverCode with $arity * or an &function (found {$a.^name.subst('RakuAST::', '')})",
            :capability('general Callable arguments')) unless $stars == $arity && $stars > 0;
        for ^$arity { @params.push: $ctx.fresh-var('w' ~ $_, @types[$_], $a.WHICH ~ "-w$_", $loc) }
        my @queue = @params;
        $body = extract-expr($a, $ctx, :whatever(@queue));
    }
    Laws::IR::Lambda.new(:@params, :$body, :type(FnT(|@params.map(*.type), $body.type)), :$loc, :provenance($ctx.provenance))
}

#| A CORE method on a List or Seq receiver.
sub collection-method(Mu $n, Mu $pf, Str $m, Laws::IR::Expr $recv, Context $ctx, &rec --> Laws::IR::Expr) {
    my $loc = $ctx.loc($n);
    my $prov = $ctx.provenance;
    $ctx.unsupported($n, "method .$m", "method .$m on {$recv.type.name} has no semantics in foundation {Laws::Semantics::VERSION} "
        ~ "(supported: {Laws::Semantics::LIST-METHODS.keys.sort.join(' ')})", :capability("semantic foundation entry for .$m"))
        unless $m ∈ Laws::Semantics::LIST-METHODS;
    $ctx.unsupported($n, "method .$m", "Array.$m is not supported on a read-only Array (supported: "
        ~ "{Laws::Semantics::ARRAY-METHODS.keys.sort.join(' ')}; use .List first)") if $recv.type.name eq 'Array' && $m ∉ Laws::Semantics::ARRAY-METHODS;
    $ctx.unsupported($n, "method .$m", "{$recv.type.name}.$m is not the CORE method (the class was modified at run time)")
        unless core-method-intact($recv.type.name, $m);
    my @args = $pf.args.args;
    for @args -> $a {
        $ctx.unsupported($n, 'named argument', 'named arguments are not supported') if $a ~~ RakuAST::ColonPair || $a ~~ RakuAST::FatArrow;
    }
    my sub nargs(Int $k) { $ctx.unsupported($n, "method .$m", "takes $k argument(s) here") unless @args == $k }
    my $e = $recv.type.params[0];
    given $m {
        when 'List' {
            nargs(0);
            return as-list($recv, $n, $ctx);
        }
        when 'elems' {
            nargs(0);
            return Laws::IR::Prim.new(:op(list-op('elems', $e)), :type(I), :args(as-list($recv, $n, $ctx)), :$loc, :provenance($prov));
        }
        when 'reverse' {
            nargs(0);
            return Laws::IR::Prim.new(:op(list-op('reverse', $e)), :type(SeqT($e)), :args(as-list($recv, $n, $ctx)), :$loc, :provenance($prov));
        }
        when 'sum' {
            nargs(0);
            $ctx.unsupported($n, 'method .sum', "only Int lists are supported (got {$recv.type})") unless $e.same(I);
            return Laws::IR::Prim.new(:op<list.sum:Int>, :type(I), :args(as-list($recv, $n, $ctx)), :$loc, :provenance($prov));
        }
        when 'map' {
            nargs(1);
            my $lam = extract-lambda(@args[0], $ctx, [$e]);
            my $r = $lam.body.type;
            $ctx.unsupported($n, 'method .map', "the block must return Int, Bool, FatRat or Num (got $r)") unless Laws::Semantics::ELEMENT-TYPES.first(*.same($r));
            return Laws::IR::Prim.new(:op(list-op('map', $e, $r)), :type(SeqT($r)), :args($lam, as-list($recv, $n, $ctx)), :$loc, :provenance($prov));
        }
        when 'grep' {
            nargs(1);
            my $lam = extract-lambda(@args[0], $ctx, [$e]);
            $ctx.unsupported($n, 'method .grep', "the block must return a Bool (truthiness of {$lam.body.type} is not modelled)")
                unless $lam.body.type.same(B);
            return Laws::IR::Prim.new(:op(list-op('grep', $e)), :type(SeqT($e)), :args($lam, as-list($recv, $n, $ctx)), :$loc, :provenance($prov));
        }
        when 'reduce' {
            nargs(1);
            my $lam = extract-lambda(@args[0], $ctx, [$e, $e]);
            $ctx.unsupported($n, 'method .reduce', "the block must return {$e} (got {$lam.body.type})") unless $lam.body.type.same($e);
            return Laws::IR::Prim.new(:op(list-op('reduce', $e)), :type($e), :args($lam, as-list($recv, $n, $ctx)), :$loc, :provenance($prov));
        }
    }
    $ctx.unsupported($n, "method .$m", 'not supported');
}

# ---------------------------------------------------------- propositions ----

#| Translate an expression in proposition position.  Quantifiers are only
#| allowed here.
our sub extract-prop(Mu $n, Context $ctx --> Laws::IR::Prop) is export {
    my $loc = $ctx.loc($n);
    given $n {
        when RakuAST::Circumfix::Parentheses {
            my @st = $n.semilist.statements;
            return extract-prop(@st[0].expression, $ctx) if @st == 1 && plain-stmt(@st[0]);
        }
        when RakuAST::ApplyInfix {
            my $infix = $n.infix;
            if $infix ~~ RakuAST::Infix && $infix.operator eq any(<&& and || or>) && is-setting(resolved($infix) // Any) {
                my $core = ctv(resolved($infix));
                my $name = infix-name($infix.operator);
                if $core === CORE::{'&' ~ $name} {
                    my $l = extract-prop($n.left, $ctx);
                    my $r = extract-prop($n.right, $ctx);
                    return $infix.operator eq any(<&& and>) ?? p-and($l, $r) !! p-or($l, $r);
                }
            }
        }
        when RakuAST::ApplyPrefix {
            my $prefix = $n.prefix;
            if $prefix ~~ RakuAST::Prefix && $prefix.operator eq any(<! not>) && is-setting(resolved($prefix) // Any)
               && ctv(resolved($prefix)) === CORE::{'&' ~ prefix-name($prefix.operator)} {
                return p-not(extract-prop($n.operand, $ctx));
            }
        }
        when RakuAST::Ternary {
            my $c = extract-expr($n.condition, $ctx);
            if $c.type.same(B) {
                my $cp = p-holds($c);
                return p-and(p-implies($cp, extract-prop($n.then, $ctx)), p-implies(p-not($cp), extract-prop($n.else, $ctx)));
            }
        }
        when RakuAST::Call::Name {
            my $decl = resolved($n);
            if $decl ~~ RakuAST::Sub {
                my $id = $ctx.subs{$decl.WHICH} // '';
                if $id eq 'LAWS-EXISTS' | 'LAWS-FORALL' {
                    my $block = $n.args.args[0];
                    $ctx.unsupported($n, 'quantifier', 'malformed quantifier') unless $block ~~ RakuAST::PointyBlock;
                    my @params = extract-signature($block.signature, $ctx, :what('quantified variable'));
                    my @st = $block.body.statement-list.statements;
                    $ctx.unsupported($n, 'quantifier body', 'a quantifier body must be a single proposition') unless @st == 1 && plain-stmt(@st[0]);
                    my $body = extract-prop(@st[0].expression, $ctx);
                    my @prem = @params.map({ |.premises });
                    my @vars = @params.map(*.var);
                    return $id eq 'LAWS-EXISTS'
                        ?? Laws::IR::Exists.new(:@vars, :body(p-and(|@prem, $body)), :$loc, :provenance($ctx.provenance))
                        !! Laws::IR::ForAll.new(:@vars, :body(p-implies(p-and(|@prem), $body)), :$loc, :provenance($ctx.provenance));
                }
                if $id eq 'LAWS-FORALL-IN' {
                    $ctx.unsupported($n, 'forall ... in', 'quantification over collection elements requires finite collection semantics',
                        :capability('collections (Milestone 5)'));
                }
            }
        }
    }
    my $e = extract-expr($n, $ctx);
    $ctx.unsupported($n, 'proposition', "a law must state a Bool proposition; this expression has type {$e.type}") unless $e.type.same(B);
    p-holds($e)
}

# ------------------------------------------------------------- routines ----

#| Body of a routine: optional `my $x = EXPR;` bindings then a final
#| expression (optionally `return EXPR`).
our sub extract-body(Mu $sub, Context $ctx --> Laws::IR::Expr) is export {
    my @st = $sub.body.statement-list.statements;
    $ctx.unsupported($sub, 'routine body', 'empty body') unless @st;
    my @lets;
    my %locals;                        # declarations of this body's `my` scalars
    my %assigned = reassigned-locals(@st.head(*-1));
    if %assigned {
        # closures capture the container, not the value (experiments/m9/02):
        # a reassigned variable must not be visible to any closure
        for closure-references($sub.body) -> $ref {
            my $d = resolved($ref);
            $ctx.unsupported($ref, 'variable ' ~ $ref.name, 'is reassigned and also used inside a closure; a closure sees the '
                ~ 'container, so its value would depend on when it is called', :capability('captured mutable variables'))
                if $d.defined && %assigned{$d.WHICH};
        }
    }
    # local mutable containers (M9, foundation 0.6.0): `my @a = ...` and
    # `my %h = ...` are fresh copies; each mutation statement is a new
    # binding (SSA).  Aliasing is excluded: before a container's last
    # mutation, it may only be read where the result is a copied scalar.
    my %containers;                    # declarations of this body's `my @a` / `my %h`
    my %fresh;                         # `my $p` holding an object built here by C.new, never another object
    my %last-mutation;                 # container declaration => index of its last mutation
    for @st.head(*-1).kv -> $i, $s {
        with container-mutation($s) -> %m { with resolved(%m<target>) { %last-mutation{.WHICH} = $i } }
    }
    for @st.head(*-1).kv -> $si, $s {
        # aliasing: a statement before a container's last mutation may read
        # it only into a scalar value (copied), never bind or keep a view
        my @early = mentioned-declarations($s).grep({ (%last-mutation{$_} // -1) > $si });
        if $s ~~ RakuAST::Statement::For {
            @lets.push: extract-for($s, $ctx, %locals);
            next;
        }
        with container-mutation($s) -> %m {
            my $decl = resolved(%m<target>);
            if %m<kind> eq 'attribute' {
                $ctx.unsupported($s, 'mutation', "only an object built in this body by C.new (and held only by one `my` variable) may "
                    ~ "have its attributes assigned: another variable or the caller may share it", :capability('aliased objects'))
                    unless $decl.defined && %fresh{$decl.WHICH};
            } else {
                $ctx.unsupported($s, 'mutation', 'only local `my @a` / `my %h` containers declared earlier in this body may be mutated '
                    ~ '(parameters are read-only; outer, dynamic and attribute containers are not modelled)', :capability('mutable state'))
                    unless $decl.defined && %containers{$decl.WHICH};
            }
            my $cur = $ctx.vars{$decl.WHICH};
            my $guard = assignment-guard($s, $ctx);
            my $value = mutated-value(%m, $cur, $ctx);
            $value = guarded($value, $guard, $cur);
            my $var = $ctx.fresh-var(%m<target>.name.substr(1), $value.type, $decl, $ctx.loc($s));
            @lets.push: [$var, $value];
            next;
        }
        if $s ~~ RakuAST::Statement::If | RakuAST::Statement::Unless {
            @lets.append: conditional-assignments($s, $ctx, %locals, %fresh, @early);
            next;
        }
        $ctx.unsupported($s, 'statement', 'only `my $name = EXPR;` bindings, assignments to them, accumulating `for` loops and '
            ~ '`if` statements assigning to them may precede the result expression', :capability('statement sequencing'))
            unless $s ~~ RakuAST::Statement::Expression;
        my $d = $s.expression;
        # controlled mutable state (M9): reassignment of this body's own
        # scalar locals, as straight-line statements, becomes a new binding
        with assignment-target($d) -> $target {
            my $decl = resolved($target);
            $ctx.unsupported($d, 'assignment', 'only local `my` scalars declared earlier in this routine body may be assigned '
                ~ '(parameters are read-only; outer, dynamic and attribute variables are not modelled)',
                :capability('mutable state')) unless $decl.defined && %locals{$decl.WHICH};
            my $cur = $ctx.vars{$decl.WHICH};
            my $guard = assignment-guard($s, $ctx);
            my $value = assigned-value($d, $cur, $ctx);
            no-alias($s, $value, @early, $ctx);
            %fresh{$decl.WHICH}:delete unless $value ~~ Laws::IR::Prim && $value.op.starts-with('obj.new:');
            $ctx.unsupported($s, 'conditional assignment', "the assignment would change the variable's type (from {$cur.type} to {$value.type}) only when the condition holds")
                if $guard.defined && !$value.type.same($cur.type);
            $value = guarded($value, $guard, $cur);
            $ctx.unsupported($s, 'assignment', 'the value would be a Seq, which can be iterated only once; call .List on it',
                :capability('Seq values in variables')) if $value.type.name eq 'Seq';
            my $var = $ctx.fresh-var($target.name.substr(1), $value.type, $decl, $ctx.loc($d));   # rebinds the declaration
            @lets.push: [$var, $value];
            next;
        }
        $ctx.unsupported($s, $d.^name.subst('RakuAST::', ''), 'only `my $name = EXPR;` bindings may precede the result expression',
            :capability('statement sequencing / mutable state')) unless $d ~~ RakuAST::VarDeclaration::Simple;
        $ctx.unsupported($s, 'statement modifier', 'a declaration with a statement modifier is not supported') unless plain-stmt($s);
        $ctx.unsupported($s, 'variable declaration', "only 'my' variables are supported") unless $d.scope eq 'my';
        $ctx.unsupported($s, 'variable declaration', 'only scalar, @array and %hash variables are supported') unless $d.name.substr(0, 1) eq any(<$ @ %>);
        $ctx.unsupported($s, 'variable declaration', 'typed local variables are not supported') if $d.type.defined;
        $ctx.unsupported($s, 'variable declaration', 'variables must be initialized') unless $d.initializer.defined;
        $ctx.unsupported($s, 'variable trait', 'traits on variables are not supported') if $d.traits;
        my $init = $d.initializer;
        $ctx.unsupported($s, 'initializer', 'only = and := initializers are supported')
            unless $init ~~ RakuAST::Initializer::Assign | RakuAST::Initializer::Bind;
        my $value = extract-expr($init.expression, $ctx);
        if $d.name.substr(0, 1) eq '@' | '%' {
            $ctx.unsupported($s, 'variable declaration', "binding {$d.name} with := makes it an alias of its value, not a copy; write =",
                :capability('aliased containers')) if $init ~~ RakuAST::Initializer::Bind;
            if $d.name.starts-with('@') {
                my $l = as-list($value, $init.expression, $ctx);
                $value = Laws::IR::Prim.new(:op(list-op('to-array', $l.type.params[0])), :type(ArrayT($l.type.params[0])), :args($l),
                    :loc($ctx.loc($d)), :provenance($ctx.provenance));
            } else {
                $ctx.unsupported($s, 'variable declaration', "{$d.name} must be initialized with a hash (IntHash, StrHash, BoolHash or %( ... )), got {$value.type}")
                    unless is-hash($value.type);
            }
            my $var = $ctx.fresh-var($d.name.substr(1), $value.type, $d, $ctx.loc($d));
            %containers{$d.WHICH} = True;
            @lets.push: [$var, $value];
            next;
        }
        $ctx.unsupported($s, 'binding', "\${$d.name.substr(1)} := ... would alias a container that is mutated later; write =",
            :capability('aliased containers')) if @early && $init ~~ RakuAST::Initializer::Bind;
        no-alias($s, $value, @early, $ctx);
        $ctx.unsupported($s, 'variable declaration', "\${$d.name.substr(1)} would hold a Seq, which can be iterated only once; "
            ~ "call .List on it", :capability('Seq values in variables')) if $value.type.name eq 'Seq';
        # The variable is a container: a later statement-level assignment
        # (below) rebinds it to a new IR variable (SSA).
        my $var = $ctx.fresh-var($d.name.substr(1), $value.type, $d, $ctx.loc($d));
        %locals{$d.WHICH} = True;
        %fresh{$d.WHICH} = True if $value ~~ Laws::IR::Prim && $value.op.starts-with('obj.new:');
        @lets.push: [$var, $value];
    }
    my $body = result-statement(@st[*-1], $ctx);
    for @lets.reverse -> [$var, $value] {
        $body = Laws::IR::Let.new(:$var, :$value, :$body, :type($body.type), :loc($var.loc), :provenance($ctx.provenance));
    }
    $body
}

#| The value of a routine body's last statement: an expression (or
#| `return EXPR`), or a conditional whose every branch is one: `if` /
#| `elsif` / `else`, and `with` / `else` on a parameter that admits a
#| type object (Int $x), whose topic $_ in the first branch is the
#| parameter's value.  An `else` is required: without one the statement's
#| value is Empty when no branch runs, which is not modelled (so `unless`
#| and `without`, which take no else, are not results).
sub result-statement(Mu $s, Context $ctx, Laws::IR::Var :$topic --> Laws::IR::Expr) {
    my %t = $topic.defined ?? (:$topic) !! ();
    if plain-stmt($s) {
        my $e = $s.expression;
        if $e ~~ RakuAST::Call::Name && $e.name.canonicalize eq 'return' && is-setting(resolved($e) // Any) && ctv(resolved($e)) === &CORE::return {
            my @a = $e.args.args;
            $ctx.unsupported($e, 'return', 'return needs exactly one value') unless @a == 1;
            $e = @a[0];
        }
        return extract-expr($e, $ctx, |%t);
    }
    my $kind = $s.^name.subst('RakuAST::Statement::', '');
    $ctx.unsupported($s, $s.^name.subst('RakuAST::', ''), 'the result must be an expression or an if / with / without with an else',
        :capability('statement-level control flow'))
        unless $s ~~ RakuAST::Statement::If | RakuAST::Statement::With;
    $ctx.unsupported($s, $kind, 'a labelled conditional is not supported') if $s.labels;
    my $loc  = $ctx.loc($s);
    my $prov = $ctx.provenance;
    # one branch: a block without a signature holding one result statement
    my &branch = -> Mu $blk, :$topic {
        $ctx.unsupported($blk, 'block', 'a pointy block (-> $v { }) as a branch is not supported') if $blk.signature.defined;
        my @b = $blk.body.statement-list.statements;
        $ctx.unsupported($blk, 'block', 'each branch must hold exactly one result expression') unless @b == 1;
        result-statement(@b[0], $ctx, |($topic.defined ?? (:$topic) !! %t))
    };
    # the definedness of a with subject, and the topic it binds
    my $counter = 0;
    my &subject = -> Mu $cond {
        my $raw = maybe-raw(extract-expr($cond, $ctx, |%t));
        $ctx.unsupported($cond, $kind, 'with is supported on a parameter declared T $x, T:_ $x or T:U $x (Int, Bool, FatRat, Num)')
            unless $raw;
        my $base = $raw.type.params[0];
        my $v = Laws::IR::Var.new(:name('%topic' ~ $raw.name ~ ++$counter), :type($base), :$loc, :provenance($prov));
        (Laws::IR::Prim.new(:op("maybe.defined:{$base.name}"), :type(B), :args($raw), :$loc, :provenance($prov)),
         $v, Laws::IR::Prim.new(:op("maybe.val:{$base.name}"), :type($base), :args($raw), :$loc, :provenance($prov)))
    };
    my &bind = -> $v, $value, $body { Laws::IR::Let.new(:var($v), :$value, :$body, :type($body.type), :$loc, :provenance($prov)) };
    my &bool-cond = -> Mu $c {
        my $x = extract-expr($c, $ctx, |%t);
        $ctx.unsupported($c, 'condition', "an if condition must be Bool (truthiness of {$x.type} is not modelled)") unless $x.type.same(B);
        $x
    };
    $ctx.unsupported($s, $kind, 'an else branch is required (without one the value is Empty when no branch runs)')
        unless $s.else.defined;
    my ($c, $then, $else);
    if $s ~~ RakuAST::Statement::If {
        $c = bool-cond($s.condition);
        $then = branch($s.then);
        $else = branch($s.else);
    } else {
        # with: the first branch gets the value as $_; the others see a
        # type object as $_, which is not usable
        my ($d, $v, $val) = subject($s.condition);
        $c = $d;
        $then = bind($v, $val, branch($s.then, :topic($v)));
        $else = branch($s.else);
    }
    for $s.elsifs.reverse -> $ei {
        $ctx.unsupported($ei, 'orwith', 'orwith is not supported') unless $ei.^name eq 'RakuAST::Statement::Elsif';
        my $ec = bool-cond($ei.condition);
        my $et = branch($ei.then);
        $ctx.unsupported($ei, 'conditional', "branches have different types ({$et.type} / {$else.type})") unless $et.type.same($else.type);
        $else = Laws::IR::If.new(:cond($ec), :then($et), :$else, :type($et.type), :$loc, :provenance($prov));
    }
    $ctx.unsupported($s, 'conditional', "branches have different types ({$then.type} / {$else.type})") unless $then.type.same($else.type);
    Laws::IR::If.new(:cond($c), :$then, :$else, :type($then.type), :$loc, :provenance($prov))
}

#| The variable assigned by a statement-level `$x = e`, `$x op= e`,
#| `$x++`, `++$x`, `$x--` or `--$x` (or Nil).
sub assignment-target(Mu $d) {
    if $d ~~ RakuAST::ApplyInfix && ($d.infix ~~ RakuAST::Assignment || $d.infix ~~ RakuAST::MetaInfix::Assign) {
        return $d.left if $d.left ~~ RakuAST::Var::Lexical && $d.left.name.starts-with('$');
        return Nil;
    }
    if ($d ~~ RakuAST::ApplyPostfix && $d.postfix ~~ RakuAST::Postfix && $d.postfix.operator eq any(<++ -->))
       || ($d ~~ RakuAST::ApplyPrefix && $d.prefix ~~ RakuAST::Prefix && $d.prefix.operator eq any(<++ -->)) {
        return $d.operand if $d.operand ~~ RakuAST::Var::Lexical && $d.operand.name.starts-with('$');
    }
    Nil
}

#| The value assigned by a statement-level assignment to a local whose
#| current value is $cur.
sub assigned-value(Mu $d, Laws::IR::Expr $cur, Context $ctx, :$topic --> Laws::IR::Expr) {
    my $loc = $ctx.loc($d);
    my %t = $topic.defined ?? (:$topic) !! ();
    given $d {
        when RakuAST::ApplyInfix {
            my $ix = $d.infix;
            return extract-expr($d.right, $ctx, |%t) if $ix ~~ RakuAST::Assignment;
            my $inner = $ix.infix;
            $ctx.unsupported($d, "operator {$ix.DEPARSE}", 'only op= with a plain operator is supported') unless $inner ~~ RakuAST::Infix;
            $ctx.unsupported($d, "operator {$inner.operator}=", 'short-circuit and comparison assignment operators are not supported')
                if $inner.operator eq any(<|| && // or and andthen orelse ^^ xor = == != < > <= >= eq ne lt gt le ge>);
            binary($d, $inner, $inner.operator, $cur.clone(:$loc), extract-expr($d.right, $ctx, |%t), $ctx)
        }
        default {   # ++ / -- on an Int
            my $o = $d.?postfix // $d.?prefix;
            my $op = $o.operator;
            my $od = resolved($o);
            $ctx.unsupported($d, "operator $op", 'resolves to a non-CORE routine') unless $od.defined && is-setting($od);
            $ctx.unsupported($d, "operator $op", "$op is interpreted on Int:D values only (on other types it calls .succ/.pred)")
                unless $cur.type.same(I);
            Laws::IR::Prim.new(:op($op eq '++' ?? 'int.add' !! 'int.sub'), :type(I),
                :args($cur.clone(:$loc), Laws::IR::Const.new(:value(1), :type(I), :$loc, :provenance($ctx.provenance))),
                :$loc, :provenance($ctx.provenance))
        }
    }
}

#| `for LIST -> $x { $acc = ...; ... }` (or using `$_`), whose body only
#| updates one local accumulator: a left fold over the list (M9).  Returns
#| the new binding [var, value] of the accumulator.
sub extract-for(Mu $s, Context $ctx, %locals --> List) {
    my $loc = $ctx.loc($s);
    my sub no(Str $why) { $ctx.unsupported($s, 'for loop', $why, :capability('loop semantics')) }
    no("only serial loops are supported (not {$s.mode})") unless $s.mode eq 'serial';
    my $src = $s.source;
    # like a reduction, a loop over an item iterates once: `for $xs` binds
    # the whole list (D-017)
    my $plain = ($src ~~ RakuAST::Circumfix::Parentheses)
             || ($src ~~ RakuAST::ApplyPostfix && $src.postfix ~~ RakuAST::Call::Method)
             || ($src ~~ RakuAST::ApplyPrefix && $src.prefix ~~ RakuAST::Prefix && $src.prefix.operator eq '|');
    no('the loop source may be an itemized list: `for $xs` iterates once, over the item $xs; write `for $xs.List`')
        unless $plain;
    if $src ~~ RakuAST::ApplyPrefix {
        my $d = resolved($src.prefix);
        no('the slip operator does not resolve to CORE') unless $d.defined && is-setting($d) && ctv($d) === &CORE::prefix:<|>;
        $src = $src.operand;
    }
    my $xs = as-list(extract-expr($src, $ctx), $s, $ctx);
    my $e = $xs.type.params[0];
    my $body = $s.body;
    my @st = $body.body.statement-list.statements;
    no('the loop body is empty') unless @st;
    # the single accumulator
    my $decl;
    for @st -> $st {
        no('the loop body may only assign to one local accumulator (`$acc = ...`, `$acc op= ...`, `$acc++`); '
            ~ 'other statements (declarations, next, last, calls for effect) are not supported') unless $st ~~ RakuAST::Statement::Expression;
        my $t = assignment-target($st.expression) // no('the loop body may only assign to one local accumulator (`$acc = ...`, `$acc op= ...`, `$acc++`)');
        my $d = resolved($t);
        no("only `my` scalars declared before the loop may be updated in it (not {$t.name})") unless $d.defined && %locals{$d.WHICH};
        no('the loop body updates more than one variable; only one accumulator is supported') if $decl.defined && $d.WHICH ne $decl.WHICH;
        $decl = $d;
    }
    my $init = $ctx.vars{$decl.WHICH};
    my $A = $init.type;
    no("the accumulator holds {$A}; only Int and Bool accumulators are supported") unless $A.same(I) || $A.same(B);
    # the body as a lambda (acc, element)
    my $accv = $ctx.fresh-var($decl.name.substr(1), $A, $decl, $loc);
    my ($elem, $topic);
    if $body ~~ RakuAST::PointyBlock {
        my @ps = $body.signature.parameters;
        no('the loop block must take exactly one parameter') unless @ps == 1;
        my $p = @ps[0];
        no('only a plain $name loop parameter is supported')
            unless $p.target ~~ RakuAST::ParameterTarget::Var && $p.target.name.starts-with('$') && !$p.where.defined && !$p.type.defined
                   && !($p.^can('named') && $p.named) && !($p.^can('optional') && $p.optional) && !$p.traits;
        $elem = $ctx.fresh-var($p.target.name.substr(1), $e, $p.target, $ctx.loc($p));
    } else {
        $elem = $ctx.fresh-var('_', $e, $body, $loc);
        $topic = $elem;
    }
    my @inner;
    for @st -> $st {
        my $d = $st.expression;
        my $cur = $ctx.vars{$decl.WHICH};
        my $guard = assignment-guard($st, $ctx, :$topic);
        my $v = assigned-value($d, $cur, $ctx, :$topic);
        no("the accumulator would change type in the loop (from {$A} to {$v.type})") unless $v.type.same($A);
        $v = guarded($v, $guard, $cur);
        my $nv = $ctx.fresh-var($decl.name.substr(1), $A, $decl, $ctx.loc($d));
        @inner.push: [$nv, $v];
    }
    my $lbody = @inner[*-1][0];
    for @inner.reverse -> [$var, $value] {
        $lbody = Laws::IR::Let.new(:$var, :$value, :body($lbody), :type($A), :loc($var.loc), :provenance($ctx.provenance));
    }
    my $lam = Laws::IR::Lambda.new(:params($accv, $elem), :body($lbody), :type(FnT($A, $e, $A)), :$loc, :provenance($ctx.provenance));
    my $fold = Laws::IR::Prim.new(:op(list-op('fold', $e, $A)), :type($A), :args($lam, $xs, $init), :$loc, :provenance($ctx.provenance));
    my $after = $ctx.fresh-var($decl.name.substr(1), $A, $decl, $loc);   # rebinds the accumulator after the loop
    [$after, $fold]
}

#| The `if` / `unless` modifier of an assignment statement, as a Bool
#| condition (Nil if none); any other modifier is unsupported.
sub assignment-guard(Mu $s, Context $ctx, :$topic) {
    $ctx.unsupported($s, 'statement modifier', "a loop modifier ({$s.loop-modifier.^name.subst('RakuAST::StatementModifier::', '').lc}) is not supported",
        :capability('loop semantics')) if $s.loop-modifier.defined;
    my $m = $s.condition-modifier;
    return Nil without $m;
    $ctx.unsupported($s, 'statement modifier', "only `if` and `unless` modifiers are supported on assignments (not {$m.^name.subst('RakuAST::StatementModifier::', '').lc})")
        unless $m ~~ RakuAST::StatementModifier::If | RakuAST::StatementModifier::Unless;
    my %t = $topic.defined ?? (:$topic) !! ();
    my $c = extract-expr($m.expression, $ctx, |%t);
    $ctx.unsupported($s, 'statement modifier', "the condition must be a Bool (got {$c.type}); truthiness of other types is not interpreted")
        unless $c.type.same(B);
    $m ~~ RakuAST::StatementModifier::Unless
        ?? Laws::IR::Prim.new(:op<bool.not>, :type(B), :args($c), :loc($c.loc), :provenance($ctx.provenance))
        !! $c
}

#| An `if` / `elsif` / `else` (or `unless`) statement before the result,
#| whose branches only assign to earlier scalar locals: each assignment
#| becomes a binding guarded by "this branch runs" (`$x = c ?? v !! $x`),
#| so an untaken branch leaves every variable as it was (an SSA join).
#| The conditions are bound to Bool variables once, in order: a later
#| condition is evaluated only when the earlier ones are False, and then
#| no earlier branch has changed anything.  Branches may nest.
sub conditional-assignments(Mu $s, Context $ctx, %locals, %fresh, @early, :$outer --> List) {
    $ctx.unsupported($s, 'conditional', 'a labelled conditional is not supported') if $s.labels;
    my $loc  = $ctx.loc($s);
    my $prov = $ctx.provenance;
    my $false = Laws::IR::Const.new(:value(False), :type(B), :$loc, :provenance($prov));
    my &and  = -> $a, $b { $a.defined ?? Laws::IR::If.new(:cond($a), :then($b), :else($false), :type(B), :$loc, :provenance($prov)) !! $b };
    my &not  = -> $a { Laws::IR::Prim.new(:op<bool.not>, :type(B), :args($a), :$loc, :provenance($prov)) };
    my @lets;
    my &bind = -> $value {
        my $v = $ctx.fresh-var('%cond', B, $value, $loc);
        @lets.push: [$v, $value];
        $v
    };
    my $rest = $outer;            # no branch has run yet (Nil: True)
    for conditional-parts($s) -> ($cond, $blk) {
        $ctx.unsupported($blk, 'block', 'a pointy block (-> $v { }) as a branch is not supported') if $blk.signature.defined;
        my $g;
        if $cond.defined {
            my $c = extract-expr($cond, $ctx);
            $ctx.unsupported($cond, 'condition', "an if condition must be Bool (truthiness of {$c.type} is not modelled)") unless $c.type.same(B);
            $c = not($c) if $s ~~ RakuAST::Statement::Unless;
            $g = bind(and($rest, $c));
            $rest = bind(and($rest, not($g)));
        } else {
            $g = $rest // Laws::IR::Const.new(:value(True), :type(B), :$loc, :provenance($prov));
        }
        for $blk.body.statement-list.statements -> $b {
            if $b ~~ RakuAST::Statement::If | RakuAST::Statement::Unless {
                @lets.append: conditional-assignments($b, $ctx, %locals, %fresh, @early, :outer($g));
                next;
            }
            my $target = $b ~~ RakuAST::Statement::Expression ?? assignment-target($b.expression) !! Nil;
            $ctx.unsupported($b, 'statement', 'a branch of an if statement before the result may only assign to `my` scalars declared '
                ~ 'earlier in this body (no declarations, loops or container mutations)', :capability('statement sequencing'))
                unless $target.defined;
            my $decl = resolved($target);
            $ctx.unsupported($b, 'assignment', 'only local `my` scalars declared earlier in this routine body may be assigned '
                ~ '(parameters are read-only; outer, dynamic and attribute variables are not modelled)',
                :capability('mutable state')) unless $decl.defined && %locals{$decl.WHICH};
            my $cur = $ctx.vars{$decl.WHICH};
            my $inner = assignment-guard($b, $ctx);
            my $guard = $inner.defined ?? and($g, $inner) !! $g;
            my $value = assigned-value($b.expression, $cur, $ctx);
            no-alias($b, $value, @early, $ctx);
            %fresh{$decl.WHICH}:delete;
            $ctx.unsupported($b, 'conditional assignment', "the assignment would change the variable's type (from {$cur.type} to {$value.type}) only when the branch runs")
                unless $value.type.same($cur.type);
            $value = guarded($value, $guard, $cur);
            my $var = $ctx.fresh-var($target.name.substr(1), $value.type, $decl, $ctx.loc($b));
            @lets.push: [$var, $value];
        }
    }
    @lets.List
}

#| Wrap an assigned value in its guard: `x = v if c` is `x = c ?? v !! x`.
sub guarded(Laws::IR::Expr $v, $guard, Laws::IR::Expr $cur --> Laws::IR::Expr) {
    return $v without $guard;
    Laws::IR::If.new(:cond($guard), :then($v), :else($cur.clone(:loc($v.loc))), :type($v.type), :loc($v.loc), :provenance($v.provenance))
}

#| A value computed from a container that is mutated later must be a
#| scalar: a List, Seq or slip may share the container's element
#| containers, or be lazy, and then see the later mutation
#| (experiments/m9/NOTES.md, "mutable containers").
sub no-alias(Mu $s, Laws::IR::Expr $value, @early, Context $ctx) {
    return unless @early;
    $ctx.unsupported($s, 'aliasing', "this value ({$value.type}) is computed from a container that is mutated later; it could share "
        ~ 'its elements or be computed lazily. Only Int, Bool, Str, FatRat and Num values may be taken before the last mutation',
        :capability('aliased containers')) unless $value.type.name eq any(<Int Bool Str FatRat Num>);
}

#| The declarations (.WHICH) a node refers to.
sub mentioned-declarations(Mu $node --> List) {
    my @w;
    my sub go(Mu $n) {
        if $n ~~ RakuAST::Var::Lexical { with resolved($n) { @w.push: .WHICH } }
        $n.visit-children(&go) if $n.^can('visit-children');
    }
    go($node);
    @w.unique.List
}

#| A statement mutating a local container: `@a.push(e)`, `@a.unshift(e)`,
#| `@a.pop`, `@a.shift`, `@a[i] = e` (also op=, ++, --) and `%h{k} = e`.
#| Returns %( target => the variable node, kind, node ) or Nil.
sub container-mutation(Mu $s) {
    return Nil unless $s ~~ RakuAST::Statement::Expression;
    my $d = $s.expression;
    my sub cvar(Mu $v) { $v ~~ RakuAST::Var::Lexical && $v.name.substr(0, 1) eq '@' | '%' }
    if $d ~~ RakuAST::ApplyPostfix && $d.postfix ~~ RakuAST::Call::Method && cvar($d.operand) {
        my $m = $d.postfix.name ~~ Str ?? $d.postfix.name !! $d.postfix.name.canonicalize;
        return %( :target($d.operand), :kind<method>, :method($m), :node($d) ) if $m eq any(<push unshift append prepend pop shift>);
        return Nil;
    }
    my $elem;
    if $d ~~ RakuAST::ApplyPostfix && $d.postfix ~~ RakuAST::Postcircumfix && $d.postfix.^can('assignee') && $d.postfix.assignee.defined {
        return Nil unless cvar($d.operand);
        return %( :target($d.operand), :kind<element>, :elem($d), :node($d), :assignee($d.postfix.assignee) );
    }
    if $d ~~ RakuAST::ApplyInfix && ($d.infix ~~ RakuAST::Assignment || $d.infix ~~ RakuAST::MetaInfix::Assign) { $elem = $d.left }
    elsif ($d ~~ RakuAST::ApplyPostfix && $d.postfix ~~ RakuAST::Postfix && $d.postfix.operator eq any(<++ -->))
       || ($d ~~ RakuAST::ApplyPrefix && $d.prefix ~~ RakuAST::Prefix && $d.prefix.operator eq any(<++ -->)) { $elem = $d.operand }
    return Nil without $elem;
    # $p.a = v / $p.a op= v / $p.a++ on an `is rw` attribute
    if $elem ~~ RakuAST::ApplyPostfix && $elem.postfix ~~ RakuAST::Call::Method && $elem.operand ~~ RakuAST::Var::Lexical
       && $elem.operand.name.starts-with('$') && !$elem.postfix.args.args {
        my $a = $elem.postfix.name ~~ Str ?? $elem.postfix.name !! $elem.postfix.name.canonicalize;
        return %( :target($elem.operand), :kind<attribute>, :attr($a), :$elem, :node($d) );
    }
    return Nil unless $elem ~~ RakuAST::ApplyPostfix && cvar($elem.operand)
        && $elem.postfix ~~ RakuAST::Postcircumfix::ArrayIndex | RakuAST::Postcircumfix::HashIndex | RakuAST::Postcircumfix::LiteralHashIndex;
    %( :target($elem.operand), :kind<element>, :$elem, :node($d) )
}

#| The key of `%h{k}` / `%h<k>` (an AsciiStr).
sub hash-key(Mu $elem, Context $ctx --> Laws::IR::Expr) {
    my $pf = $elem.postfix;
    my $loc = $ctx.loc($elem);
    if $pf ~~ RakuAST::Postcircumfix::LiteralHashIndex {
        my $k = try $pf.index.literal-value;
        $ctx.unsupported($elem, 'hash subscript', 'only a single AsciiStr key is supported') unless $k ~~ Str && Laws::Types::is-ascii-str($k);
        return Laws::IR::Const.new(:value($k), :type(S), :$loc, :provenance($ctx.provenance));
    }
    my @ix = $pf.index.statements;
    $ctx.unsupported($elem, 'hash subscript', 'only a single key is supported (slices are not)') unless @ix == 1 && plain-stmt(@ix[0]);
    my $key = extract-expr(@ix[0].expression, $ctx);
    $ctx.unsupported($elem, 'hash subscript', "the key must be an AsciiStr (got {$key.type})") unless $key.type.same(S);
    $ctx.unsupported($elem, 'hash subscript adverb', 'adverbs (:delete, :exists) are not mutations modelled here') if $pf.colonpairs.list;
    $key
}

#| The new value of a container after a mutation statement.
sub mutated-value(%m, Laws::IR::Expr $cur, Context $ctx --> Laws::IR::Expr) {
    my $n = %m<node>;
    my $loc = $ctx.loc($n);
    my $prov = $ctx.provenance;
    my sub no(Str $why) { $ctx.unsupported($n, 'mutation', $why, :capability('mutable state')) }
    my sub prim(Str $op, $type, *@args) { Laws::IR::Prim.new(:$op, :$type, :@args, :$loc, :provenance($prov)) }
    if %m<kind> eq 'attribute' {
        no("{$cur.type} is not an object of an analysed class") unless is-object($cur.type);
        my $cid = object-class($cur.type);
        my $info = $ctx.class-info{$cid};
        my $at = $info<attrs>.first(*.name eq %m<attr>);
        no("$cid has no public attribute {%m<attr>}") unless $at && $at.public;
        no("\$.{%m<attr>} of $cid is not `is rw`: assigning it dies (X::Assignment::RO)") unless $at.rw;
        my sub get($a) { prim("obj.get:$cid:{$a.name}", $a.type, $cur.clone(:$loc)) }
        my $v = %m<node> ~~ RakuAST::ApplyInfix && %m<node>.infix ~~ RakuAST::Assignment
            ?? extract-expr(%m<node>.right, $ctx) !! assigned-value(%m<node>, get($at), $ctx);
        no("\$.{%m<attr>} must be {$at.type} (got {$v.type})") unless $v.type.same($at.type);
        # the object with this attribute replaced: the type and where
        # checks of the assignment are those of the constructor
        my @args = $info<attrs>.map({ .name eq $at.name ?? $v !! .public ?? get($_) !! .default.clone(:$loc) });
        return prim("obj.new:$cid", $cur.type, |@args);
    }
    if is-hash($cur.type) {
        no('only %h{$k} = value (and op=, ++, --) mutate a hash here; :delete and methods are not modelled') unless %m<kind> eq 'element';
        my $e = $cur.type.params[0];
        my $pf = %m<elem>.postfix;
        no('a hash is subscripted with { } or < >') unless $pf ~~ RakuAST::Postcircumfix::HashIndex | RakuAST::Postcircumfix::LiteralHashIndex;
        my $key = hash-key(%m<elem>, $ctx);
        my $v = %m<assignee>:exists ?? extract-expr(%m<assignee>, $ctx)
            !! %m<node> ~~ RakuAST::ApplyInfix && %m<node>.infix ~~ RakuAST::Assignment ?? extract-expr(%m<node>.right, $ctx)
            !! assigned-value(%m<node>, prim(hash-op('get', $e), $e, $cur.clone(:$loc), $key), $ctx);   # the key must exist
        no("the value must be {$e} (got {$v.type})") unless $v.type.same($e);
        return prim(hash-op('set', $e), $cur.type, $cur.clone(:$loc), $key, $v);
    }
    my $e = $cur.type.params[0];
    my $list = prim(list-op('array-list', $e), ListT($e), $cur.clone(:$loc));
    my sub arr($l) { prim(list-op('to-array', $e), ArrayT($e), $l) }
    no("Array.{%m<method> // 'mutation'} is not the CORE method (the class was modified at run time)")
        if %m<kind> eq 'method' && !core-method-intact('Array', %m<method>);
    if %m<kind> eq 'method' {
        my @args = %m<node>.postfix.args.args;
        given %m<method> {
            when 'pop' | 'shift' {
                no(".$_ takes no arguments here") if @args;
                return arr(prim(list-op($_, $e), ListT($e), $list));
            }
            when 'push' | 'unshift' | 'append' | 'prepend' {
                no(".$_ with exactly one element is supported (several, or a list, would flatten differently for push and append)")
                    unless @args == 1 && @args[0] !~~ RakuAST::ColonPair | RakuAST::FatArrow;
                my $v = extract-expr(@args[0], $ctx);
                no(".$_ of a {$v.type}: the element must be {$e} (append and prepend flatten lists)") unless $v.type.same($e);
                my $one = prim(list-op('cons', $e), ListT($e), $v, prim(list-op('nil', $e), ListT($e)));
                return arr($_ eq 'push' | 'append' ?? prim(list-op('append', $e), ListT($e), $list, $one)
                                                   !! prim(list-op('cons', $e), ListT($e), $v, $list));
            }
        }
    }
    my $pf = %m<elem>.postfix;
    no('an Array is subscripted with [ ]') unless $pf ~~ RakuAST::Postcircumfix::ArrayIndex;
    my @ix = $pf.index.statements;
    no('only a single index is supported (slices are not)') unless @ix == 1 && plain-stmt(@ix[0]);
    my $i = extract-expr(@ix[0].expression, $ctx);
    no("the index must be an Int (got {$i.type})") unless $i.type.same(I);
    my $v = %m<assignee>:exists ?? extract-expr(%m<assignee>, $ctx)
        !! %m<node> ~~ RakuAST::ApplyInfix && %m<node>.infix ~~ RakuAST::Assignment ?? extract-expr(%m<node>.right, $ctx)
        !! assigned-value(%m<node>, prim(list-op('at', $e), $e, $list, $i), $ctx);   # reads the element: it must exist
    no("the value must be {$e} (got {$v.type})") unless $v.type.same($e);
    arr(prim(list-op('store', $e), ListT($e), $list, $i, $v))
}

#| Declarations reassigned by statement-level assignments (keys: .WHICH),
#| including inside the bodies of `for` loops.
sub reassigned-locals(@st --> Hash) {
    my %a;
    for @st -> $s {
        if $s ~~ RakuAST::Statement::For {
            %a{.key} = True for reassigned-locals($s.body.body.statement-list.statements).pairs;
            next;
        }
        if $s ~~ RakuAST::Statement::If | RakuAST::Statement::With | RakuAST::Statement::Unless {
            for conditional-parts($s) -> ($, $blk) {
                %a{.key} = True for reassigned-locals($blk.body.statement-list.statements).pairs;
            }
            next;
        }
        next unless $s ~~ RakuAST::Statement::Expression;
        with assignment-target($s.expression) { with resolved($_) { %a{.WHICH} = True } }
    }
    %a
}

#| The (condition, block) pairs of an if / with / unless statement, in
#| order; the else block has no condition.
sub conditional-parts(Mu $s --> List) {
    return (($s.condition, $s.body),) if $s ~~ RakuAST::Statement::Unless;
    my @p = ($s.condition, $s.then),;
    @p.push: ($_.condition, $_.then) for $s.elsifs;
    @p.push: (Nil, $s.else) if $s.else.defined;
    @p.List
}

#| Every variable reference inside a closure (block, pointy block, or an
#| expression curried by `*`) within $node.
sub closure-references(Mu $node --> List) {
    my @refs;
    my sub vars-in(Mu $n) {
        @refs.push: $n if $n ~~ RakuAST::Var::Lexical;
        $n.visit-children(&vars-in) if $n.^can('visit-children');
    }
    my sub walk(Mu $n) {
        # a for loop runs its block at once, in order: not a closure
        if $n ~~ RakuAST::Statement::For {
            walk($n.source);
            $n.body.body.visit-children(&walk);
            return;
        }
        # nor do the branches of a conditional statement (without a signature)
        if $n ~~ RakuAST::Statement::If | RakuAST::Statement::With | RakuAST::Statement::Unless {
            for conditional-parts($n) -> ($cond, $blk) {
                walk($cond) if $cond.defined;
                if $blk.signature.defined { $blk.visit-children(&vars-in) } else { $blk.body.visit-children(&walk) }
            }
            return;
        }
        if $n ~~ RakuAST::Block | RakuAST::PointyBlock || ($n ~~ RakuAST::Expression && count-whatever($n)) {
            $n.visit-children(&vars-in) if $n.^can('visit-children');
            return;
        }
        $n.visit-children(&walk) if $n.^can('visit-children');
    }
    $node.visit-children(&walk);
    @refs
}

#| Check a return constraint and produce result premises.
sub extract-return(Mu $sub, Context $ctx, Laws::IR::Type $body-type --> List) {
    my $r = $sub.signature.returns;
    return (Nil, ()) unless $r.defined;
    my ($base, $smiley, $resolved);
    given $r {
        when RakuAST::Type::Definedness { ($base, $smiley, $resolved) = $r.base-type.name.canonicalize, ($r.definite ?? 'D' !! 'U'), ctv(resolved($r.base-type)) }
        when RakuAST::Type::Simple { ($base, $smiley, $resolved) = $r.name.canonicalize, '', ctv(resolved($r)) }
        default { $ctx.unsupported($sub, 'return constraint', "unsupported return constraint {$r.^name}") }
    }
    # a defined result of the right type always passes a constraint without :D
    $smiley = 'D' if $smiley eq '';
    $ctx.unsupported($sub, 'return constraint', 'a :U return constraint cannot be met by a defined value') if $smiley eq 'U';
    my $probe = Laws::IR::Var.new(:name('result'), :type($body-type));
    with class-of($resolved, $ctx) -> $cid {
        my $info = $ctx.class-info{$cid};
        $ctx.unsupported($sub, 'return constraint', "class $cid is not in the supported subset: {$info<problem>}") if $info<problem>;
        $ctx.unsupported($sub, 'return constraint', "returns {$body-type} where $base is declared") unless is-object($body-type);
        my $bc = object-class($body-type);
        $ctx.unsupported($sub, 'return constraint', "returns an object of class $bc where $base is declared (dies with X::TypeCheck::Return)")
            unless $bc eq $cid || ($info<kind> eq 'role' && $cid ∈ $ctx.class-info{$bc}<roles>.list);
        return ($body-type, object-premises($bc, $probe).List);
    }
    my %dom = parameter-domain($base, $resolved, $smiley, $probe);
    $ctx.unsupported($sub, 'return constraint', %dom<reason>) if %dom<reason>;
    # `--> Int` (no :D) admits a defined Int; :U would admit only type objects
    if is-maybe(%dom<type>) {
        $ctx.unsupported($sub, 'return constraint', "--> {$base}:U: the routine returns a defined value (dies with X::TypeCheck::Return)")
            if $smiley eq 'U';
        $ctx.unsupported($sub, 'return constraint', "returns {$body-type} where $base is declared (returning a type object is not modelled)")
            unless %dom<type>.params[0].same($body-type);
        return ($body-type, ());
    }
    if $body-type.name eq 'Seq' && %dom<type>.name eq 'List' {
        $ctx.unsupported($sub, 'return constraint', "the routine returns a Seq where $base (a List) is declared: every call would die "
            ~ "with X::TypeCheck::Return; return .List");
    }
    $ctx.unsupported($sub, 'return constraint', "returns {$body-type} where $base is declared (implicit conversions are not modelled)")
        unless %dom<type>.same($body-type);
    # AsciiStr is closed under every Str operation of the foundation (~,
    # substr, Int.Str; literals are checked by the frontend; parameters and
    # results are AsciiStr), so every Str the IR can denote is one: the
    # return constraint holds by construction, with no solver obligation
    return (%dom<type>, ()) if %dom<type>.same(S);
    # likewise every hash operation keeps the keys ascending (hash.set
    # inserts in order, merge is a sequence of sets, t/laws/01 checks it)
    return (%dom<type>, ()) if is-hash(%dom<type>);
    (%dom<type>, %dom<premises>.list)
}

class RoutineSkeleton is export {
    has Str $.identity is required;
    has Str $.name is required;
    has Mu  $.ast is required;
    has Bool $.exported = False;
    has Str $.signature-text = '';
    has Laws::IR::Loc $.loc;
    has Str $.source-text = '';
}

#| Find the routines declared at the top level of a module (or file).
our sub module-routines(Mu $ast, Context $ctx, Str $module --> Array) is export {
    my @out;
    my @stmts = $ast.statements;
    # unit module X; -> the module's body holds the statements
    if @stmts && @stmts[0] ~~ RakuAST::Statement::Expression && @stmts[0].expression ~~ RakuAST::Package {
        my $pkg = @stmts[0].expression;
        @stmts = (|$pkg.body.body.statement-list.statements, |@stmts[1..*]) if $pkg.declarator eq 'module';
    }
    for @stmts -> $s {
        next unless $s ~~ RakuAST::Statement::Expression;
        my $e = $s.expression;
        next unless $e ~~ RakuAST::Sub;
        my $name = $e.name.defined ?? $e.name.canonicalize !! next;
        my $exported = so $e.traits.first({ $_ ~~ RakuAST::Trait::Is && .name.canonicalize eq 'export' });
        my $from = origin-from($e);
        my $sig-from = origin-from($e.signature);
        my $src = $ctx.rewrite.result;
        my $o = try $e.origin;
        my $text = $o ?? $src.substr($o.from, $o.to - $o.from) !! '';
        my $so = try $e.signature.origin;
        my $sigtext = $so ?? $src.substr($so.from, $so.to - $so.from) !! '';
        @out.push: RoutineSkeleton.new(:identity("{$module}::$name"), :$name, :ast($e), :$exported,
            :signature-text($sigtext), :loc($ctx.loc($e)), :source-text($text));
    }
    @out
}

#| Extract one routine into a FunctionDef (or die with UnsupportedError).
our sub extract-routine(RoutineSkeleton $r, Context $ctx0 --> Laws::IR::FunctionDef) is export {
    my $ctx = $ctx0.scope(:provenance("impl:{$r.identity}"), :current($r.identity));
    my $sub = $r.ast;
    $ctx.unsupported($sub, 'multi routine', 'multiple dispatch is not supported yet', :capability('multi-dispatch analysis'))
        if $sub.multiness;
    $ctx.unsupported($sub, 'routine name', 'operator declarations are not analysed', :capability('user-defined operator analysis'))
        if $r.name.contains(':');
    for $sub.traits -> $t {
        $ctx.unsupported($sub, 'routine trait', "trait {$t.DEPARSE} is not supported")
            unless $t ~~ RakuAST::Trait::Is && trait-name($t) eq 'export' && !$t.argument.defined;
    }
    my @params = extract-signature($sub.signature, $ctx);
    my $body = extract-body($sub, $ctx);
    my ($rtype, $rprem) = extract-return($sub, $ctx, $body.type);
    my @callees = dependencies($body).keys.sort;
    my $recursive = so @callees.first($r.identity);
    Laws::IR::FunctionDef.new(:identity($r.identity), :@params, :result($body.type), :result-premises($rprem.list),
        :$body, :$recursive, :@callees, :loc($r.loc), :source-hash(sha($r.source-text)))
}

# ---------------------------------------------------- classes (M7) ----

#| Top-level class and role declarations (file level and unit module body).
our sub module-packages(Mu $ast --> List) is export {
    my @stmts = $ast.statements;
    if @stmts && @stmts[0] ~~ RakuAST::Statement::Expression && @stmts[0].expression ~~ RakuAST::Package
       && @stmts[0].expression.declarator eq 'module' {
        @stmts = (|@stmts[0].expression.body.body.statement-list.statements, |@stmts[1..*]);
    }
    @stmts.grep(RakuAST::Statement::Expression).map(*.expression)
          .grep({ $_ ~~ RakuAST::Package && .declarator eq 'class' | 'role' }).List
}

class MethodSkeleton is export {
    has Str $.identity is required;      #= Mod::C.m  /  Mod::C!m
    has Str $.name is required;
    has Str $.class is required;         #= the concrete class (self)
    has Mu  $.ast is required;
    has Bool $.private = False;
    has Laws::IR::Loc $.loc;
    has Str $.source-text = '';
}

#| Keys under which a class/role declaration is found from type references:
#| a role declaration's type object is its candidate; references resolve to
#| the role group.
our sub type-keys(Mu $c --> List) is export {
    my $v = ctv($c);
    return () unless $v.defined || $v.HOW.defined;
    my @k = $v.WHICH;
    if $v.HOW.^name.contains('ParametricRoleHOW') {
        my $g = try $v.HOW.group($v);
        @k.push: $g.WHICH if $g.HOW.defined;
    }
    @k.List
}

sub trait-name(Mu $t --> Str) { ($t.^can('name') && $t.name.defined) ?? $t.name.canonicalize !! '' }

my constant CONSTRUCTION = set <new bless BUILD TWEAK BUILDALL BUILDPLAN POPULATE CREATE>;

sub node-text(Mu $n, Context $ctx --> Str) {
    my $o = try $n.origin;
    $o ?? $ctx.rewrite.result.substr($o.from, $o.to - $o.from) !! ''
}
sub type-parts(Mu $t) {
    given $t {
        when RakuAST::Type::Definedness { ($t.base-type.name.canonicalize, $t.definite ?? 'D' !! 'U', ctv(resolved($t.base-type))) }
        when RakuAST::Type::Simple | RakuAST::Type::Setting { ($t.name.canonicalize, '', ctv(resolved($t))) }
        default { Nil }
    }
}

#| The IR type a method's declared return type denotes (before the body is seen).
sub declared-type(Mu $sig, Context $ctx --> Laws::IR::Type) {
    my $r = $sig.returns // return Laws::IR::Type;
    my ($base, $smiley, $res) = type-parts($r) // return Laws::IR::Type;
    with class-of($res, $ctx) -> $cid {
        return $ctx.class-info{$cid}<kind> eq 'class' ?? ObjT($cid) !! Laws::IR::Type;
    }
    my %dom = parameter-domain($base, $res, $smiley || 'D', Laws::IR::Var.new(:name('r'), :type(I)));
    %dom<reason> ?? Laws::IR::Type !! %dom<type>
}

#| Analyse the module's own classes and roles (Milestone 7 subset): fills
#| $ctx.classes / $ctx.class-info, registers each supported class's
#| semantics, and returns the methods to extract (one per concrete class:
#| role methods are analysed with self of the composing class).
our sub analyse-classes(@nodes, Context $ctx, Str $module --> List) is export {
    my %node-of;
    for @nodes -> $c {
        my $id = "{$module}::{$c.name.canonicalize}";
        $ctx.classes{$_} = $id for type-keys($c);
        %node-of{$id} = $c;
    }
    my @skeletons;
    # roles first: classes compose them
    for @nodes.sort({ .declarator eq 'role' ?? 0 !! 1 }) -> $c {
        my $id = "{$module}::{$c.name.canonicalize}";
        my %info = :$id, :kind($c.declarator), :name($c.name.canonicalize), :attrs([]), :methods({}), :private({}),
                   :roles([]), :exported(False), :decls({}), :problem(Str), :loc($ctx.loc($c)), :header(class-header($c, $ctx));
        $ctx.class-info{$id} = %info;
        my sub problem(Str $p) { %info<problem> //= $p }
        for $c.traits -> $t {
            if $t ~~ RakuAST::Trait::Is && trait-name($t) eq 'export' && !$t.argument.defined { %info<exported> = True; next }
            if $t ~~ RakuAST::Trait::Does && $c.declarator eq 'class' {
                my $rid = class-of(ctv(resolved($t.type)), $ctx);
                if $rid && $ctx.class-info{$rid}<kind> eq 'role' {
                    problem("it does role $rid, which is not supported: {$ctx.class-info{$rid}<problem>}") if $ctx.class-info{$rid}<problem>;
                    %info<roles>.push: $rid;
                } else { problem("it does {$t.type.DEPARSE}, which is not a role analysed in this module") }
                next;
            }
            if $t ~~ RakuAST::Trait::Is && trait-name($t) eq 'rw' { %info<rw> = True; next }   # all public attributes are rw
            if $t ~~ RakuAST::Trait::Is { problem("trait {$t.DEPARSE}: class inheritance is not supported (a parent's methods and construction would have to be analysed)"); next }
            problem("trait {$t.DEPARSE} is not supported");
        }
        if $c.declarator eq 'role' && (try $c.signature) && $c.signature.parameters {
            problem('parametric roles are not supported');
        }
        my @attr-nodes;
        for $c.body.body.statement-list.statements -> $st {
            next unless $st ~~ RakuAST::Statement::Expression;    # (compiler-generated statements)
            my $e = $st.expression;
            next if $e.^name eq 'RakuAST::Role::ResolveInstantiations' | 'RakuAST::Nqp';
            if $e.^name eq 'RakuAST::Submethod' { problem("submethod {$e.name.canonicalize} customizes construction or is not inherited; not supported"); next }
            if $e ~~ RakuAST::Method {
                my $mn = $e.name.canonicalize;
                problem("method $mn customizes construction (only the default constructor is modelled)") if $mn ∈ CONSTRUCTION;
                my $stub = $e.body.statement-list.statements.elems == 1
                        && $e.body.statement-list.statements[0] ~~ RakuAST::Statement::Expression
                        && $e.body.statement-list.statements[0].expression ~~ RakuAST::Stub;
                %info<decls>{($e.private ?? '!' !! '') ~ $mn} = %( :node($e), :$stub, :from($id) );
                next;
            }
            if $e ~~ RakuAST::VarDeclaration::Simple && $e.scope eq 'has' {
                if $c.declarator eq 'role' { problem('roles with attributes are not supported'); next }
                @attr-nodes.push: $e; next;
            }
            problem("{$e.^name.subst('RakuAST::', '')} in a {$c.declarator} body is not supported");
        }
        # attributes
        for @attr-nodes -> $a {
            my $at = try {
                CATCH { when UnsupportedError { problem("attribute {$a.name}: {.reason}"); Nil } }
                analyse-attribute($a, $ctx, $id)
            };
            %info<attrs>.push: $at if $at;
        }
        %info<attrs> = %info<attrs>.map({ .public && !.rw ?? .clone(:rw) !! $_ }).Array if %info<rw>;
        next if %info<problem> || $c.declarator eq 'role';
        # method table of the concrete class: accessors, role methods, own methods
        for %info<attrs>.grep(*.public) -> $at { %info<methods>{$at.name} = %( :accessor($at.name), :result($at.type) ) }
        my %decls;
        for %info<roles>.list -> $rid {
            for $ctx.class-info{$rid}<decls>.kv -> $k, %d {
                next if %d<stub>;
                if (%decls{$k}:exists) && !(%info<decls>{$k}:exists) {
                    problem("roles {%decls{$k}<from>} and $rid both provide method $k (Raku requires the class to resolve the conflict)");
                }
                %decls{$k} = %d;
            }
        }
        %decls{.key} = .value for %info<decls>.pairs;    # the class's own methods win
        for %decls.kv -> $k, %d {
            my $private = $k.starts-with('!');
            my $mn = $private ?? $k.substr(1) !! $k;
            if %d<stub> { problem("method $mn is a stub (...)"); next }
            my $mid = $private ?? "{$id}!$mn" !! "{$id}.$mn";
            my $rt = declared-type(%d<node>.signature, $ctx);
            my %entry = :id($mid), :result($rt // Laws::IR::IntT);
            %entry<problem> = "methods must declare a supported return type (--> Int:D, Bool:D, IntList, or an analysed class)" unless $rt.defined;
            %entry<problem> = 'multi methods are not supported' if %d<node>.multiness;
            ($private ?? %info<private> !! %info<methods>){$mn} = %entry;
            @skeletons.push: MethodSkeleton.new(:identity($mid), :name($mn), :class($id), :ast(%d<node>), :$private,
                :loc($ctx.loc(%d<node>)), :source-text(node-text(%d<node>, $ctx) ~ "\n" ~ class-header(%node-of{$id}, $ctx)))
                unless %entry<problem>;
        }
        next if %info<problem>;
        register-class(Laws::IR::ClassDef.new(:identity($id), :name(%info<name>), :attributes(%info<attrs>.list),
            :roles(%info<roles>.list), :methods(%info<methods>.map({ .key => (.value<id> // "accessor:{.key}") }).Hash),
            :exported(%info<exported>), :loc(%info<loc>)));
    }
    @skeletons.grep({ !$ctx.class-info{.class}<problem> }).List
}

#| The text that determines a class's object model (its attribute
#| declarations and composed roles), for change detection.
sub class-header(Mu $c, Context $ctx --> Str) {
    my @parts = $c.traits.map(*.DEPARSE);
    for $c.body.body.statement-list.statements -> $st {
        next unless $st ~~ RakuAST::Statement::Expression;
        @parts.push: node-text($st.expression, $ctx) if $st.expression ~~ RakuAST::VarDeclaration::Simple;
    }
    @parts.join("\n")
}

our sub class-digest(Str $id, Context $ctx --> Str) is export { sha($ctx.class-info{$id}<header> // '') }

sub analyse-attribute(Mu $a, Context $ctx, Str $cid --> Laws::IR::AttrDef) {
    my $name = $a.name;
    $ctx.unsupported($a, 'attribute', "$name: only scalar (\$) attributes are supported") unless $name.starts-with('$');
    my $twigil = $a.twigil;
    $ctx.unsupported($a, 'attribute', "$name: unsupported twigil") unless $twigil eq '.' | '!';
    my $bare = $name.substr(2);
    my $required = False;
    my $rw = False;
    for $a.traits -> $t {
        next if $t.^name eq 'RakuAST::Trait::WillBuild';     # compiler-generated for a default
        if $t ~~ RakuAST::Trait::Is && trait-name($t) eq 'required' && !$t.argument.defined { $required = True; next }
        if $t ~~ RakuAST::Trait::Is && trait-name($t) eq 'rw' && !$t.argument.defined {
            $ctx.unsupported($a, 'attribute trait', "$name: is rw on a private attribute is not supported") unless $twigil eq '.';
            $rw = True;
            next;
        }
        $ctx.unsupported($a, 'attribute trait', "{$t.DEPARSE}: " ~ ($t ~~ RakuAST::Trait::Is && trait-name($t) eq 'rw'
            ?? 'mutable attributes are not supported (objects must be immutable)' !! 'not supported'));
    }
    my $tn = $a.type;
    $ctx.unsupported($a, 'attribute', "$name: a type constraint is required") unless $tn.defined;
    $tn = $a.original-type if $tn ~~ RakuAST::Type::Subset && (try $a.original-type).defined;
    my ($base, $smiley, $res) = type-parts($tn) // $ctx.unsupported($a, 'attribute type', "$name: unsupported type form {$tn.^name}");
    $ctx.unsupported($a, 'attribute type', "$name: attributes holding objects are not supported (a subclass instance could be stored in them)",
        :capability('object-valued attributes')) if class-of($res, $ctx);
    my $it = Laws::IR::Var.new(:name($bare), :type(I));
    my %dom = parameter-domain($base, $res, $smiley, $it);
    $ctx.unsupported($a, 'attribute type', "$name: {%dom<reason>}") if %dom<reason>;
    $ctx.unsupported($a, 'attribute type', "$name: {$base}:{$smiley || '_'} admits a type object; use {$base}:D")
        if $smiley ne 'D' && !is-collection(%dom<type>);
    $it = Laws::IR::Var.new(:name($bare), :type(%dom<type>));
    my @premises = %dom<premises>.map({ substitute($_, %($bare => $it)) });
    @premises.push: where-premise($_, $it, $ctx.scope) for where-clauses($a.where);
    my $default;
    with $a.initializer -> $init {
        $ctx.unsupported($a, 'attribute default', "$name: only = defaults are supported") unless $init ~~ RakuAST::Initializer::Assign;
        $default = try extract-expr($init.expression, $ctx.scope);
        $ctx.unsupported($a, 'attribute default', "$name: the default must be a closed expression (no self, other attributes or variables)")
            without $default;
        $ctx.unsupported($a, 'attribute default', "$name: the default is {$default.type}, not {%dom<type>}") unless $default.type.same(%dom<type>);
    }
    if $twigil eq '!' {
        $ctx.unsupported($a, 'attribute', "$name: a private attribute needs a default (the default constructor never sets it)") without $default;
        # never set by the default constructor, never assigned: always its default
        @premises.push: p-holds(ir-eq($it, $default));
    }
    $ctx.unsupported($a, 'attribute', "$name needs `is required` or a default") unless $required || $default.defined;
    Laws::IR::AttrDef.new(:name($bare), :type(%dom<type>), :$it, :@premises, :$required, :$rw, :default($required ?? Laws::IR::Expr !! $default),
        :public($twigil eq '.'), :raku-type($base ~ ($smiley ?? ":$smiley" !! '')), :loc($ctx.loc($a)))
}

#| Extract one method into a FunctionDef with an explicit self parameter.
our sub extract-method(MethodSkeleton $m, Context $ctx0 --> Laws::IR::FunctionDef) is export {
    my $cls = $m.class;
    my $self = Laws::IR::Var.new(:name('self'), :type(ObjT($cls)), :loc($m.loc));
    my $ctx = $ctx0.scope(:provenance("impl:{$m.identity}"), :current($m.identity)).clone(:self-var($self), :self-class($cls));
    my $node = $m.ast;
    $ctx.unsupported($node, 'method trait', "{$node.traits.map(*.DEPARSE).join(' ')} is not supported") if $node.traits;
    my @params = extract-signature($node.signature, $ctx);
    my $body = extract-body($node, $ctx);
    my ($rtype, $rprem) = extract-return($node, $ctx, $body.type);
    $ctx.unsupported($node, 'return constraint', "the method's return type must be declared") without $rtype;
    my $selfp = Laws::IR::Param.new(:var($self), :raku-type("$cls (exactly)"), :premises(object-premises($cls, $self).list), :loc($m.loc));
    my @callees = dependencies($body).keys.sort;
    Laws::IR::FunctionDef.new(:identity($m.identity), :params($selfp, |@params), :result($body.type), :result-premises($rprem.list),
        :$body, :recursive(so @callees.first($m.identity)), :@callees, :loc($m.loc), :source-hash(sha($m.source-text)))
}

#| Content hash used for change detection.
our sub sha(Str $s --> Str) is export { sha256-hex($s) }
