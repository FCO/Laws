#| Lowering of Laws IR to typed SMT-LIB terms.  Purely structural: every
#| primitive's meaning comes from Laws::Semantics.  Calls to non-recursive
#| definitions must have been unfolded before lowering; calls to admissible
#| recursive definitions become uninterpreted function applications.
use Laws::IR;
use Laws::Semantics;
use SMT::LIB;
use Digest::SHA256::Native;
unit module Laws::Lower;

class LowerError is Exception {
    has Str $.detail is required;
    method message() { "lowering: $!detail" }
}

our sub sort-of(Laws::IR::Type $t --> SMT::LIB::Sort) is export {
    my $s = try smt-sort($t);
    $s // die LowerError.new(:detail("no SMT sort for IR type $t"))
}

our sub smt-var-name(Str $n --> Str) is export { '$' ~ $n }
our sub smt-fun-name(Str $identity --> Str) is export { 'fn:' ~ $identity }

class Lowering is export {
    has %.functions;   #= identity => SMT::LIB::FunSig (uninterpreted recursive definitions)
    has %.defs;        #= identity => Laws::IR::FunctionDef
    has %.lambda-defs; #= name => %( sig => FunSig, def => DefineFun ) (defunctionalized lambdas)
    has @!lambda-order;

    #| Defunctionalize the lambda of a map / grep / reduce / fold application:
    #| one define-fun-rec per distinct lambda, with the lambda's captured
    #| variables as leading parameters.
    method !higher-order(Laws::IR::Prim $p) {
        my ($kind, @tys) = $p.op.substr(5).split(':');
        my $lam = $p.args[0];
        die LowerError.new(:detail("{$p.op} needs a lambda argument")) unless $lam ~~ Laws::IR::Lambda;
        my @caps = free-vars($lam).keys.sort.map(-> $n { self!var-type($lam.body, $n) => $n });
        my $e = $p.args[1].type.params[0];
        my $LS = sort-of(ListT($e));
        # alpha-equivalent lambdas, and lambdas that differ only in their
        # captured variables (passed as leading parameters), denote the same
        # function: key on the canonical form of the closed lambda
        my $closed = Laws::IR::Lambda.new(:params(|@caps.map({ Laws::IR::Var.new(:name(.value), :type(.key)) }), |$lam.params),
            :body($lam.body), :type($lam.type));
        my $key = "$kind {$p.op} {canonical($closed).Str}";
        my $name = "$kind." ~ sha256-hex($key).substr(0, 12);
        my @cap-params = @caps.map({ smt-var-name(.value) => sort-of(.key) });
        my @cap-terms = @caps.map({ SMT::LIB::Var.new(:name(smt-var-name(.value)), :sort(sort-of(.key))) });
        my $acc-sort = $kind eq 'reduce' ?? sort-of($e) !! sort-of($p.type);
        my $result-sort = $kind eq 'reduce' ?? sort-of($e) !! sort-of($p.type);
        my @params = |@cap-params, |($kind eq 'reduce' || $kind eq 'fold' ?? ('acc' => $acc-sort,) !! ()), 'a' => $LS;
        my $sig = SMT::LIB::FunSig.new(:$name, :args(@params.map(*.value)), :result($result-sort));
        unless %!lambda-defs{$name}:exists {
            %!lambda-defs{$name} = %( :$sig, def => Nil );   # reserve (recursion through itself)
            my $a = SMT::LIB::Var.new(:name<a>, :sort($LS));
            my $hd = smt-hd($e, $a);
            my $tl = smt-tl($e, $a);
            my $body;
            given $kind {
                when 'map' {
                    my $r = $p.type.params[0];
                    my $f = SMT::LIB::Let.new(:bindings([smt-var-name($lam.params[0].name) => $hd]), :body(self.expr($lam.body)), :sort(sort-of($r)));
                    $body = smt-app('ite', smt-app('=', $a, smt-nil($e)), smt-nil($r),
                        smt-cons($r, $f, smt-call($sig, |@cap-terms, $tl)));
                }
                when 'grep' {
                    my $keep = SMT::LIB::Let.new(:bindings([smt-var-name($lam.params[0].name) => $hd]), :body(self.expr($lam.body)), :sort(SMT::LIB::BoolSort));
                    my $rest = smt-call($sig, |@cap-terms, $tl);
                    $body = smt-app('ite', smt-app('=', $a, smt-nil($e)), smt-nil($e),
                        smt-app('ite', $keep, smt-cons($e, $hd, $rest), $rest));
                }
                when 'reduce' {
                    my $acc = SMT::LIB::Var.new(:name<acc>, :sort(sort-of($e)));
                    my $f = SMT::LIB::Let.new(:bindings([smt-var-name($lam.params[0].name) => $acc, smt-var-name($lam.params[1].name) => $hd]),
                        :body(self.expr($lam.body)), :sort(sort-of($e)));
                    $body = smt-app('ite', smt-app('=', $a, smt-nil($e)), $acc, smt-call($sig, |@cap-terms, $f, $tl));
                }
                when 'fold' {
                    my $acc = SMT::LIB::Var.new(:name<acc>, :sort($acc-sort));
                    my $f = SMT::LIB::Let.new(:bindings([smt-var-name($lam.params[0].name) => $acc, smt-var-name($lam.params[1].name) => $hd]),
                        :body(self.expr($lam.body)), :sort($acc-sort));
                    $body = smt-app('ite', smt-app('=', $a, smt-nil($e)), $acc, smt-call($sig, |@cap-terms, $f, $tl));
                }
                default { die LowerError.new(:detail("unknown higher-order primitive {$p.op}")) }
            }
            %!lambda-defs{$name} = %( :$sig, def => SMT::LIB::DefineFun.new(:$name, :@params, :result($result-sort), :$body, :recursive) );
            @!lambda-order.push: $name;
        }
        my $xs = self.expr($p.args[1]);
        $kind eq 'reduce' ?? smt-call($sig, |@cap-terms, smt-hd($e, $xs), smt-tl($e, $xs))
            !! $kind eq 'fold' ?? smt-call($sig, |@cap-terms, self.expr($p.args[2]), $xs)
            !! smt-call($sig, |@cap-terms, $xs)
    }
    method !var-type($n, Str $name) {
        my $t;
        walk($n, -> $x { $t //= $x.type if $x ~~ Laws::IR::Var && $x.name eq $name });
        $t // die LowerError.new(:detail("captured variable \$$name has no type"))
    }

    #| Commands that must precede the declarations: datatypes.
    method datatypes(@terms, :@sorts --> List) {
        my $syms = self!symbols(@terms) ∪ set(@sorts.map(*.name));
        smt-preamble($syms).grep(SMT::LIB::DeclareDatatype).List
    }
    #| Recursive function definitions (foundation and defunctionalized
    #| lambdas) used by the terms, dependencies first.
    method recursive-definitions(@terms --> List) {
        my $syms = self!symbols(@terms);
        my @found = smt-preamble($syms).grep({ $_ !~~ SMT::LIB::DeclareDatatype });
        my %done; my @out;
        my sub visit(Str $name) {
            return if %done{$name}++;
            my $d = %!lambda-defs{$name}<def>;
            for smt-symbols($d.body).keys.sort -> $s {
                visit($s) if (%!lambda-defs{$s}:exists) && $s ne $name;
            }
            @out.push: $d;
        }
        visit($_) for @!lambda-order.grep({ $syms{$_} });
        # foundation functions used inside lambda bodies
        my $inner = [∪] set(), |@out.map({ smt-symbols(.body) });
        my @found2 = smt-preamble($syms ∪ $inner).grep({ $_ !~~ SMT::LIB::DeclareDatatype });
        (|@found2, |@out).List
    }
    method !symbols(@terms --> Set) {
        my $s = [∪] set(), |@terms.map({ smt-symbols($_) });
        # symbols used by the lambda definitions themselves
        for @!lambda-order.grep({ $s{$_} }) -> $n { $s ∪= smt-symbols(%!lambda-defs{$n}<def>.body) }
        $s
    }

    method !expand(SMT::LIB::Term $t, %let) {
        given $t {
            when SMT::LIB::Var { %let{$t.name} // $t }
            when SMT::LIB::App { $t.args ?? $t.clone(:args($t.args.map({ self!expand($_, %let) }).Array)) !! $t }
            when SMT::LIB::Let { self.decode-term($t, %let) }
            default { $t }
        }
    }
    method decode-term(SMT::LIB::Let $t, %let) {
        my %inner = %let;
        %inner{.key} = self!expand(.value, %let) for $t.bindings;
        self!expand($t.body, %inner)
    }

    #| A Raku value for an SMT model value of the given IR type.
    method decode(SMT::LIB::Term $t0, Laws::IR::Type $type, %let = {}) {
        my $t = $t0;
        # solvers may share subterms of a large value with let
        while $t ~~ SMT::LIB::Let {
            my %inner = %let;
            %inner{.key} = self!expand(.value, %let) for $t.bindings;
            %let = %inner;
            $t = $t.body;
        }
        $t = self!expand($t, %let) if %let;
        given $type.name {
            when 'Int' | 'Bool' { literal-to-raku($t) }
            when 'FatRat' { my $v = literal-to-raku($t); $v ~~ Real ?? $v.FatRat !! Nil }
            when 'Num' { my $v = literal-to-raku($t); $v ~~ Num ?? $v !! Nil }
            when 'Str' { my $v = literal-to-raku($t); $v ~~ Str ?? $v !! Nil }
            when 'Hash' {
                my $e = $type.params[0];
                my $n = "Hash.{$e.name}";
                my %out;
                my $x = $t;
                loop {
                    if $x ~~ SMT::LIB::Var && $x.name eq "$n.nil" { last }
                    if $x ~~ SMT::LIB::App && $x.op eq "$n.nil" && !$x.args { last }
                    return Nil unless $x ~~ SMT::LIB::App && $x.op eq "$n.cons" && $x.args == 3;
                    my $k = self.decode($x.args[0], Laws::IR::StrT);
                    my $v = self.decode($x.args[1], $e);
                    return Nil unless $k.defined && $v.defined;
                    # a model with a repeated key is not canonical: not a hash value
                    return Nil if %out{$k}:exists;
                    %out{$k} = $v;
                    $x = $x.args[2];
                }
                %out
            }
            when 'Maybe' {
                my $e = $type.params[0];
                my $n = "Maybe.{$e.name}";
                return TypeObject.new(:type($e.name)) if ($t ~~ SMT::LIB::Var && $t.name eq "$n.undef")
                                                     || ($t ~~ SMT::LIB::App && $t.op eq "$n.undef" && !$t.args);
                return Nil unless $t ~~ SMT::LIB::App && $t.op eq "$n.some" && $t.args == 1;
                self.decode($t.args[0], $e)
            }
            when 'List' | 'Seq' | 'Array' {
                my $e = $type.params[0];
                my @out;
                my $x = $t;
                loop {
                    if $x ~~ SMT::LIB::Var && $x.name eq "List.{$e.name}.nil" { last }
                    if $x ~~ SMT::LIB::App && $x.op eq "List.{$e.name}.nil" && !$x.args { last }
                    return Nil unless $x ~~ SMT::LIB::App && $x.op eq "List.{$e.name}.cons" && $x.args == 2;
                    my $v = self.decode($x.args[0], $e);
                    return Nil without $v;
                    @out.push: $v;
                    $x = $x.args[1];
                }
                $type.name eq 'Array' ?? @out.Array !! @out.List
            }
            when .starts-with('Obj[') {
                my $id = object-class($type);
                my $c = %Laws::Semantics::CLASSES{$id} // return Nil;
                my $sn = obj-sort-name($id);
                my @attrs = $c<attrs>.list;
                return ObjVal.new(:class($id), :names(()), :fields({})) if !@attrs && ($t ~~ SMT::LIB::Var && $t.name eq "$sn.new"
                    || $t ~~ SMT::LIB::App && $t.op eq "$sn.new" && !$t.args);
                return Nil unless $t ~~ SMT::LIB::App && $t.op eq "$sn.new" && $t.args == @attrs;
                my %fields;
                for @attrs.kv -> $i, $at {
                    my $v = self.decode($t.args[$i], $at.type);
                    return Nil without $v;
                    %fields{$at.name} = $v;
                }
                ObjVal.new(:class($id), :names(@attrs.map(*.name)), :%fields)
            }
            default { Nil }
        }
    }

    method fun(Str $id --> SMT::LIB::FunSig) {
        %!functions{$id} //= do {
            my $d = %!defs{$id} // die LowerError.new(:detail("unknown definition $id"));
            SMT::LIB::FunSig.new(:name(smt-fun-name($id)), :args($d.params.map({ sort-of(.type) })), :result(sort-of($d.result)))
        }
    }

    method expr(Laws::IR::Expr $e) {
        given $e {
            when Laws::IR::Const {
                $e.value ~~ Bool ?? SMT::LIB::BoolLit.new(:value($e.value))
                    !! $e.value ~~ Num ?? SMT::LIB::FPLit.new(:value($e.value))
                    !! $e.value ~~ Str ?? SMT::LIB::StrLit.new(:value($e.value))
                    !! SMT::LIB::IntLit.new(:value($e.value.Int))
            }
            when Laws::IR::Var  { SMT::LIB::Var.new(:name(smt-var-name($e.name)), :sort(sort-of($e.type))) }
            when Laws::IR::Prim {
                return self!higher-order($e) if %Laws::Semantics::PRIMITIVES{$e.op} && %Laws::Semantics::PRIMITIVES{$e.op}.lambda;
                lower-prim($e.op, $e.args.map({ self.expr($_) }).list)
            }
            when Laws::IR::Lambda { die LowerError.new(:detail("a lambda can only be lowered as the argument of map/grep/reduce/fold")) }
            when Laws::IR::If   { smt-app('ite', self.expr($e.cond), self.expr($e.then), self.expr($e.else)) }
            when Laws::IR::Let  {
                SMT::LIB::Let.new(:bindings(smt-var-name($e.var.name) => self.expr($e.value)), :body(self.expr($e.body)),
                    :sort(sort-of($e.type)))
            }
            when Laws::IR::Call {
                my $d = %!defs{$e.fn} // die LowerError.new(:detail("call to unknown definition {$e.fn}"));
                die LowerError.new(:detail("non-recursive definition {$e.fn} must be unfolded before lowering")) unless $d.recursive;
                smt-call(self.fun($e.fn), |$e.args.map({ self.expr($_) }))
            }
            default { die LowerError.new(:detail("cannot lower {$e.^name}")) }
        }
    }

    method prop(Laws::IR::Prop $p) {
        given $p {
            when Laws::IR::PTrue   { SMT::LIB::BoolLit.new(:value(True)) }
            when Laws::IR::PFalse  { SMT::LIB::BoolLit.new(:value(False)) }
            when Laws::IR::Holds   { self.expr($p.expr) }
            when Laws::IR::And     { $p.props == 1 ?? self.prop($p.props[0]) !! smt-app('and', |$p.props.map({ self.prop($_) })) }
            when Laws::IR::Or      { $p.props == 1 ?? self.prop($p.props[0]) !! smt-app('or', |$p.props.map({ self.prop($_) })) }
            when Laws::IR::Not     { smt-app('not', self.prop($p.prop)) }
            when Laws::IR::Implies { smt-app('=>', self.prop($p.left), self.prop($p.right)) }
            when Laws::IR::ForAll  { smt-forall(self!bindings($p.vars), self.prop($p.body)) }
            when Laws::IR::Exists  { smt-exists(self!bindings($p.vars), self.prop($p.body)) }
            default { die LowerError.new(:detail("cannot lower {$p.^name}")) }
        }
    }

    method !bindings(@vars) { @vars.map({ smt-var-name(.name) => sort-of(.type) }).list }
}
