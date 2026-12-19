# Q: how do list constructs resolve (so the frontend can check CORE identity),
#    and edge cases of slices / WhateverCode reduce.
use experimental :rakuast;
my $ast = q:to/END/.AST;
sub f($xs, $k) {
    $xs[$k];
    $xs[1..*];
    ($k, |$xs);
    ($k,);
    [+] $xs;
    $xs.map(* * 2);
    $xs.reduce(* + *);
    $xs.grep({ $_ > 1 });
}
END
my $sub = $ast.statements[0].expression;
for $sub.body.statement-list.statements.map(*.expression) -> $e {
    my @info;
    given $e {
        when RakuAST::ApplyPostfix {
            my $pf = $e.postfix;
            @info.push: "postfix {$pf.^name}";
            @info.push: "resolution: {(try $pf.resolution.compile-time-value.name) // 'none'}" if $pf.^can('resolution');
            if $pf ~~ RakuAST::Call::Method {
                for $pf.args.args -> $a {
                    @info.push: "arg {$a.^name}";
                    @info.push: "  sig params: {$a.signature.parameters.map(*.target.name)}" if $a ~~ RakuAST::PointyBlock;
                    @info.push: "  block placeholder/topic" if $a ~~ RakuAST::Block && $a !~~ RakuAST::PointyBlock;
                }
            }
        }
        when RakuAST::Circumfix::Parentheses {
            my $x = $e.semilist.statements[0].expression;
            @info.push: "list {$x.^name} operands={$x.operands.elems}";
            @info.push: "comma resolution: {(try $x.infix.resolution.compile-time-value.name) // 'none'}";
            for $x.operands.grep(RakuAST::ApplyPrefix) -> $p {
                @info.push: "slip resolution: {(try $p.prefix.resolution.compile-time-value.name) // 'none'}";
            }
        }
        when RakuAST::Term::Reduce {
            @info.push: "reduce infix {$e.infix.operator} resolution: {(try $e.infix.resolution.compile-time-value.name) // 'none'}";
        }
    }
    say "{$e.DEPARSE}: ", @info.join('; ');
}
sub attempt(&c) { my $r = c(); CATCH { default { return "dies: {.^name}: {.message.lines[0]}" } }; $r.raku }
say 'reduce(* + *) on 1 elem -> ', attempt({ (7,).reduce(* + *) });
say 'reduce(* + *) on 3      -> ', attempt({ (1,2,3).reduce(* - *) });
say '[0..*]                  -> ', attempt({ (1,2,3)[0..*] });
say '[3..*]                  -> ', attempt({ (1,2,3)[3..*] });
say '[-1..*]                 -> ', attempt({ my $k = -1; (1,2,3)[$k..*] });
say '[$k] negative           -> ', attempt({ my $k = -1; (1,2,3)[$k] });
say '[$k] past end           -> ', attempt({ my $k = 9; (1,2,3)[$k] });
say 'Nil + 1 (past end used) -> ', attempt({ my $k = 9; (1,2,3)[$k] + 1 });
say 'grep block truthy       -> ', attempt({ (1,2,3).grep({ $_ > 1 }).List });
