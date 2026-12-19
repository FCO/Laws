#| Structural parsing of .rakulaw / .rakuproof files and their desugaring
#| into ordinary Raku that the RakuAST frontend can parse and resolve.
#|
#| Only the verification-specific outer syntax is handled here (unit
#| declarations, law/lemma/proof declarators, quantifiers, proof steps).
#| Signatures and propositions stay Raku and are parsed by the compiler,
#| after the non-executing pre-screen.
use Laws::IR;
use Laws::Diagnostic;
use Laws::Frontend::Lexer;
unit module Laws::Frontend::Source;

#| Source text with an edit list; maps generated offsets back to original
#| line/column positions.
class Rewrite is export {
    has Str $.src is required;
    has Str $.file = '<source>';
    has @!edits;       # [from, to, text] in original offsets, non-overlapping
    has @!appended;    # text appended at the end (stubs)
    has Str $!result;
    has @!map;         # [gen-start, orig-start, gen-len, orig-len, is-edit]

    method replace(Int $from, Int $to, Str $text) {
        @!edits.push: [$from, $to, $text];
        $!result = Str;
    }
    method insert(Int $at, Str $text) { self.replace($at, $at, $text) }
    method blank(Int $from, Int $to) {
        # keep newlines so line numbers are preserved
        self.replace($from, $to, $!src.substr($from, $to - $from).subst(/\N/, ' ', :g));
    }
    method append(Str $text) { @!appended.push($text); $!result = Str }

    method result(--> Str) {
        return $!result if $!result.defined;
        my @e = @!edits.sort({ $^a[0] <=> $^b[0] || $^a[1] <=> $^b[1] });
        my $out = '';
        my $pos = 0;
        @!map = ();
        for @e -> [$from, $to, $text] {
            die "overlapping edits at $from" if $from < $pos;
            if $from > $pos {
                @!map.push: [$out.chars, $pos, $from - $pos, $from - $pos, False];
                $out ~= $!src.substr($pos, $from - $pos);
            }
            @!map.push: [$out.chars, $from, $text.chars, $to - $from, True];
            $out ~= $text;
            $pos = $to;
        }
        if $pos < $!src.chars {
            @!map.push: [$out.chars, $pos, $!src.chars - $pos, $!src.chars - $pos, False];
            $out ~= $!src.substr($pos);
        }
        my $app-start = $out.chars;
        $out ~= "\n" ~ @!appended.join("\n") ~ "\n" if @!appended;
        @!map.push: [$app-start, $!src.chars, $out.chars - $app-start, 0, True];
        $!result = $out;
    }

    #| Original offset for a generated offset.
    method original-offset(Int $g --> Int) {
        self.result;
        for @!map -> [$gs, $os, $gl, $ol, $edit] {
            next unless $gs <= $g < $gs + $gl || ($gl == 0 && $g == $gs);
            return $edit ?? $os !! $os + ($g - $gs);
        }
        $!src.chars
    }
    #| True if a generated offset lies in text inserted by an edit (stubs).
    method in-edit(Int $g --> Bool) {
        self.result;
        for @!map -> [$gs, $os, $gl, $ol, $edit] {
            return $edit if $gs <= $g < $gs + $gl;
        }
        False
    }
    #| True if a generated offset lies in appended (synthetic) text.
    method is-synthetic(Int $g --> Bool) {
        self.result;
        my $last = @!map[*-1];
        $g >= $last[0]
    }

    method loc-of-original(Int $o --> Laws::IR::Loc) {
        my $prefix = $!src.substr(0, $o min $!src.chars);
        my $line = $prefix.comb("\n").elems + 1;
        my $nl = $prefix.rindex("\n");
        my $col = $nl.defined ?? $o - $nl !! $o + 1;
        Laws::IR::Loc.new(:$!file, :$line, :column($col))
    }
    method loc(Int $generated --> Laws::IR::Loc) { self.loc-of-original(self.original-offset($generated)) }
}

sub loc-of(Laws::Frontend::Lexer::Token $t, Str $file --> Laws::IR::Loc) { Laws::IR::Loc.new(:$file, :line($t.line), :column($t.column)) }

sub ferr(Str $detail, Laws::Frontend::Lexer::Token $t?, Str :$file = '<source>', Str :$code = 'parse-error') {
    die FrontendError.new(:$detail, :$code, :loc($t ?? loc-of($t, $file) !! Laws::IR::Loc.new(:$file)));
}

#| Significant tokens (no whitespace/comments/pod).
sub sig-tokens(@t) { @t.grep({ .kind ne 'ws' && .kind ne 'comment' && .kind ne 'pod' }).Array }

#| A law or lemma declaration as written.
class Decl is export {
    has Str $.kind is required;          #= law lemma
    has Str $.name is required;
    has Str $.signature is required;     #= text between the parentheses
    has Bool $.exported = False;
    has Str $.body is required;          #= original body text (between braces)
    has Laws::IR::Loc $.loc is required;
    has Str $.mangled is required;       #= synthetic sub name in the generated source
    has Str $.source-text = '';          #= full declaration text (for hashing)
}

#| One proof step.
class Step is export {
    has Str $.tactic is required;        #= induction using unfold rewrite cases have witness contradiction by-contradiction simplify
    has Str @.names;                     #= &routine / &theorem names for using/unfold/rewrite
    has Str $.var;                       #= for induction
    has Str @.exprs;                     #= Raku expression texts (cases/have/witness)
    has Str @.expr-subs;                 #= mangled sub names holding the expressions
    has Step @.base;                     #= structured induction
    has Step @.step;
    has Bool $.structured = False;
    has Laws::IR::Loc $.loc is required;
}

class ProofDecl is export {
    has Str $.name is required;
    has Step @.steps;
    has Laws::IR::Loc $.loc is required;
    has Str $.source-text = '';
}

#| Parsed law or proof unit, plus the desugared Raku source.
class UnitFile is export {
    has Str $.kind is required;          #= laws proofs
    has Str $.name is required;
    has Str $.file is required;
    has Str $.source is required;
    has Laws::IR::Loc $.loc;
    has @.uses;                          #= module names, in order
    has Decl @.decls;
    has ProofDecl @.proofs;
    has Rewrite $.rewrite is required;
    has @.step-exprs;                    #= proof-step expressions: mangled, text, loc
}

my constant QUANT-STUBS = 'sub LAWS-EXISTS(&) {...}; sub LAWS-FORALL(&) {...}; sub LAWS-FORALL-IN(\c, &) {...};';
our sub quantifier-stubs(--> Str) is export { QUANT-STUBS }

my $mangle-counter = 0;
sub mangle(Str $kind, Str $name --> Str) {
    "LAWS-{$kind}-n{++$mangle-counter}-" ~ $name.subst(/<-[\w-]>/, '_', :g)
}

#| Rewrite quantifiers inside the token range ($from, $to) (exclusive, sig
#| token indices) of a body.
sub rewrite-quantifiers(@s, Int $from, Int $to, Rewrite $rw, Str $file) {
    my $k = $from;
    while $k < $to {
        my $t = @s[$k];
        if $t.kind eq 'ident' && $t.text eq 'exists' | 'forall' {
            my $prev = $k > 0 ?? @s[$k - 1] !! Nil;
            # :exists / :!exists is a subscript adverb, not a quantifier
            my $adverb = $prev && ($prev.text eq ':' || $prev.text.ends-with(':')
                || ($prev.text eq '!' && $k > 1 && @s[$k - 2].text.ends-with(':')) || $prev.text.ends-with(':!'));
            my $term-ctx = !$adverb && (!$prev || $prev.kind eq 'open' || ($prev.kind eq 'op' && $prev.text ne '.')
                || $prev.text eq any(<and or not so>));
            if $term-ctx {
                # find the block start
                my $j = $k + 1;
                my $depth = 0;
                while $j < $to {
                    my $u = @s[$j];
                    last if $depth == 0 && $u.kind eq 'open' && $u.text eq '{';
                    $depth++ if $u.kind eq 'open';
                    $depth-- if $u.kind eq 'close';
                    $j++;
                }
                ferr("'{$t.text}' needs a block { ... }", $t, :$file) if $j >= $to;
                my $close = matching-close(@s, $j);
                ferr("quantifier body extends past its context", $t, :$file) if $close >= $to;
                # forall $x in EXPR { ... }
                my $in = ($k + 1 ..^ $j).first({ @s[$_].kind eq 'ident' && @s[$_].text eq 'in' });
                if $t.text eq 'forall' && $in.defined {
                    ferr("forall ... in: expected a single variable before 'in'", $t, :$file)
                        unless $in == $k + 2 && @s[$k + 1].kind eq 'var';
                    my $coll = $rw.src.substr(@s[$in + 1].from, @s[$j].from - @s[$in + 1].from).trim;
                    ferr("forall ... in: missing collection", $t, :$file) unless $coll;
                    $rw.replace($t.from, @s[$j].from, "LAWS-FORALL-IN(($coll), -> {@s[$k + 1].text} ");
                } else {
                    my $sig = $rw.src.substr(@s[$k + 1].from, @s[$j].from - @s[$k + 1].from).trim;
                    ferr("'{$t.text}' needs typed variables", $t, :$file) unless $sig;
                    $rw.replace($t.from, @s[$k + 1].from, ($t.text eq 'exists' ?? 'LAWS-EXISTS' !! 'LAWS-FORALL') ~ '(-> ');
                }
                $rw.insert(@s[$close].to, ')');
                # nested quantifiers inside the body
                rewrite-quantifiers(@s, $j + 1, $close, $rw, $file);
                $k = $close + 1;
                next;
            }
        }
        $k++;
    }
}

#| Parse `unit laws NAME;` / `unit proofs NAME;` and the following uses.
sub parse-header(@s, Str $kind, Str $file, Rewrite $rw --> Hash) {
    ferr("expected 'unit $kind NAME;' at the start of the file", @s[0], :$file)
        unless @s >= 4 && @s[0].text eq 'unit' && @s[1].text eq $kind && @s[2].kind eq 'ident' && @s[3].text eq ';';
    my $name = @s[2].text;
    $rw.blank(@s[0].from, @s[3].to);
    my @uses;
    my $k = 4;
    while $k < @s && @s[$k].text eq 'use' {
        ferr("malformed use statement", @s[$k], :$file) unless @s[$k + 1] && @s[$k + 2] && @s[$k + 2].text eq ';';
        my $m = @s[$k + 1].text;
        my $trusted = $m eq 'Laws::Types';
        unless $m ~~ /^ 'v6' / || $trusted {
            ferr("'use Laws' is not needed in .raku$kind files", @s[$k], :$file, :code<redundant-import>) if $m eq 'Laws';
            @uses.push: %( module => $m, loc => loc-of(@s[$k], $file) );
        }
        # the trusted Laws::Types module is really loaded (its types are
        # interpreted by identity); every other import is resolved by stubs
        $rw.blank(@s[$k].from, @s[$k + 2].to) unless $trusted;
        $k += 3;
    }
    %( :$name, :@uses, :$k, loc => loc-of(@s[2], $file) )
}

#| Parse a law/lemma declaration starting at sig token $k; returns [Decl, next-k].
sub parse-decl(@s, Int $k, Str $file, Rewrite $rw) {
    my $kw = @s[$k];
    my $nm = @s[$k + 1] // ferr("expected a name after '{$kw.text}'", $kw, :$file);
    ferr("expected a name after '{$kw.text}'", $kw, :$file) unless $nm.kind eq 'ident';
    my $open = $k + 2;
    ferr("expected '(' after {$kw.text} {$nm.text} (a signature is required, use () for none)", $nm, :$file)
        unless @s[$open] && @s[$open].text eq '(' && @s[$open].kind eq 'open';
    my $close = matching-close(@s, $open);
    my $sig = $rw.src.substr(@s[$open].to, @s[$close].from - @s[$open].to);
    my $j = $close + 1;
    my $exported = False;
    while @s[$j] && @s[$j].text eq 'is' {
        my $trait = @s[$j + 1] // ferr("incomplete trait", @s[$j], :$file);
        ferr("unsupported trait 'is {$trait.text}' on {$kw.text} {$nm.text}", $trait, :$file)
            unless $trait.text eq 'export';
        $exported = True;
        $rw.blank(@s[$j].from, $trait.to);
        $j += 2;
    }
    ferr("expected '\{' to start the body of {$kw.text} {$nm.text}", @s[$j] // $nm, :$file)
        unless @s[$j] && @s[$j].text eq '{';
    my $bclose = matching-close(@s, $j);
    my $mangled = mangle($kw.text, $nm.text);
    $rw.replace($kw.from, $nm.to, "sub $mangled");
    rewrite-quantifiers(@s, $j + 1, $bclose, $rw, $file);
    my $body = $rw.src.substr(@s[$j].to, @s[$bclose].from - @s[$j].to);
    my $decl = Decl.new(:kind($kw.text), :name($nm.text), :signature($sig), :$exported, :$body,
        :loc(loc-of($nm, $file)), :$mangled, :source-text($rw.src.substr($kw.from, @s[$bclose].to - $kw.from)));
    [$decl, $bclose + 1]
}

#| Parse a .rakulaw file.
our sub parse-law-file(Str:D $src, Str :$file = '<law>' --> UnitFile) is export {
    my @t = tokenize($src, :$file);
    prescreen(@t, :$file);
    my @s = sig-tokens(@t);
    my $rw = Rewrite.new(:$src, :$file);
    my %h = parse-header(@s, 'laws', $file, $rw);
    my ($name, $k, $loc) = %h<name k loc>; my @uses = %h<uses>.list;
    my @decls;
    my %seen;
    while $k < @s {
        my $t = @s[$k];
        if $t.text eq 'law' | 'lemma' && $t.kind eq 'ident' {
            my ($d, $next) = parse-decl(@s, $k, $file, $rw);
            ferr("duplicate declaration '{$d.name}' (first at {%seen{$d.name}})", @s[$k + 1], :$file, :code<duplicate>)
                if %seen{$d.name}:exists;
            %seen{$d.name} = $d.loc;
            @decls.push: $d;
            $k = $next;
            next;
        }
        if $t.text eq 'proof' {
            ferr("proof declarations belong in .rakuproof files", $t, :$file);
        }
        ferr("unexpected '{$t.text}' in law file (expected law or lemma)", $t, :$file);
    }
    $rw.append(QUANT-STUBS);
    UnitFile.new(:kind<laws>, :$name, :$file, :source($src), :$loc, :@uses, :@decls, :rewrite($rw))
}

#| Parse proof steps in sig-token range [$from, $to).
sub parse-steps(@s, Int $from, Int $to, Str $file, Rewrite $rw, @expr-out --> Array) {
    my @steps;
    my $k = $from;
    my sub expr-until-semi(Int $start --> List) {
        # expression text up to the next ';' (or block end) at depth 0; split on top-level commas
        my $depth = 0; my $j = $start; my @parts; my $pstart = $start;
        while $j < $to {
            my $u = @s[$j];
            last if $depth == 0 && $u.text eq ';';
            if $depth == 0 && $u.text eq ',' { @parts.push: [$pstart, $j]; $pstart = $j + 1 }
            $depth++ if $u.kind eq 'open';
            $depth-- if $u.kind eq 'close';
            last if $depth < 0;
            $j++;
        }
        @parts.push: [$pstart, $j];
        my @texts = @parts.map(-> [$a, $b] {
            ferr("empty expression", @s[$start - 1], :$file) if $b <= $a;
            $rw.src.substr(@s[$a].from, @s[$b - 1].to - @s[$a].from)
        });
        (@texts, $j)
    }
    while $k < $to {
        my $t = @s[$k];
        my $loc = loc-of($t, $file);
        given $t.text {
            when ';' { $k++; next }
            when 'induction' {
                my $v = @s[$k + 1];
                ferr("induction needs a variable, e.g. induction \$n;", $t, :$file) unless $v && $v.kind eq 'var';
                if @s[$k + 2] && @s[$k + 2].text eq '{' {
                    my $close = matching-close(@s, $k + 2);
                    my (@base, @step);
                    my $j = $k + 3;
                    while $j < $close {
                        my $c = @s[$j];
                        ferr("expected 'base' or 'step' block in structured induction", $c, :$file)
                            unless $c.text eq 'base' | 'step' && @s[$j + 1] && @s[$j + 1].text eq '{';
                        my $bc = matching-close(@s, $j + 1);
                        my @inner = parse-steps(@s, $j + 2, $bc, $file, $rw, @expr-out);
                        ($c.text eq 'base' ?? @base !! @step).append: @inner;
                        $j = $bc + 1;
                    }
                    @steps.push: Step.new(:tactic<induction>, :var($v.text.substr(1)), :@base, :@step, :structured, :$loc);
                    $k = $close + 1;
                } else {
                    @steps.push: Step.new(:tactic<induction>, :var($v.text.substr(1)), :$loc);
                    $k += 2;
                }
            }
            when 'using' | 'unfold' | 'rewrite' {
                my @names;
                my $j = $k + 1;
                loop {
                    my $n = @s[$j];
                    ferr("$_ expects &name", $t, :$file) unless $n && $n.kind eq 'var' && $n.text.starts-with('&');
                    @names.push: $n.text.substr(1);
                    $j++;
                    last unless @s[$j] && @s[$j].text eq ',';
                    $j++;
                }
                @steps.push: Step.new(:tactic($_), :@names, :$loc);
                $k = $j;
            }
            when 'cases' | 'have' | 'witness' {
                my ($texts, $end) = expr-until-semi($k + 1);
                my @subs;
                for $texts.list -> $e {
                    my $m = mangle('expr', $_);
                    @subs.push: $m;
                    @expr-out.push: %( mangled => $m, text => $e, loc => $loc );
                }
                @steps.push: Step.new(:tactic($_), :exprs($texts.list), :expr-subs(@subs), :$loc);
                $k = $end;
            }
            when 'contradiction' | 'simplify' | 'by-contradiction' {
                @steps.push: Step.new(:tactic($_), :$loc);
                $k++;
            }
            when 'qed' | 'by-smt' | 'smt' | 'auto' {
                ferr("'$_' is not needed: every remaining obligation is submitted to the proof engine automatically",
                    $t, :$file, :code<redundant-step>);
            }
            when 'assume' | 'admit' | 'sorry' | 'axiom' | 'trust' | 'postulate' {
                ferr("'$_' is not available: proofs may not introduce unproved assumptions", $t, :$file, :code<forbidden-step>);
            }
            default { ferr("unknown proof step '$_'", $t, :$file, :code<unknown-step>) }
        }
    }
    @steps
}

#| Parse a .rakuproof file.  Expressions in steps are compiled later against
#| the target's signature (supplied by the caller via &signature-of).
our sub parse-proof-file(Str:D $src, Str :$file = '<proof>' --> UnitFile) is export {
    my @t = tokenize($src, :$file);
    prescreen(@t, :$file);
    my @s = sig-tokens(@t);
    my $rw = Rewrite.new(:$src, :$file);
    my %h = parse-header(@s, 'proofs', $file, $rw);
    my ($name, $k, $loc) = %h<name k loc>; my @uses = %h<uses>.list;
    my @decls;
    my @proofs;
    my %seen;
    my @exprs;
    while $k < @s {
        my $t = @s[$k];
        if $t.text eq 'lemma' {
            my ($d, $next) = parse-decl(@s, $k, $file, $rw);
            ferr("duplicate declaration '{$d.name}'", @s[$k + 1], :$file, :code<duplicate>) if %seen{$d.name}++;
            @decls.push: $d;
            $k = $next;
            next;
        }
        if $t.text eq 'law' {
            ferr("laws belong in .rakulaw files; a proof file may declare lemmas", $t, :$file);
        }
        if $t.text eq 'proof' {
            my $nm = @s[$k + 1];
            ferr("expected a name after 'proof'", $t, :$file) unless $nm && $nm.kind eq 'ident';
            if @s[$k + 2] && @s[$k + 2].text eq '(' {
                ferr("a proof inherits its target's signature; do not repeat it", @s[$k + 2], :$file, :code<redundant-signature>);
            }
            ferr("expected '\{' after proof {$nm.text}", $nm, :$file) unless @s[$k + 2] && @s[$k + 2].text eq '{';
            my $close = matching-close(@s, $k + 2);
            ferr("duplicate proof for '{$nm.text}'", $nm, :$file, :code<duplicate>) if %seen{'proof ' ~ $nm.text}++;
            my @before = @exprs.elems;
            my @steps = parse-steps(@s, $k + 3, $close, $file, $rw, @exprs);
            @proofs.push: ProofDecl.new(:name($nm.text), :@steps, :loc(loc-of($nm, $file)),
                :source-text($src.substr($t.from, @s[$close].to - $t.from)));
            # proofs are not Raku: blank them out of the generated source
            $rw.blank($t.from, @s[$close].to);
            $k = $close + 1;
            next;
        }
        ferr("unexpected '{$t.text}' in proof file (expected proof or lemma)", $t, :$file);
    }
    $rw.append(QUANT-STUBS);
    UnitFile.new(:kind<proofs>, :$name, :$file, :source($src), :$loc, :@uses, :@decls, :@proofs,
        :rewrite($rw), :step-exprs(@exprs))
}
