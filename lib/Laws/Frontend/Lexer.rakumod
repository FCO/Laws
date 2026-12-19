#| Conservative tokenizer for the Raku subset handled by Laws, plus the
#| compile-time-execution pre-screen.
#|
#| Parsing Raku with the compiler (Str.AST) executes BEGIN blocks, `use`
#| statements, constant initializers, trait arguments and similar
#| compile-time code.  Before any source reaches the compiler, this module
#| tokenizes it *without executing anything* and rejects every construct that
#| could run user code at compile time.  Constructs it cannot tokenize with
#| certainty (heredocs, interpolating strings, regexes, exotic quoting) are
#| rejected as unsupported: the lexer never guesses that something is inert.
unit module Laws::Frontend::Lexer;

class Token {
    has Str $.kind is required;  #= ws comment pod ident var num str qw op open close
    has Str $.text is required;
    has Int $.from is required;  #= char offset
    has Int $.line is required;
    has Int $.column is required;
    method to() { $!from + $!text.chars }
    method gist() { $!kind ~ "[" ~ $!text ~ "]@" ~ $!line ~ ":" ~ $!column }
}

class LexError is Exception {
    has Str $.detail is required;
    has Str $.file = '<source>';
    has Int $.line = 0;
    has Int $.column = 0;
    has Str $.capability = '';   #= what support would be needed
    method message() { "$!file:$!line:$!column: $!detail" }
}

my %closer = '(' => ')', '[' => ']', '{' => '}', '<' => '>', '«' => '»', '「' => '」', '“' => '”', '‘' => '’';

#| Tokenize Raku source.  Never executes code.
our sub tokenize(Str:D $src, Str :$file = '<source>' --> Array) is export {
    my @t;
    my $i = 0;
    my $len = $src.chars;
    my $line = 1;
    my $col = 1;
    my $term-pos = True;   # are we expecting a term (vs an infix)?
    my $last-sig-kind = '';

    my sub err(Str $detail, Str :$capability = '') {
        die LexError.new(:$detail, :$file, :$line, :column($col), :$capability);
    }
    my sub emit(Str $kind, Int $n) {
        my $text = $src.substr($i, $n);
        @t.push: Token.new(:$kind, :$text, :from($i), :$line, :column($col));
        $last-sig-kind = $kind unless $kind eq 'ws' | 'comment' | 'pod';
        for $text.comb -> $c { if $c eq "\n" { $line++; $col = 1 } else { $col++ } }
        $i += $n;
    }
    my sub at-line-start(--> Bool) {
        my $j = $i - 1;
        while $j >= 0 && $src.substr($j, 1) ~~ /<[\ \t]>/ { $j-- }
        $j < 0 || $src.substr($j, 1) eq "\n"
    }
    my sub find-closing(Int $start, Str $open, Str $close --> Int) {
        # nesting-aware scan for embedded comments / quote words
        my $depth = 0; my $j = $start;
        while $j < $len {
            my $c = $src.substr($j, 1);
            if $c eq $open { $depth++ }
            elsif $c eq $close { $depth--; return $j if $depth == 0 }
            $j++;
        }
        -1
    }

    while $i < $len {
        my $c = $src.substr($i, 1);
        my $rest = $src.substr($i, 40);

        # whitespace
        if $c ~~ /\s/ {
            my $m = $src.substr($i) ~~ /^ \s+ /;
            emit('ws', $m.chars);
            next;
        }
        # Pod blocks (=begin ... =end, =finish, =for/=head paragraphs)
        if $c eq '=' && at-line-start() && $src.substr($i + 1, 1) ~~ /<[a..zA..Z]>/ {
            my $m = $src.substr($i) ~~ /^ '=' (\w+) /;
            my $kw = ~$m[0];
            if $kw eq 'finish' { emit('pod', $len - $i); last }
            if $kw eq 'begin' {
                my $nm = $src.substr($i) ~~ /^ '=begin' \h+ (\S+) /;
                err("malformed =begin pod block") unless $nm;
                my $name = ~$nm[0];
                my $endm = $src.substr($i) ~~ / ^^ \h* '=end' \h+ $name \N* $$ /;
                err("unterminated =begin $name pod block") unless $endm;
                emit('pod', $endm.to);
                next;
            }
            # abbreviated / paragraph block: until a blank line
            my $pm = $src.substr($i) ~~ / \n \h* \n | $ /;
            emit('pod', $pm.from);
            next;
        }
        # comments
        if $c eq '#' {
            my $n1 = $src.substr($i + 1, 1);
            my $n2 = $src.substr($i + 2, 1);
            my $bstart;
            if $n1 eq '`' && (%closer{$n2}:exists) { $bstart = $i + 2 }
            elsif ($n1 eq '|' || $n1 eq '=') && (%closer{$n2}:exists) { $bstart = $i + 2 }
            if $bstart.defined {
                my $open = $src.substr($bstart, 1);
                my $end = find-closing($bstart, $open, %closer{$open});
                err("unterminated embedded comment") if $end < 0;
                emit('comment', $end + 1 - $i);
                next;
            }
            if $n1 eq '`' { err("unsupported embedded comment form") }
            my $nl = $src.index("\n", $i) // $len;
            emit('comment', $nl - $i);
            next;
        }
        # single-quoted strings (no interpolation)
        if $c eq "'" | '‘' {
            my $close = $c eq "'" ?? "'" !! '’';
            my $j = $i + 1;
            while $j < $len {
                my $d = $src.substr($j, 1);
                if $d eq '\\' { $j += 2; next }
                last if $d eq $close;
                $j++;
            }
            err("unterminated string") if $j >= $len;
            emit('str', $j + 1 - $i);
            $term-pos = False;
            next;
        }
        if $c eq '「' {
            my $end = $src.index('」', $i) // err("unterminated 「」 string");
            emit('str', $end + 1 - $i);
            $term-pos = False;
            next;
        }
        # double-quoted strings: only when no interpolation is possible
        if $c eq '"' | '“' {
            my $close = $c eq '"' ?? '"' !! '”';
            my $j = $i + 1;
            while $j < $len {
                my $d = $src.substr($j, 1);
                if $d eq '\\' { $j += 2; next }
                last if $d eq $close;
                if $d eq any('$', '@', '%', '&', '{') {
                    err("interpolating strings are not supported by the verifier frontend",
                        :capability('interpolating string analysis'));
                }
                $j++;
            }
            err("unterminated string") if $j >= $len;
            emit('str', $j + 1 - $i);
            $term-pos = False;
            next;
        }
        # numbers
        if $c ~~ /<[0..9]>/ {
            my $m = $src.substr($i) ~~ /^ [ '0x' <[0..9a..fA..F_]>+ | '0b' <[01_]>+ | '0o' <[0..7_]>+
                                           | <[0..9]> <[0..9_]>* [ '.' <[0..9]> <[0..9_]>* ]? [ <[eE]> <[+-]>? <[0..9]>+ ]? ] /;
            emit('num', $m.chars);
            $term-pos = False;
            next;
        }
        # variables:  $x  @x  %x  &x  with optional twigil, and $_ $/ $!
        my $sigil-ok = $term-pos || $last-sig-kind eq 'ident';
        if $c eq q{$} || ($c eq any(q{@}, q{%}, q{&}) && $sigil-ok) {
            my $m = $src.substr($i) ~~ /^ <[$@%&]> <[*?!.^:=~]>? <[a..zA..Z_]> [ <[\w]> | <[-']> <?before <[a..zA..Z_]>> ]*
                                          [ '::' <[a..zA..Z_]> [ <[\w]> | <[-']> <?before <[a..zA..Z_]>> ]* ]*
                                          [ ':' [ '<' <-[>]>+ '>' | '«' <-[»]>+ '»' ] ]? /;
            if $m && ($c eq '$' || $sigil-ok) {
                emit('var', $m.chars);
                $term-pos = False;
                next;
            }
            if $c eq '$' {
                my $m2 = $src.substr($i) ~~ /^ '$' <[_/!]> /;
                if $m2 { emit('var', 2); $term-pos = False; next }
                my $m3 = $src.substr($i) ~~ /^ '$' \d+ /;
                if $m3 { emit('var', $m3.chars); $term-pos = False; next }
                if $src.substr($i + 1, 1) eq '(' | '{' | '[' {
                    err("contextualizer \$(...) is not supported", :capability('contextualizer semantics'));
                }
                err("unsupported variable form");
            }
        }
        # identifiers (with ::-qualified names and operator-name colonpairs)
        if $c ~~ /<[a..zA..Z_]>/ {
            my $m = $src.substr($i) ~~ /^ <[a..zA..Z_]> [ <[\w]> | <[-']> <?before <[a..zA..Z_]>> ]*
                                          [ '::' <[a..zA..Z_]> [ <[\w]> | <[-']> <?before <[a..zA..Z_]>> ]* ]*
                                          [ ':' [ '<' <-[>\s]>+ '>' | '«' <-[»\s]>+ '»' | '<<' <-[>]>+ '>>' ] ]? /;
            my $word = ~$m;
            # quoting constructs we refuse to interpret
            my $after = $src.substr($i + $m.chars, 1);
            # (:y(1) is a colonpair, not the y/// quote: Raku itself reads
            # an identifier right after ':' as a pair key)
            my $pair-key = $i > 0 && $src.substr($i - 1, 1) eq ':' && !($i > 1 && $src.substr($i - 2, 1) eq ':');
            # a routine or method name, or a method call (.m(...), !m(...))
            $pair-key ||= $i > 0 && $src.substr($i - 1, 1) eq '.';
            # self!m(...) is a private method call; a bare !m(...) is a negated match
            $pair-key ||= $i > 1 && $src.substr($i - 1, 1) eq '!' && $src.substr($i - 2, 1) ~~ /\w/;
            $pair-key ||= so $src.substr(0, $i) ~~ / << [method|submethod|sub|multi|proto] \s+ $ /;
            if !$pair-key && $word eq any(<q qq Q qw qqw qx qqx m rx s tr y ms>) && ($after eq q{:} || (%closer{$after}:exists) || $after eq '/' || $after eq '|' || $after eq '!') {
                err("quoting construct '$word$after...' is not supported by the verifier frontend",
                    :capability('quoting construct analysis'));
            }
            emit('ident', $m.chars);
            # after a word we may be at a term (listop call) or infix; keyword
            # operators put us at a term.
            $term-pos = $word eq any(<and or not so xor if unless return when while until given with orwith without andthen orelse notandthen div mod gcd lcm x xx eq ne lt le gt ge leg cmp ff fff is but does where>);
            next;
        }
        # sigilless variable / capture marker
        if $c eq '\\' {
            my $m = $src.substr($i) ~~ /^ '\\' <[a..zA..Z_]> [ <[\w]> | <[-']> <?before <[a..zA..Z_]>> ]* /;
            if $m { emit('var', $m.chars); $term-pos = False; next }
            emit('op', 1); next;
        }
        # quote words in term position
        if $term-pos && ($c eq '<' || $c eq '«') {
            err("interpolating quote words are not supported") if $c eq '«' || $src.substr($i, 2) eq '<<';
            my $end = $src.index('>', $i) // err("unterminated quote words");
            my $content = $src.substr($i + 1, $end - $i - 1);
            err("unsupported quote-word content", :capability('quote-word analysis')) if $content ~~ /<[<{}()$@%&\n]>/;
            emit('qw', $end + 1 - $i);
            $term-pos = False;
            next;
        }
        if $term-pos && $c eq '/' {
            err("regex literals are not supported by the verifier frontend", :capability('regex semantics'));
        }
        # brackets
        if $c eq any('(', '[', '{') { emit('open', 1); $term-pos = True; next }
        if $c eq any(')', ']', '}') { emit('close', 1); $term-pos = False; next }
        # multi-char operators
        my $op = $rest ~~ /^ [ '-->' | '...' | '..^' | '^..^' | '^..' | '..' | '::' | ':=' | '=>' | '==' | '!=' | '<=>' | '<=' | '>=' | '&&' | '||' | '//'
                              | '??' | '!!' | '%%' | '->' | '++' | '--' | '**' | '~~' | '!~~' | '===' | '=:=' | '!eqv' | '+=' | '-=' | '*=' | '~=' | '.=' ] /;
        if $op { emit('op', $op.chars); $term-pos = True; next }
        if $c eq any(<; ,>) { emit('op', 1); $term-pos = True; next }
        if $c eq '.' {
            emit('op', 1);
            $term-pos = False;   # method name follows
            next;
        }
        # `*` in term position is Whatever, a term: an infix follows
        my $whatever = $term-pos && $c eq '*';
        emit('op', 1);
        $term-pos = !$whatever;
    }
    @t
}

#| Identifiers that make the compiler execute code at parse time (or alter
#| how the rest of the file is parsed).  Any of them rejects the source.
our constant COMPILE-TIME-WORDS = set <BEGIN CHECK macro quasi EVAL EVALFILE no need require import
    constant enum slang augment supersede also will trait_mod>;

#| Pragmas accepted in `use` statements.
our constant ALLOWED-PRAGMAS = set <v6 v6.c v6.d v6.e strict>;

class UseStatement {
    has Str $.module is required;
    has Int $.from is required;   #= offset of 'use'
    has Int $.to is required;     #= offset after ';'
    has Int $.line is required;
}

#| Pre-screen a token stream.  Returns the `use` statements (for the caller
#| to resolve without loading anything); dies with LexError on anything that
#| could execute code during compilation.
our sub prescreen(@tokens, Str :$file = '<source>', Bool :$allow-unit-laws = False --> Array) is export {
    my @use;
    my $header-end = -1;     # end of the current class/role header (traits allowed before it)
    my @sig = @tokens.grep({ .kind ne 'ws' && .kind ne 'comment' && .kind ne 'pod' });
    my sub err(Token $t, Str $detail, Str :$capability = 'compile-time execution isolation') {
        die LexError.new(:$detail, :$file, :line($t.line), :column($t.column), :$capability);
    }
    for @sig.kv -> $k, $t {
        next unless $t.kind eq 'ident' || $t.kind eq 'var' || $t.kind eq 'op' || $t.kind eq 'qw';
        if $t.kind eq 'qw' {
            for $t.text.substr(1, *-1).words -> $w {
                err($t, "'$w' inside quote words is not accepted by the pre-screen") if $w ∈ COMPILE-TIME-WORDS;
            }
            next;
        }
        if $t.kind eq 'op' {
            # symbolic lookups ::( ... ) and &::( ... ) resolve names at run/compile time
            if $t.text eq '::' && @sig[$k + 1] && @sig[$k + 1].text eq '(' {
                err($t, "symbolic name lookup ::(...) is not supported", :capability('dynamic name resolution'));
            }
            next;
        }
        my $w = $t.text;
        if $t.kind eq 'var' {
            err($t, "symbolic lookup through $w is not supported", :capability('dynamic name resolution'))
                if $w.contains('::(');
            # the name part is checked too, in case the token boundary differs
            # from the compiler's (e.g. `$a %BEGIN` is modulo, not a hash)
            my $name = $w.subst(/^ <[$@%&\\]> <[*?!.^:=~]>? /, '').split('::')[0];
            err($t, "'$name' executes code at compile time; the verifier refuses to compile this source")
                if $name ∈ COMPILE-TIME-WORDS;
            next;
        }
        my $base = $w.split('::')[0];
        if $base ∈ COMPILE-TIME-WORDS || $w.starts-with('MONKEY') || $w.contains('trait_mod') {
            err($t, "'$w' executes code at compile time; the verifier refuses to compile this source");
        }
        if $w eq 'CORE' || $w.starts-with('CORE::') || $w eq 'SETTING' || $w.starts-with('SETTING::') {
            err($t, "pseudo-package '$w' is not supported", :capability('pseudo-package resolution'));
        }
        if $w eq 'use' {
            my $name = @sig[$k + 1] // err($t, "incomplete use statement");
            # language version: use v6; use v6.d; use v6.e.PREVIEW;
            if $name.text eq 'v6' {
                my $j = $k + 2;
                my $ver = 'v6';
                while @sig[$j] && @sig[$j].text ne ';' && $j < $k + 6 { $ver ~= @sig[$j].text; $j++ }
                err($t, "unsupported language version '$ver'")
                    unless @sig[$j] && @sig[$j].text eq ';' && $ver ~~ /^ 'v6' [ '.' <[cde]> [ '.PREVIEW' ]? ]? $/;
                next;
            }
            my $semi = @sig[$k + 2];
            err($t, "use statements with arguments or adverbs are not supported")
                unless $semi && $semi.text eq ';' && $name.kind eq 'ident' | 'num';
            my $mod = $name.text;
            next if $mod ∈ ALLOWED-PRAGMAS || $mod ~~ /^ 'v6' /;
            err($t, "pragma '$mod' is not supported") if $mod eq any(<lib nqp experimental fatal soft isms worries trace variables invocant parameters attributes precompilation newline dynamic-scope integration>) || $mod.starts-with('MONKEY');
            @use.push: UseStatement.new(:module($mod), :from($t.from), :to($semi.to), :line($t.line));
            next;
        }
        if $w eq 'is' {
            my $trait = @sig[$k + 1];
            my $next = @sig[$k + 2];
            # CORE traits only (a trait_mod of the user's would run at
            # compile time; declaring one is refused above): export, the
            # attribute traits required / rw (rw is then rejected by the
            # analysis), and a parent class in a class header
            my $ok = $trait && $trait.kind eq 'ident'
                && ($trait.text eq any(<export required rw>) || $k < $header-end)
                && !($next && $next.text eq '(' && $next.from == $trait.to);
            err($t, "trait 'is {$trait ?? $trait.text !! ''}' is not supported (traits can run code at compile time)",
                :capability('trait semantics')) unless $ok;
        }
        if $w eq 'but' || ($w eq 'does' && $k >= $header-end) {
            err($t, "'$w' is not supported here (only `class C does R` in a class header; run-time mixins are not modelled)",
                :capability('role semantics'));
        }
        if $w eq any(<grammar package knowhow native>) {
            err($t, "'$w' declarations are not supported", :capability('object-oriented verification of $w types'));
        }
        if $w eq 'class' | 'role' {
            my $name = @sig[$k + 1];
            err($t, "anonymous {$w}s are not supported") unless $name && $name.kind eq 'ident';
            my $open = ($k + 2 ..^ @sig).first({ @sig[$_].text eq '{' && @sig[$_].kind eq 'open' })
                // err($t, "$w {$name.text}: expected a body");
            $header-end = $open;
            if $w eq 'role' {
                # A role's body block runs when the role is composed into a
                # class, which happens at compile time: it may contain
                # declarations only.
                my $close = matching-close(@sig, $open);
                my $j = $open + 1;
                while $j < $close {
                    my $st = @sig[$j];
                    if $st.text eq ';' { $j++; next }
                    err($st, "role {$name.text}: a role body may only declare methods and attributes "
                        ~ "(other statements run at compile time when the role is composed)")
                        unless $st.text eq any(<method has submethod multi proto>);
                    # skip to the end of this declaration: a ; at depth 0 or a closing } of a block at depth 0
                    my $depth = 0;
                    while $j < $close {
                        my $x = @sig[$j];
                        if $x.kind eq 'open' { $depth++ }
                        elsif $x.kind eq 'close' { $depth--; if $depth == 0 && $x.text eq '}' { $j++; last } }
                        elsif $x.text eq ';' && $depth == 0 { $j++; last }
                        $j++;
                    }
                }
            }
        }
        if $w eq 'module' {
            my $prev = $k > 0 ?? @sig[$k - 1] !! Nil;
            err($t, "only 'unit module' declarations are supported") unless $prev && $prev.text eq 'unit';
        }
    }
    @use
}

#| Find the index of the token closing the bracket opened at token index $open.
our sub matching-close(@t, Int $open --> Int) is export {
    my %pair = '(' => ')', '[' => ']', '{' => '}';
    my $o = @t[$open].text;
    my $c = %pair{$o} // die "not an opening bracket: $o";
    my $depth = 0;
    for $open ..^ @t.elems -> $j {
        next unless @t[$j].kind eq 'open' | 'close';
        if @t[$j].kind eq 'open' { $depth++ }
        else {
            $depth--;
            if $depth == 0 {
                die LexError.new(:detail("mismatched bracket: '$o' closed by '{@t[$j].text}'"), :line(@t[$j].line), :column(@t[$j].column))
                    unless @t[$j].text eq $c;
                return $j;
            }
        }
    }
    die LexError.new(:detail("unclosed '$o'"), :line(@t[$open].line), :column(@t[$open].column));
}
