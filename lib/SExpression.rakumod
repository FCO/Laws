#| Generic S-expression data model, incremental parser and serializer.
#|
#| This module knows nothing about SMT-LIB.  Lexical conventions that differ
#| between Lisp-like languages (string escaping, quoted symbols, radix
#| literals, keywords) are supplied by a dialect object that does the
#| C<SExpression::Dialect> role.  C<SExpression::Dialect::Generic> is the
#| default; the SMT-LIB dialect lives in C<SMT::LIB>.
unit module SExpression;

class Position {
    has Int $.offset = 0;   #= 0-based character offset in the whole stream
    has Int $.line   = 1;   #= 1-based
    has Int $.column = 1;   #= 1-based
    method Str() { "$!line:$!column" }
    method gist() { self.Str }
}

#| Structured parse error.
class ParseError is Exception {
    has Str      $.kind is required;   #= machine-readable error kind
    has Str      $.detail is required;
    has Position $.position is required;
    method message() { "S-expression parse error ($!kind) at {$!position}: $!detail" }
}

#| Raised when a node cannot be represented in the requested dialect.
class SerializeError is Exception {
    has Str $.detail is required;
    method message() { "S-expression serialization error: $!detail" }
}

role Node {
    has Position $.position;
    #| Structural equality ignoring source positions.
    method same(Node $other --> Bool) { ... }
}

class Symbol does Node {
    has Str  $.name is required;
    has Bool $.quoted = False;   #= written as |...| in the source
    method same(Node $o --> Bool) { $o ~~ Symbol && $o.name eq $!name }
    method gist() { $!quoted ?? "|$!name|" !! $!name }
}

class Keyword does Node {
    has Str $.name is required;  #= without the leading colon
    method same(Node $o --> Bool) { $o ~~ Keyword && $o.name eq $!name }
    method gist() { ":$!name" }
}

class Numeral does Node {
    has Int $.value is required;
    has Int $.radix = 10;        #= 2, 10 or 16; preserved for round trips
    has Int $.digits;            #= number of digits for radix 2/16 (width matters in SMT-LIB)
    method same(Node $o --> Bool) {
        $o ~~ Numeral && $o.value == $!value && $o.radix == $!radix
            && ($!radix == 10 || ($o.digits // 0) == ($!digits // 0))
    }
    method gist() { $!value.Str }
}

class Decimal does Node {
    has Str $.text is required;  #= exact source text, e.g. "3.25"
    method value(--> FatRat) {
        # exact: digits / 10**fraction-length (Str.Rat could lose precision)
        my ($i, $f) = $!text.split('.', 2);
        $f //= '';
        my $neg = $i.starts-with('-');
        my $n = ($i.subst(/^ <[+-]>/, '') ~ $f).Int;
        FatRat.new($neg ?? -$n !! $n, 10 ** $f.chars)
    }
    method same(Node $o --> Bool) { $o ~~ Decimal && $o.value == self.value }
    method gist() { $!text }
}

class String does Node {
    has Str $.value is required;
    method same(Node $o --> Bool) { $o ~~ String && $o.value eq $!value }
    method gist() { $!value.raku }
}

class List does Node {
    has Node @.items;
    method elems() { @!items.elems }
    method head-symbol(--> Str) { @!items && @!items[0] ~~ Symbol ?? @!items[0].name !! "" }
    method same(Node $o --> Bool) {
        return False unless $o ~~ List && $o.items.elems == @!items.elems;
        for @!items Z $o.items -> ($a, $b) { return False unless $a.same($b) }
        True
    }
    method gist() { '(' ~ @!items.map(*.gist).join(' ') ~ ')' }
}

#| Lexical conventions of a concrete S-expression language.
role Dialect {
    method name(--> Str) { ... }
    #| 'backslash' (C-like escapes) or 'doubled-quote' (SMT-LIB 2.6: "" is a quote)
    method string-style(--> Str) { ... }
    method quoted-symbols(--> Bool) { True }
    method keywords(--> Bool) { True }
    method radix-literals(--> Bool) { False }
    method decimals(--> Bool) { True }
    #| Characters allowed in an unquoted symbol (besides letters and digits).
    method symbol-punctuation(--> Str) { '~!@$%^&*_-+=<>.?/' }
    #| Is $s representable as an unquoted symbol?
    method is-simple-symbol(Str $s --> Bool) {
        return False if $s eq '';
        return False if $s.substr(0, 1) ~~ /<[0..9]>/;
        my $punct = self.symbol-punctuation;
        so $s.comb.all ~~ { $_ ~~ /<[a..zA..Z0..9]>/ || $punct.contains($_) }
    }
}

class Dialect::Generic does Dialect {
    method name(--> Str) { 'generic' }
    method string-style(--> Str) { 'backslash' }
}

my constant GENERIC = Dialect::Generic.new;

#| Incremental parser.  Feed it arbitrary fragments of input; it yields every
#| top-level expression that is complete.  A trailing atom is only reported
#| once it is followed by a delimiter or C<finish> is called, because more
#| characters of the same atom may still arrive.
class Parser {
    has Dialect $.dialect = GENERIC;
    has Str  $!buffer = '';
    has Int  $!base-offset = 0;   # stream offset of $!buffer[0]
    has Int  $!base-line = 1;
    has Int  $!base-column = 1;
    has Bool $!finished = False;

    #| Append input; returns the list of newly completed top-level nodes.
    method feed(Str:D $chunk --> Array) {
        die ParseError.new(:kind<closed>, :detail('parser already finished'),
            :position(self!pos-at(0))) if $!finished;
        $!buffer ~= $chunk;
        # cheap incremental scan: only attempt a parse when a top-level
        # expression may be complete (keeps chunked parsing linear)
        return [] unless self!scan-ready;
        self!drain(:!final)
    }

    has Int $!scan-i = 0;
    has Int $!scan-depth = 0;
    has Str $!scan-mode = '';     # '' | str | sym | comment
    method !scan-ready(--> Bool) {
        my $closed = False;
        my $len = $!buffer.chars;
        my $bs = $!dialect.string-style eq 'backslash';
        my $i = $!scan-i;
        while $i < $len {
            my $c = $!buffer.substr($i, 1);
            given $!scan-mode {
                when 'str' {
                    if $bs && $c eq '\\' { $i++ }
                    elsif $c eq '"' { $!scan-mode = '' }
                }
                when 'sym' { $!scan-mode = '' if $c eq '|' }
                when 'comment' { $!scan-mode = '' if $c eq "\n" }
                default {
                    if    $c eq '(' { $!scan-depth++ }
                    elsif $c eq ')' { $!scan-depth--; $closed = True if $!scan-depth <= 0; $!scan-depth max= 0 }
                    elsif $c eq '"' { $!scan-mode = 'str' }
                    elsif $c eq '|' { $!scan-mode = 'sym' }
                    elsif $c eq ';' { $!scan-mode = 'comment' }
                }
            }
            $i++;
        }
        # stop before a trailing backslash so the escape is re-examined
        $!scan-i = $i min $len;
        $closed || ($!scan-depth == 0 && $!scan-mode eq '')
    }

    #| Signal end of input; returns remaining complete nodes or throws if
    #| an expression is incomplete.
    method finish(--> Array) {
        my @r = self!drain(:final);
        $!finished = True;
        @r
    }

    #| True if buffered input contains a partial expression.
    method pending(--> Bool) { so $!buffer.trim ne '' && !self!only-trivia }

    method !only-trivia(--> Bool) {
        my $i = self!skip-trivia(0, :final);
        $i >= $!buffer.chars
    }

    # Position cache: positions are requested at increasing indices while
    # parsing, so line/column is advanced incrementally from the last
    # request (reset when the buffer is consumed or an earlier index is
    # asked for).  Keeps parsing linear in the input size.
    has Int $!pc-i = 0;
    has Int $!pc-line;
    has Int $!pc-col;

    method !pos-at(Int $i --> Position) {
        if !$!pc-line.defined || $i < $!pc-i {
            $!pc-i = 0; $!pc-line = $!base-line; $!pc-col = $!base-column;
        }
        my $seg = $!buffer.substr($!pc-i, $i - $!pc-i);
        my $nl = $seg.indices("\n");
        if $nl {
            $!pc-line += $nl.elems;
            $!pc-col = $seg.chars - $nl.tail;
        } else {
            $!pc-col += $seg.chars;
        }
        $!pc-i = $i;
        Position.new(:offset($!base-offset + $i), :line($!pc-line), :column($!pc-col))
    }

    method !consume(Int $n) {
        my $p = self!pos-at($n);
        $!base-offset = $p.offset; $!base-line = $p.line; $!base-column = $p.column;
        $!buffer = $!buffer.substr($n);
        $!pc-i = 0; $!pc-line = Int; $!pc-col = Int;
        # rescan the (short) remainder from scratch
        $!scan-i = 0; $!scan-depth = 0; $!scan-mode = '';
    }

    method !drain(Bool :$final! --> Array) {
        my @out;
        loop {
            my $start = self!skip-trivia(0, :$final);
            if $start >= $!buffer.chars {
                # only whitespace/comments remain; an unterminated trailing
                # comment is kept until more input arrives
                self!consume($start) if $final || $!buffer.substr($start) eq '';
                last;
            }
            my $res = self!parse-node($start, :$final);
            last unless $res.defined;       # incomplete: wait for more input
            @out.push($res[0]);
            self!consume($res[1]);
        }
        if $final && $!buffer.trim ne '' && !self!only-trivia {
            die ParseError.new(:kind<incomplete>, :detail('incomplete expression at end of input'),
                :position(self!pos-at(self!skip-trivia(0, :final))));
        }
        @out
    }

    # Returns the index of the first non-trivia char, or buffer length.
    # If a ';' comment is not yet newline-terminated and !final, returns
    # the comment's start as "trivia end" by reporting buffer length.
    method !skip-trivia(Int $from, Bool :$final! --> Int) {
        my $i = $from;
        my $len = $!buffer.chars;
        while $i < $len {
            my $c = $!buffer.substr($i, 1);
            if $c ~~ /\s/ { $i++; next }
            if $c eq ';' {
                my $nl = $!buffer.index("\n", $i);
                if !$nl.defined { return $len }
                $i = $nl + 1;
                next;
            }
            last;
        }
        $i
    }

    # Parse one node starting at $i (non-trivia). Returns [node, next-index]
    # or Nil if input is incomplete.
    method !parse-node(Int $i is copy, Bool :$final! ) {
        my $len = $!buffer.chars;
        my $c = $!buffer.substr($i, 1);
        my $pos = self!pos-at($i);
        if $c eq '(' {
            my Node @items;
            $i++;
            loop {
                $i = self!skip-trivia($i, :$final);
                if $i >= $len {
                    return Nil unless $final;
                    die ParseError.new(:kind<unterminated-list>, :detail('missing ")"'), :position($pos));
                }
                if $!buffer.substr($i, 1) eq ')' { $i++; last }
                my $r = self!parse-node($i, :$final);
                return Nil unless $r.defined;
                @items.push($r[0]);
                $i = $r[1];
            }
            return [List.new(:@items, :position($pos)), $i];
        }
        if $c eq ')' {
            die ParseError.new(:kind<unexpected-close>, :detail('unexpected ")"'), :position($pos));
        }
        if $c eq '"' {
            return self!parse-string($i, $pos, :$final);
        }
        if $c eq '|' {
            die ParseError.new(:kind<invalid-token>, :detail("quoted symbols are not allowed in dialect {$!dialect.name}"),
                :position($pos)) unless $!dialect.quoted-symbols;
            my $end = $!buffer.index('|', $i + 1);
            if !$end.defined {
                return Nil unless $final;
                die ParseError.new(:kind<unterminated-symbol>, :detail('missing closing "|"'), :position($pos));
            }
            my $name = $!buffer.substr($i + 1, $end - $i - 1);
            if $name.contains('\\') {
                die ParseError.new(:kind<invalid-token>, :detail('"\\" is not allowed inside a quoted symbol'), :position($pos));
            }
            return [Symbol.new(:$name, :quoted, :position($pos)), $end + 1];
        }
        # atom: read until delimiter
        my $j = $i;
        while $j < $len {
            my $ch = $!buffer.substr($j, 1);
            last if $ch ~~ /\s/ || $ch eq '(' || $ch eq ')' || $ch eq ';' || $ch eq '"' || $ch eq '|';
            $j++;
        }
        return Nil if $j >= $len && !$final;   # atom may continue in next chunk
        my $tok = $!buffer.substr($i, $j - $i);
        [self!classify-atom($tok, $pos), $j]
    }

    method !parse-string(Int $i, Position $pos, Bool :$final! ) {
        my $len = $!buffer.chars;
        my $j = $i + 1;
        my $val = '';
        my $style = $!dialect.string-style;
        while $j < $len {
            my $ch = $!buffer.substr($j, 1);
            if $ch eq '"' {
                if $style eq 'doubled-quote' {
                    # need lookahead: "" is an escaped quote
                    if $j + 1 >= $len {
                        return Nil unless $final;
                        return [String.new(:value($val), :position($pos)), $j + 1];
                    }
                    if $!buffer.substr($j + 1, 1) eq '"' { $val ~= '"'; $j += 2; next }
                }
                return [String.new(:value($val), :position($pos)), $j + 1];
            }
            if $ch eq '\\' && $style eq 'backslash' {
                if $j + 1 >= $len {
                    return Nil unless $final;
                    last;
                }
                my $e = $!buffer.substr($j + 1, 1);
                $val ~= do given $e {
                    when 'n'  { "\n" }
                    when 't'  { "\t" }
                    when 'r'  { "\r" }
                    when '"'  { '"' }
                    when '\\' { '\\' }
                    default {
                        die ParseError.new(:kind<invalid-escape>, :detail("unknown escape \\$e"),
                            :position(self!pos-at($j)));
                    }
                };
                $j += 2;
                next;
            }
            $val ~= $ch;
            $j++;
        }
        return Nil unless $final;
        die ParseError.new(:kind<unterminated-string>, :detail('missing closing \'"\''), :position($pos));
    }

    method !classify-atom(Str $tok, Position $pos --> Node) {
        if $tok ~~ /^ <[0..9]>+ $/ {
            if $tok.chars > 1 && $tok.starts-with('0') && $!dialect.radix-literals {
                # SMT-LIB numerals have no leading zeros
                die ParseError.new(:kind<invalid-token>, :detail("numeral with leading zero: $tok"), :position($pos));
            }
            return Numeral.new(:value($tok.Int), :position($pos));
        }
        if $tok ~~ /^ '-' <[0..9]>+ $/ && !$!dialect.radix-literals {
            # generic Lisp: negative integer literal (SMT-LIB has none)
            return Numeral.new(:value($tok.Int), :position($pos));
        }
        if $tok ~~ /^ <[0..9]>+ '.' <[0..9]>+ $/ {
            die ParseError.new(:kind<invalid-token>, :detail("decimals not allowed: $tok"), :position($pos))
                unless $!dialect.decimals;
            return Decimal.new(:text($tok), :position($pos));
        }
        if $tok.starts-with('#') {
            if $!dialect.radix-literals {
                if $tok ~~ /^ '#x' (<[0..9a..fA..F]>+) $/ {
                    return Numeral.new(:value(:16(~$0)), :radix(16), :digits((~$0).chars), :position($pos));
                }
                if $tok ~~ /^ '#b' (<[01]>+) $/ {
                    return Numeral.new(:value(:2(~$0)), :radix(2), :digits((~$0).chars), :position($pos));
                }
            }
            die ParseError.new(:kind<invalid-token>, :detail("invalid token: $tok"), :position($pos));
        }
        if $tok.starts-with(':') && $!dialect.keywords {
            my $name = $tok.substr(1);
            die ParseError.new(:kind<invalid-token>, :detail("invalid keyword: $tok"), :position($pos))
                unless $!dialect.is-simple-symbol($name) || $name ~~ /^ <[0..9]>/ && $!dialect.is-simple-symbol("a$name");
            return Keyword.new(:$name, :position($pos));
        }
        if $!dialect.is-simple-symbol($tok) {
            return Symbol.new(:name($tok), :position($pos));
        }
        die ParseError.new(:kind<invalid-token>, :detail("invalid token: $tok"), :position($pos));
    }
}

#| Parse a complete string containing zero or more expressions.
our sub parse-sexprs(Str:D $src, Dialect :$dialect = GENERIC --> Array) is export {
    my $p = Parser.new(:$dialect);
    my @r = |$p.feed($src);
    @r.append: |$p.finish;
    @r
}

#| Parse exactly one expression.
our sub parse-sexpr(Str:D $src, Dialect :$dialect = GENERIC --> Node) is export {
    my @all = parse-sexprs($src, :$dialect);
    die ParseError.new(:kind<arity>, :detail("expected exactly one expression, got {@all.elems}"),
        :position(Position.new)) unless @all.elems == 1;
    @all[0]
}

sub escape-string(Str $s, Dialect $d --> Str) {
    if $d.string-style eq 'doubled-quote' {
        '"' ~ $s.subst('"', '""', :g) ~ '"'
    } else {
        '"' ~ $s.trans(['\\', '"', "\n", "\t", "\r"] => ['\\\\', '\\"', '\\n', '\\t', '\\r']) ~ '"'
    }
}

#| Deterministic serialization.  Lists are written with single spaces.
our sub serialize-sexpr(Node:D $n, Dialect :$dialect = GENERIC --> Str) is export {
    given $n {
        when List    { '(' ~ $n.items.map({ serialize-sexpr($_, :$dialect) }).join(' ') ~ ')' }
        when String  { escape-string($n.value, $dialect) }
        when Keyword { ':' ~ $n.name }
        when Decimal { $n.text }
        when Numeral {
            given $n.radix {
                when 16 { my $h = $n.value.base(16).lc; '#x' ~ ('0' x (($n.digits // 1) - $h.chars)) ~ $h }
                when 2  { my $b = $n.value.base(2);     '#b' ~ ('0' x (($n.digits // 1) - $b.chars)) ~ $b }
                default {
                    if $n.value < 0 && $dialect.radix-literals {
                        die SerializeError.new(:detail("negative numeral {$n.value} has no literal form in {$dialect.name}"));
                    }
                    $n.value.Str
                }
            }
        }
        when Symbol {
            my $name = $n.name;
            if !$n.quoted && $dialect.is-simple-symbol($name) { $name }
            elsif $dialect.quoted-symbols && !$name.contains('|') && !$name.contains('\\') { "|$name|" }
            else { die SerializeError.new(:detail("symbol {$name.raku} cannot be represented in {$dialect.name}")) }
        }
        default { die SerializeError.new(:detail("unknown node type {$n.^name}")) }
    }
}

# Convenience constructors (no positions).
our sub sx-sym(Str:D $name --> Symbol)  is export { Symbol.new(:$name) }
our sub sx-num(Int:D $value --> Numeral) is export { Numeral.new(:$value) }
our sub sx-str(Str:D $value --> String) is export { String.new(:$value) }
our sub sx-kw(Str:D $name --> Keyword)  is export { Keyword.new(:$name) }
our sub sx-list(*@items --> List)       is export { List.new(:items(@items)) }
