#| Trusted collection types for verified code.
#|
#| THIS FILE IS PART OF THE TRUSTED COMPUTING BASE.  The verifier interprets
#| a parameter (or return) of type IntList / BoolList as "a finite, eager,
#| immutable List whose elements are exactly Int (resp. Bool) and defined".
#| The subset checks below are ordinary Raku code that Rakudo runs when a
#| value is bound, so the assumption is enforced by the language itself.
#| The verifier recognises these types by object identity: a look-alike
#| subset declared elsewhere is not interpreted.
#| See experiments/m5/NOTES.md for why `Int:D @xs` is not such a type.
unit module Laws::Types;

sub exact-list(Mu \l, Mu \elem --> Bool) {
    return False unless l.defined && l.WHAT =:= List;
    return False if l.is-lazy;
    for l.list -> Mu \e {
        return False unless e.defined && e.WHAT =:= elem;
    }
    True
}

our sub is-int-list(Mu \l --> Bool) is export { exact-list(l, Int) }
our sub is-bool-list(Mu \l --> Bool) is export { exact-list(l, Bool) }

subset IntList of List is export where { is-int-list($_) };
subset BoolList of List is export where { is-bool-list($_) };
our sub is-fatrat-list(Mu \l --> Bool) is export { exact-list(l, FatRat) }
our sub is-num-list(Mu \l --> Bool) is export { exact-list(l, Num) }
#| Strings whose graphemes are single code points, so that Raku's .chars,
#| substr and concatenation agree with SMT-LIB strings (sequences of code
#| points): ASCII without "\r" ("\r\n" is one grapheme in Raku; any
#| non-ASCII character may combine with its neighbours).  M9.
our sub is-ascii-str(Mu \s --> Bool) is export {
    so s.defined && s.WHAT =:= Str && !s.ords.first({ $_ > 0x7F || $_ == 0x0D }).defined
}
subset AsciiStr of Str is export where { is-ascii-str($_) };
our sub is-str-list(Mu \l --> Bool) is export { exact-list(l, Str) && so l.list.map(&is-ascii-str).all }
subset StrList of List is export where { is-str-list($_) };
#| Hashes (M9): exactly Hash (not Map, not an object or typed hash), every
#| key an AsciiStr, every value defined and exactly of the value type.  The
#| verifier never mutates them (mutation of a hash parameter would be
#| visible to the caller) and only uses operations that do not depend on
#| the iteration order.
sub exact-hash(Mu \h, Mu \val --> Bool) {
    return False unless h.defined && h.WHAT =:= Hash;
    for h.pairs -> \p {
        return False unless is-ascii-str(p.key);
        my \v = p.value;
        return False unless v.defined && v.WHAT =:= val && (val !=:= Str || is-ascii-str(v));
    }
    True
}
our sub is-int-hash(Mu \h --> Bool) is export { exact-hash(h, Int) }
our sub is-str-hash(Mu \h --> Bool) is export { exact-hash(h, Str) }
our sub is-bool-hash(Mu \h --> Bool) is export { exact-hash(h, Bool) }
subset IntHash of Hash is export where { is-int-hash($_) };
subset StrHash of Hash is export where { is-str-hash($_) };
subset BoolHash of Hash is export where { is-bool-hash($_) };
#| Lists of exact rationals and of IEEE doubles (M9).
subset FatRatList of List is export where { is-fatrat-list($_) };
subset NumList of List is export where { is-num-list($_) };

#| Arrays (M9), read-only in verified code: exactly Array, eager, no holes,
#| every element defined and exactly Int (resp. Bool).  The verifier
#| rejects every mutation (push, element assignment, ...) in analysed
#| code, so within it an IntArray is a value: aliasing is unobservable.
sub exact-array(Mu \a, Mu \elem --> Bool) {
    return False unless a.defined && a.WHAT =:= Array;
    return False if a.is-lazy;
    for ^a.elems -> $i {
        return False unless a[$i]:exists;
        my \e = a[$i];
        return False unless e.defined && e.WHAT =:= elem;
    }
    True
}
our sub is-int-array(Mu \a --> Bool) is export { exact-array(a, Int) }
our sub is-bool-array(Mu \a --> Bool) is export { exact-array(a, Bool) }
subset IntArray of Array is export where { is-int-array($_) };
subset BoolArray of Array is export where { is-bool-array($_) };

#| The natural numbers 0, 1, 2, ...  (Like CORE UInt; the verifier reads
#| Nat:D $n as an Int with the premise $n >= 0, and natural-number
#| induction on it needs no further premise.)
subset Nat of Int is export where * >= 0;
