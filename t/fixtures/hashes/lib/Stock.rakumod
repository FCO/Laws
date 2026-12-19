unit module Stock;
use Laws::Types;

#| Add $n units of $item (a new inventory; the given one is unchanged).
sub add(IntHash $inv, AsciiStr $item, Int:D $n --> IntHash) is export {
    %(|$inv, $item => ($inv{$item}:exists ?? $inv{$item} + $n !! $n))
}
sub count(IntHash $inv, AsciiStr $item --> Int:D) is export { $inv{$item}:exists ?? $inv{$item} !! 0 }
sub combine(IntHash $a, IntHash $b --> IntHash) is export { %(|$a, |$b) }
sub label(StrHash $names, AsciiStr $id --> AsciiStr) is export { $names{$id}:exists ?? $names{$id} !! "?" ~ $id }
