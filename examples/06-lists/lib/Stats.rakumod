unit module Stats;
use Laws::Types;

# Level 6: finite lists (IntList: a defined, eager List of Int:D values).

sub total(IntList $xs --> Int:D) is export { $xs.sum }

sub doubled(IntList $xs --> IntList) is export { $xs.map(* * 2).List }

sub positives(IntList $xs --> IntList) is export { $xs.grep(* > 0).List }

sub prepend-zero(IntList $xs --> IntList) is export { (0, |$xs) }

sub concat(IntList $a, IntList $b --> IntList) is export { (|$a, |$b) }

sub first-or(IntList $xs, Int:D $default --> Int:D) is export {
    $xs.elems > 0 ?? $xs[0] !! $default
}
