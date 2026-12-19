unit module Lists;
use Laws::Types;

sub total(IntList $xs --> Int:D) is export {
    $xs.elems == 0 ?? 0 !! $xs[0] + total($xs[1..*])
}

sub palindrome(IntList $xs --> IntList) is export {
    (|$xs, |$xs.reverse)
}

sub increment-all(IntList $xs, Int:D $k --> IntList) is export {
    $xs.map(-> $x { $x + $k }).List
}

sub positives(IntList $xs --> IntList) is export {
    $xs.grep(* > 0).List
}

sub first-or-zero(IntList $xs --> Int:D) is export {
    $xs.elems > 0 ?? $xs[0] !! 0
}
