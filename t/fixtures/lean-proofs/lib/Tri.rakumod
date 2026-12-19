unit module Tri;
use Laws::Types;
sub rev-acc(IntList $xs, IntList $acc --> IntList) is export {
    $xs.elems == 0 ?? $acc !! rev-acc($xs[1..*].List, ($xs[0], |$acc))
}
