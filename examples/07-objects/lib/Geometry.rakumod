unit module Geometry;

# Level 7: immutable classes, a role with a law, and an exact-class
# parameter.  Each class doing the role must establish the role's laws.

role Measured is export {
    method size(--> Int:D) { ... }
}

class Segment does Measured is export {
    has Int:D $.start is required;
    has Int:D $.length is required where * >= 0;    # an object invariant
    method size(--> Int:D) { $!length }
    method end(--> Int:D) { $!start + $!length }
}

class Box does Measured is export {
    has Int:D $.w is required where * >= 0;
    has Int:D $.h is required where * >= 0;
    method size(--> Int:D) { $!w * $!h }
    method grow(Int:D $d where * >= 0 --> Box:D) { Box.new(:w($!w + $d), :h($!h + $d)) }
}

class Delta does Measured is export {
    has Int:D $.a is required;
    has Int:D $.b is required;
    method size(--> Int:D) { $!b - $!a }    # bug: may be negative
}

sub box-size(Box:D $b where { .WHAT === Box } --> Int:D) is export { $b.size }
