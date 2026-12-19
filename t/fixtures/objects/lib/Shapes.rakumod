unit module Shapes;
use Laws::Types;

#| Anything with an area; the role's law is verified for every class doing it.
role Shape is export {
    method area(--> Int:D) { ... }
    method double-area(--> Int:D) { 2 * self.area }
}

class Rect does Shape is export {
    has Int:D $.w is required where * >= 0;
    has Int:D $.h is required where * >= 0;
    method area(--> Int:D) { $!w * $!h }
    method scaled(Int:D $k where * >= 0 --> Rect:D) { Rect.new(:w($!w * $k), :h($!h * $k)) }
    method is-square(--> Bool:D) { $!w == $!h }
}

class Square does Shape is export {
    has Int:D $.side is required where * >= 0;
    method area(--> Int:D) { $!side * $!side }
    method as-rect(--> Rect:D) { Rect.new(:w($!side), :h($!side)) }
}

#| A buggy shape: its area can be negative.
class Strip does Shape is export {
    has Int:D $.len is required;
    has Int:D $!width = 2;
    method area(--> Int:D) { $!len * $!width }
}

class Point is export {
    has Int:D $.x is required;
    has Int:D $.y = 0;
    method norm1(--> Int:D) { $!x.abs + $!y.abs }
    method moved(Int:D $dx --> Point:D) { Point.new(:x($!x + $dx), :$!y) }
    method !twice-x(--> Int:D) { 2 * $!x }
    method sum-twice(--> Int:D) { self!twice-x + 2 * $.y }
}

#| A mutable attribute: reading it is in the subset (D-040); a method
#| assigning to it (mutating self) is not.
class Counter is export {
    has Int:D $.n is rw = 0;
    method bumped(--> Int:D) { $!n + 1 }
    method bump(--> Int:D) { $!n = $!n + 1; $!n }
}

#| Inheritance: outside the subset.
class Point3 is Point is export {
    has Int:D $.z = 0;
}

#| Custom construction: outside the subset.
class Odd is export {
    has Int:D $.v is required;
    submethod TWEAK() { }
}

sub origin-distance(Int:D $x, Int:D $y --> Int:D) is export { Point.new(:$x, :$y).norm1 }
