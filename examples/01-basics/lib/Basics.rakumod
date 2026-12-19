unit module Basics;

sub double(Int:D $x --> Int:D) is export { $x * 2 }
sub square(Int:D $x --> Int:D) is export { $x * $x }
sub average-floor(Int:D $a, Int:D $b --> Int:D) is export { ($a + $b) div 2 }
sub is-even(Int:D $x --> Bool:D) is export { $x %% 2 }
