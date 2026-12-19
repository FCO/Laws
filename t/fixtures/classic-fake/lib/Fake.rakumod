unit module Fake;
# a look-alike Nat that admits negative numbers
subset Nat of Int is export where * > -100;
sub id(Nat:D $n --> Int:D) is export { $n }
