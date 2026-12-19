unit module Edge;
sub infix:<+>(Int $a, Int $b) is export { 42 }
sub plus(Int:D $a, Int:D $b --> Int:D) is export { $a + $b }
