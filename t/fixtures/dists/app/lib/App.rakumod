unit module App;
use Geo;
use Tri;
sub area-plus(Int:D $x, UInt:D $n --> Int:D) is export { sq($x) + 2 * tri($n) }
