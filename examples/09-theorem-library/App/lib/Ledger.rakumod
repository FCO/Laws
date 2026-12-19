unit module Ledger;
use Parity;

# The app builds on Parity's routines; its laws use Parity's theorems.
sub pair-total(Int:D $a, Int:D $b --> Int:D) is export { twice($a) + twice($b) }

# handshakes among n + 1 people: tri(n)
sub handshakes(UInt:D $n --> UInt:D) is export { tri($n) }
