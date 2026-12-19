unit module Greet;
use Laws::Types;

sub greet(AsciiStr $name --> AsciiStr) is export { "Hello, " ~ $name ~ "!" }
sub pad(AsciiStr $s, Nat:D $k --> AsciiStr) is export { $k == 0 ?? $s !! pad(" " ~ $s, $k - 1) }
sub tag(AsciiStr $k, Int:D $v --> AsciiStr) is export { $k ~ "=" ~ $v }
sub initial(AsciiStr $s where *.chars > 0 --> AsciiStr) is export { $s.substr(0, 1) }
