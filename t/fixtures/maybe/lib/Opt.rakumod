unit module Opt;
sub or-zero(Int $x --> Int:D) is export { $x // 0 }
sub inc-def(Int $x --> Int:D) is export { $x.defined ?? $x + 1 !! 0 }
sub bad-inc(Int $x --> Int:D) is export { $x + 1 }
sub is-undef(Int:U $x --> Bool:D) is export { !$x.defined }
sub twice(Int $x --> Int:D) is export { or-zero($x) * 2 }
sub pass-def(Int:D $y --> Int:D) is export { or-zero($y) }
sub num-or(Num $x --> Num:D) is export { $x // 1e0 }
sub plain-ret(Int:D $x --> Int) is export { $x + 1 }
sub what(Int $x --> Bool:D) is export { $x.WHAT === Int }
sub with-it(Int $x --> Int:D) is export { with $x { $_ } else { 0 } }
sub str-any(Str $s --> Str:D) is export { $s // '' }
sub ret-u(Int:D $x --> Int:U) is export { $x }
sub sign(Int:D $x --> Int:D) is export { if $x > 0 { 1 } elsif $x < 0 { -1 } else { 0 } }
sub or-default(Int $x, Int:D $d --> Int:D) is export { with $x { $_ } else { $d } }
sub no-default(Int $x --> Int:D) is export { without $x { 0 } }
sub succ-or-zero(Int $x --> Int:D) is export { with $x { return $_ + 1 } else { 0 } }
sub no-else(Int:D $x --> Int:D) is export { if $x > 0 { 1 } }
sub pointy(Int $x --> Int:D) is export { with $x -> $v { $v } else { 0 } }
