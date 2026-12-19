unit module Seqs;
use Laws::Types;

sub rev(IntList $xs --> IntList) is export { $xs.reverse.List }
sub cat(IntList $xs, IntList $ys --> IntList) is export { (|$xs, |$ys).List }
