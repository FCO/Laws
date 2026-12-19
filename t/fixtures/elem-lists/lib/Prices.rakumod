unit module Prices;
use Laws::Types;

sub doubled(FatRatList $xs --> FatRatList) is export { $xs.map({ $_ * 2 }).List }
sub halves(NumList $xs --> NumList) is export { $xs.map({ $_ / 2e0 }).List }
sub positive(FatRatList $xs --> FatRatList) is export { $xs.grep({ $_ > 0 }).List }
