unit module Split;

# Level 11: exact money arithmetic with FatRat.  (A Rat would silently turn
# into a floating-point Num once a denominator exceeds 64 bits, so the
# verifier rejects Rat and models FatRat exactly.)

sub per-person(FatRat:D $bill, Int:D $people where * > 0 --> FatRat:D) is export { $bill / $people }

sub with-tip(FatRat:D $bill, Int:D $percent where * >= 0 --> FatRat:D) is export {
    $bill + $bill * FatRat.new($percent, 100)
}

sub cents(FatRat:D $amount --> Int:D) is export { ($amount * 100).floor }
