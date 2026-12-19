; div/mod identity (floor semantics as in Laws::Semantics), b != 0
(set-option :produce-proofs true)
(set-logic ALL)
(declare-const a Int)
(declare-const b Int)
(assert (not (= b 0)))
(assert (not (= a (+ (* b (div a b)) (mod a b)))))
(check-sat)
(get-proof)
