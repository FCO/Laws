; Q: ADT lists + define-fun-rec foundation functions + defunctionalized lambdas:
;    can Z3 discharge the obligations M5 needs (with induction done by the verifier)?
(set-option :timeout 10000)
(declare-datatypes ((List.Int 0)) (((List.Int.nil) (List.Int.cons (List.Int.hd Int) (List.Int.tl List.Int)))))
(define-fun-rec elems ((a List.Int)) Int (ite (= a List.Int.nil) 0 (+ 1 (elems (List.Int.tl a)))))
(define-fun-rec app ((a List.Int) (b List.Int)) List.Int (ite (= a List.Int.nil) b (List.Int.cons (List.Int.hd a) (app (List.Int.tl a) b))))
(define-fun-rec rev ((a List.Int)) List.Int (ite (= a List.Int.nil) List.Int.nil (app (rev (List.Int.tl a)) (List.Int.cons (List.Int.hd a) List.Int.nil))))
(define-fun-rec sum ((a List.Int)) Int (ite (= a List.Int.nil) 0 (+ (List.Int.hd a) (sum (List.Int.tl a)))))
; defunctionalized lambda: -> $x { $x + k } captured k
(define-fun-rec map.1 ((k Int) (a List.Int)) List.Int (ite (= a List.Int.nil) List.Int.nil (List.Int.cons (+ (List.Int.hd a) k) (map.1 k (List.Int.tl a)))))
(declare-const xs List.Int) (declare-const h Int) (declare-const t List.Int) (declare-const k Int)
; 1. palindrome law using facts rev-app and rev-rev (as the verifier would supply them)
(push)
(assert (forall ((a List.Int) (b List.Int)) (= (rev (app a b)) (app (rev b) (rev a)))))
(assert (forall ((a List.Int)) (= (rev (rev a)) a)))
(assert (not (= (rev (app xs (rev xs))) (app xs (rev xs)))))
(check-sat) ; expect unsat
(pop)
; 2. induction step for elems(map.1 k xs) = elems xs
(push)
(assert (= (elems (map.1 k t)) (elems t)))
(assert (not (= (elems (map.1 k (List.Int.cons h t))) (elems (List.Int.cons h t)))))
(check-sat) ; expect unsat
(pop)
; 3. induction step for sum(map.1 k xs) = sum xs + k * elems xs
(push)
(assert (= (sum (map.1 k t)) (+ (sum t) (* k (elems t)))))
(assert (not (= (sum (map.1 k (List.Int.cons h t))) (+ (sum (List.Int.cons h t)) (* k (elems (List.Int.cons h t)))))))
(check-sat) ; expect unsat
(pop)
; 4. counterexample for a false law: rev xs = xs
(push)
(assert (not (= (rev xs) xs)))
(check-sat) ; expect sat
(get-value (xs))
(pop)
; 5. elems is non-negative needs induction; check that the base and step are trivial
(push)
(assert (>= (elems t) 0))
(assert (not (>= (elems (List.Int.cons h t)) 0)))
(check-sat) ; expect unsat
(pop)
