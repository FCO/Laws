; Q: which encoding lets Z3 discharge induction steps for reverse/concat?
; Encoding A: algebraic datatype with recursive functions by cases.
(set-option :timeout 10000)
(declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))
(define-fun-rec app ((a L) (b L)) L (ite ((_ is nil) a) b (cons (hd a) (app (tl a) b))))
(define-fun-rec rev ((a L)) L (ite ((_ is nil) a) nil (app (rev (tl a)) (cons (hd a) nil))))
(define-fun-rec len ((a L)) Int (ite ((_ is nil) a) 0 (+ 1 (len (tl a)))))
(declare-const h Int) (declare-const t L) (declare-const ys L) (declare-const zs L)
; step of app-assoc: IH for t
(push)
(assert (= (app (app t ys) zs) (app t (app ys zs))))
(assert (not (= (app (app (cons h t) ys) zs) (app (cons h t) (app ys zs)))))
(check-sat) ; A1 expect unsat
(pop)
; step of rev-app with IH and app-assoc + app-nil as facts
(push)
(assert (forall ((a L) (b L) (c L)) (= (app (app a b) c) (app a (app b c)))))
(assert (forall ((a L)) (= (app a nil) a)))
(assert (= (rev (app t ys)) (app (rev ys) (rev t))))
(assert (not (= (rev (app (cons h t) ys)) (app (rev ys) (rev (cons h t))))))
(check-sat) ; A2 expect unsat
(pop)
; Encoding B: Seq theory
(define-fun-rec srev ((s (Seq Int))) (Seq Int)
  (ite (= (seq.len s) 0) (as seq.empty (Seq Int)) (seq.++ (srev (seq.extract s 1 (- (seq.len s) 1))) (seq.unit (seq.nth s 0)))))
(declare-const st (Seq Int)) (declare-const sy (Seq Int))
(push)
(assert (= (srev (seq.++ st sy)) (seq.++ (srev sy) (srev st))))
(assert (not (= (srev (seq.++ (seq.++ (seq.unit h) st) sy)) (seq.++ (srev sy) (srev (seq.++ (seq.unit h) st))))))
(check-sat) ; B1 expect unsat
(pop)
