; Run with z3 crossing.smt2. Expected output: unsat, unsat, unsat, sat.
; These are local arithmetic checks only. They assume the indicated
; bounds and do not test convergence or the CRT argument.
(declare-const y Real)
(declare-const v Real)
(declare-const C Real)
(declare-const B Real)
(declare-const R Real)
(declare-const t Real)
(declare-const x Real)

; Clear the positive denominator in the error identity.
(push)
(assert (> v 0))
(assert (not (= (* y y) (+ (* v (- (* 2 y) v)) (* (- v y) (- v y))))))
(check-sat)
(pop)

; A single upward crossing lands in the forbidden interval.
(push)
(assert (< y (+ t (* 2 B) C)))
(assert (>= v (+ t (* 2 B) (* 2 C))))
(assert (<= (- v y) (+ C B)))
(assert (= x (+ (- (* 2 y) v) R)))
(assert (and (>= R 0) (<= R 1)))
(assert (or (< x t) (> x (+ t (* 2 B) 1))))
(check-sat)
(pop)

; With the slope's integer part subtracted, no integer difference fits.
(declare-const u Real)
(declare-const w Real)
(declare-const e Real)
(declare-const S Real)
(declare-const d Int)
(assert (and (<= u 0) (<= v 0) (>= w 0)))
(assert (and (<= (- v u) e) (<= (- w v) e)))
(assert (and (>= R 0) (>= S 0)))
(assert (= (to_real d) (+ (/ 3.0 5.0) (* 3 v) (- w) (* (- 2) u) S (- R))))
(push)
(assert (< (+ (* 3 e) R) (/ 3.0 5.0)))
(assert (< (+ (* 2 e) S) (/ 2.0 5.0)))
(check-sat)
(pop)

; Control: at e = 1/5 the weak, closed version admits an integer.
(assert (= e (/ 1.0 5.0)))
(assert (= R 0))
(assert (= S 0))
(check-sat)
