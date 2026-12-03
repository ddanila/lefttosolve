import Mathlib

namespace A182167

theorem cassini (R : Type*) [CommRing R] (n : ℕ) :
    (Nat.fib (n + 1) : R)^2 - (Nat.fib n : R) * (Nat.fib (n + 1) : R) -
      (Nat.fib n : R)^2 = (-1 : R)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n.succ + 1 = n + 2 by omega, Nat.fib_add_two, Nat.cast_add, pow_succ]
    linear_combination -ih

def stepMatrix (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; 1, 1]

theorem stepMatrix_pow (R : Type*) [CommRing R] (n : ℕ) :
    stepMatrix R ^ (n + 1) =
      !![(Nat.fib n : R), (Nat.fib (n + 1) : R);
        (Nat.fib (n + 1) : R), (Nat.fib (n + 2) : R)] := by
  induction n with
  | zero => simp [stepMatrix]
  | succ n ih =>
    rw [show n.succ + 1 = (n + 1) + 1 by omega, pow_succ, ih, stepMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two]

end A182167
