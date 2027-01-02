import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

-- Credit: @physbuzz
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e8269de42aba850311f22961b68808c37f59456a/reductions/oeis-a082871.R1.lean
-- Only the valuation rule, Bertrand cutoff and small cases are needed.
namespace FactorialSquares

lemma once_dvd {p x : ℕ} (hp : p.Prime) (hlo : p ≤ x) (hhi : x < 2*p) :
    x.factorial.factorization p = 1 := by
  have s : x < p ^ 2 := by nlinarith [hp.two_le, Nat.mul_le_mul_right p hp.two_le]
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow (by omega : x ≠ 0) s)]
  simp only [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, pow_one]
  exact Nat.div_eq_of_lt_le (by simpa using hlo) (by simpa [Nat.mul_comm] using hhi)

lemma not_large {x y p : ℕ} (hp : p.Prime) (hlo : p ≤ x) (hhi : x < 2*p)
    (hxy : x ≤ y) (sq : IsSquare (x.factorial+y.factorial)) : y < 2*p := by
  by_contra! hy
  have divx : p ∣ x.factorial := Nat.dvd_factorial hp.pos hlo
  have divy : p ∣ y.factorial := Nat.dvd_factorial hp.pos (hlo.trans hxy)
  obtain ⟨z,hz⟩ := sq
  have dp : p ∣ z*z := hz ▸ dvd_add divx divy
  have dz : p ∣ z := (hp.dvd_mul.mp dp).elim id id
  have dd : p^2 ∣ x.factorial+y.factorial := by simpa [hz,pow_two] using mul_dvd_mul dz dz
  have yy : p^2 ∣ y.factorial := by
    have hp' : p ∣ p.factorial := Nat.dvd_factorial hp.pos le_rfl
    exact (show p^2 ∣ p.factorial * p.factorial by simpa [pow_two] using mul_dvd_mul hp' hp').trans
      ((Nat.factorial_mul_factorial_dvd_factorial_add p p).trans (Nat.factorial_dvd_factorial (by omega)))
  have ddx : p^2 ∣ x.factorial := (Nat.dvd_add_iff_left yy).mpr dd
  have v := (hp.pow_dvd_iff_le_factorization x.factorial_ne_zero).mp ddx
  rw [once_dvd hp hlo hhi] at v
  omega

lemma bertrand_bound {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) (sq : IsSquare (x.factorial+y.factorial)) : y < 2*x := by
  obtain ⟨p,hp,ha,hb⟩ := Nat.exists_prime_lt_and_le_two_mul (x/2) (by omega)
  have t := not_large hp (by omega : p ≤ x) (by omega : x < 2*p) hxy sq
  omega

lemma small {x y : ℕ} (lo : 2 ≤ x) (hi : x ≤ 10) (le : x ≤ y)
    (sq : IsSquare (x.factorial+y.factorial)) : (x=2 ∧ y=2) ∨ (x=4 ∧ y=5) := by
  have b := bertrand_bound lo le sq
  have lim : y < 20 := by omega
  have checked : ∀ a : Fin 11, ∀ b : Fin 20, 2 ≤ a.val → a.val ≤ b.val →
      IsSquare (a.val.factorial+b.val.factorial) → (a.val=2 ∧ b.val=2) ∨ (a.val=4 ∧ b.val=5) := by
    decide +kernel
  exact checked ⟨x,by omega⟩ ⟨y,lim⟩ lo le sq

end FactorialSquares
