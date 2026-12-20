import Displacement

/-! Signed displacements at the exact base two scale. All cancellation
multipliers are retained, even when they are even. -/
namespace Dyadic263
open Finset Joint263

def scale (i : ℕ) : ℤ := 2 ^ 2 ^ i
def offset (b : ℕ → ℕ) (i : ℕ) : ℤ := b i - scale i
def error (u v : ℕ → ℕ) (i : ℕ) : ℤ := v i - scale i * u i

theorem square (i : ℕ) : scale (i+1) = scale i ^ 2 := by
  unfold scale
  rw [pow_succ (2:ℕ),pow_mul]

theorem nested {m i : ℕ} (le : m ≤ i) : scale m ∣ scale i :=
  pow_dvd_pow _ (Nat.pow_le_pow_right (by decide : 0 < 2) le)

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem numerator (i : ℕ) :
    (g i:ℤ)*u (i+1) = offset b i*u i - error u v i := by
  have e : (b i:ℤ)*u i = v i + (g i:ℤ)*u (i+1) := by exact_mod_cast (h.move i).2.1
  unfold offset error
  linear_combination -e

theorem update (i : ℕ) :
    (g i:ℤ)*error u v (i+1) =
      scale i^2*((u i:ℤ)-g i*(u (i+1):ℤ)) +
      scale i*(error u v i + offset b i*u i) + offset b i*error u v i := by
  have e : (b i:ℤ)*v i = g i*(v (i+1):ℤ) := by exact_mod_cast (h.move i).2.2
  unfold offset error
  rw [square]
  linear_combination -e

theorem transport {m n : ℕ} (le : m ≤ n) :
    (∏ i ∈ Ico m n, (g i:ℤ))*error u v n ≡
      (∏ i ∈ Ico m n, offset b i)*error u v m [ZMOD scale m] := by
  induction n, le using Nat.le_induction with
  | base => simp
  | succ n le ih =>
    have step : (g n:ℤ)*error u v (n+1) ≡ offset b n*error u v n [ZMOD scale m] := by
      apply Int.modEq_iff_dvd.mpr
      apply dvd_trans (nested le)
      refine ⟨-(scale n*((u n:ℤ)-g n*(u (n+1):ℤ)) + error u v n + offset b n*u n),?_⟩
      rw [update h]; ring
    rw [prod_Ico_succ_top le,prod_Ico_succ_top le,mul_assoc]
    refine (step.mul_left _).trans ?_
    rw [mul_left_comm,mul_comm _ (offset b n),mul_assoc]
    exact ih.mul_left _

theorem parity {m n : ℕ} (le : m ≤ n)
    (oddG : Odd (∏ i ∈ Ico m n, (g i:ℤ))) :
    Even (error u v n) ↔ Even ((∏ i ∈ Ico m n, offset b i)*error u v m) := by
  have z := (transport h le).of_dvd
    (show (2:ℤ) ∣ scale m from dvd_pow_self _ (by positivity))
  have eq := Int.modEq_iff_dvd.mp z
  rw [← even_iff_two_dvd,Int.even_sub,Int.even_mul] at eq
  simpa only [Int.even_mul, Int.not_even_iff_odd.mpr oddG, false_or] using eq.symm

#print axioms numerator
#print axioms update
#print axioms transport
#print axioms parity
end Dyadic263
