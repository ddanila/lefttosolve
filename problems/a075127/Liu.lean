import OMAReductions.R_oeis_a075127_R1_H2_R1
import Mathlib

/-!
Comparison with Chang Liu, Perfect powers in homogeneous prime cyclotomic
forms, Theorem 1.1. The input is the forward classification in the author's
VerifyStatement.lean, with the unused parameters of the first and third
families kept abstract.
-/
namespace CyclotomicComparison
open Finset OMA.R_oeis_a075127_R1_H2_R1

def form (p : ℕ) (x y : ℤ) : ℤ :=
  ∑ j ∈ Finset.range p, (-1 : ℤ)^j * x^(p-1-j) * y^j

def admissible (p : ℕ) (x y z : ℤ) (ε n : ℕ) : Prop :=
  Int.gcd x y = 1 ∧ x * y * (x+y) ≠ 0 ∧ form p x y = (p : ℤ)^ε * z^n

def Forward (eisenstein : ℤ → ℤ → ℤ → ℕ → ℕ → Prop) (family : ℤ → ℤ → ℤ → Prop) :=
  ∀ (p : ℕ) (x y z : ℤ) (ε n : ℕ), p.Prime → Odd p →
    (ε = 0 ∨ ε = 1) → 1 < n →
    admissible p x y z ε n →
      (p = 3 ∧ eisenstein x y z ε n) ∨
      (5 ≤ p ∧ ε = 0 ∧ ((x = 1 ∧ y = 1) ∨ (x = -1 ∧ y = -1)) ∧ z^n = 1) ∨
      (p = 5 ∧ n = 2 ∧ ε = 0 ∧ family x y z)

theorem comparison (m p : ℕ) : form p m (-1) = ((∑ j ∈ range p, m^j : ℕ) : ℤ) := by
  unfold form
  push_cast
  refine Eq.trans ?_ (sum_range_reflect (fun j => (m:ℤ)^j) p)
  apply sum_congr rfl
  intro j _
  rw [mul_right_comm, ← mul_pow]
  simp

variable {E : ℤ → ℤ → ℤ → ℕ → ℕ → Prop} {F : ℤ → ℤ → ℤ → Prop}

theorem exclude (L : Forward E F) {m p q ε : ℕ} (b : ℕ) (hm : 3 ≤ m)
    (hp : p.Prime) (ho : Odd p) (hp5 : 5 ≤ p) (hq : q.Prime) (hoq : Odd q)
    (hε : ε = 0 ∨ ε = 1) :
    (∑ j ∈ range p, m^j) ≠ p^ε*b^q := by
  intro eq
  have ha : admissible p m (-1) b ε q := by
    refine ⟨by simp, mul_ne_zero (mul_ne_zero (by omega) (by norm_num)) (by omega), ?_⟩
    rw [comparison,eq]
    push_cast
    rfl
  have cls := L _ _ _ _ _ _ hp ho hε hq.one_lt ha
  have hq' := Nat.odd_iff.mp hoq
  rcases cls with ⟨h,_⟩|⟨_,_,⟨u,_⟩|⟨u,_⟩,_⟩|⟨_,h,_⟩ <;> omega

theorem plain (L : Forward E F) : H3 := by
  intro p q m a b hp ho hq hoq _ hp5 ha _ _ _ _ hm
  have hm3 : 3 ≤ m := by have := Nat.one_le_pow q a ha; omega
  simpa only [pow_zero, one_mul] using
    (exclude L (ε:=0) b hm3 hp ho hp5 hq hoq (Or.inl rfl))

theorem twist (L : Forward E F) : H4 := by
  intro p q m a b hp ho hq hoq _ hp5 ha _ _ _ _ hm
  have hm3 : 3 ≤ m := by
    have := Nat.mul_le_mul (Nat.one_le_pow (q-1) p hp.pos) (Nat.one_le_pow q a ha)
    omega
  simpa only [pow_one] using (exclude L (ε:=1) b hm3 hp ho hp5 hq hoq (Or.inr rfl))

theorem sufficient (L : Forward E F) (x : OMA.R_oeis_a075127_R1.H1) (y : H1) (z : H2) :
    type_of% @OMA.S_oeis_a075127.main :=
  OMA.R_oeis_a075127_R1.main x (OMA.R_oeis_a075127_R1_H2_R1.main y z (plain L) (twist L))

#print axioms comparison
#print axioms exclude
#print axioms sufficient
end CyclotomicComparison
