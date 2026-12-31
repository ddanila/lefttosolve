import OMAReductions.R_oeis_a282342_R2

/-!
Lehmann, arXiv:2606.04677, proof of Theorem 1 on page 73.
The paper uses a power of ten with integer exponent floor(2n/9).
The published analytic result is the explicit premise here.
-/
namespace PrimeDigitSumComparison
open OMA.R_oeis_a282342_R2

def Tail (M : ℕ) : Prop :=
  ∀ n : ℕ, M ≤ n → n.Coprime 9 →
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).sum = n ∧ p ≤ 10 ^ (2 * n / 9)

theorem power_bound {n p : ℕ} (h : p ≤ 10 ^ (2 * n / 9)) : p ^ 9 ≤ 10 ^ (2 * n) := by
  calc
    p ^ 9 ≤ (10 ^ (2 * n / 9)) ^ 9 := Nat.pow_le_pow_left h 9
    _ = 10 ^ (2 * n / 9 * 9) := (pow_mul _ _ _).symm
    _ ≤ 10 ^ (2 * n) := Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)

theorem compare (M : ℕ) (upper : M ≤ 177843590339381623423137292296355)
    (tail : Tail M) : H2 := by
  intro n hn hcoprime
  obtain ⟨p, hp, hs, h⟩ := tail n (upper.trans hn) hcoprime
  have large : p ≤ 10 ^ (2 * n) :=
    h.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _))
  exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hp.two_le, large⟩, power_bound h, hp, hs⟩⟩

#print axioms power_bound
#print axioms compare
end PrimeDigitSumComparison
