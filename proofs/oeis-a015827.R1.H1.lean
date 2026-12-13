import OMAReductions.R_oeis_a015827_R1
import Mathlib

open ArithmeticFunction

namespace ShiftNine

-- Eliminate both large prime factors from the remainder.
private theorem rigidity {c d p q : ℕ} (hc : 0 < c) (hq : 1 < q)
    (heq : c * p + 9 = d * q)
    (hsmall : sigma 1 c * Nat.dist (c + d) 9 < q - 1)
    (hdiv : d.totient * (q - 1) ∣ sigma 1 c * (p + 1)) :
    c + d = 9 := by
  let s := sigma 1 c
  have hs : 0 < s := sigma_pos _ _ hc.ne'
  have h₁ : q - 1 ∣ s * (c * (p + 1)) := by
    rw [mul_left_comm]
    exact dvd_mul_of_dvd_right ((dvd_mul_left _ _).trans hdiv) _
  have h₂ : q - 1 ∣ s * (d * (q - 1)) := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hid : c * (p + 1) + 9 = d * (q - 1) + (c + d) := by
    nlinarith [show d * (q - 1) + d = d * q by
      rw [← Nat.mul_succ, show (q - 1).succ = q by omega]]
  have rem : q - 1 ∣ s * Nat.dist (c + d) 9 := by
    rcases le_total (c + d) 9 with h | h
    · rw [Nat.dist_eq_sub_of_le h, show 9 - (c+d) = d * (q-1) - c * (p+1) by omega,
        Nat.mul_sub]
      exact Nat.dvd_sub h₂ h₁
    · rw [Nat.dist_eq_sub_of_le_right h, show c+d - 9 = c * (p+1) - d * (q-1) by omega,
        Nat.mul_sub]
      exact Nat.dvd_sub h₁ h₂
  by_contra h
  have pos : 0 < Nat.dist (c + d) 9 := by unfold Nat.dist; omega
  exact hsmall.not_ge (Nat.le_of_dvd (Nat.mul_pos hs pos) rem)

private theorem small_table {c d : ℕ} (hc : 0 < c) (hd : 0 < d) (hs : c + d = 9) :
    (c * d.totient ∣ sigma 1 c * d ↔
      (c = 1 ∧ d = 8) ∨ (c = 3 ∧ d = 6) ∨ (c = 6 ∧ d = 3)) := by
  rw [sigma_one_apply, show d = 9 - c by omega]
  have h : c ≤ 8 := by omega
  interval_cases c <;> decide

end ShiftNine

open ShiftNine in
theorem OMA.solution : OMA.R_oeis_a015827_R1.H1 := by
  intro c d p q hc hd hp hq hcp hdq heq hsmall
  have sp : sigma 1 p = p + 1 := by
    simpa [Finset.sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) hp
  rw [heq, Nat.totient_mul hdq, Nat.totient_prime hq,
    isMultiplicative_sigma.map_mul_of_coprime hcp, sp]
  have cancel (h : c + d = 9) :
      (d.totient * (q - 1) ∣ sigma 1 c * (p + 1) ↔ c * d.totient ∣ sigma 1 c * d) := by
    have hline : c * (p + 1) = d * (q - 1) := by
      rw [Nat.mul_sub, mul_one, mul_add, mul_one]
      omega
    rw [← Nat.mul_dvd_mul_iff_left hc, ← mul_assoc c, mul_left_comm c (sigma 1 c),
      hline, ← mul_assoc, Nat.mul_dvd_mul_iff_right (Nat.sub_pos_of_lt hq.one_lt)]
  constructor
  · intro hdiv
    have h := rigidity hc hq.one_lt heq hsmall hdiv
    exact (small_table hc hd h).mp ((cancel h).mp hdiv)
  · intro pair
    have h : c + d = 9 := by omega
    exact (cancel h).mpr ((small_table hc hd h).mpr pair)
