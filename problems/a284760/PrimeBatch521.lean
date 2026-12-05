import PrimeBatch257
-- Generate this dependency with generate_prime_range.py 258 521 OUTPUT.
import PrimeRange258_521

namespace OMA.A284760

open Finset

/-- The second shortlist batch extends the prime-factor exclusion through 521. -/
theorem not_quartic_zero_of_prime_dvd_up_to_521 (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hbound : p ≤ 521) (hpn : p ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases h : p ≤ 257
  · exact not_quartic_zero_of_prime_dvd_up_to_257 n p hn ho hp h hpn
  · exact PrimeRange258_521.excluded n p hn ho (by omega) hbound hpn

/-- A prime exclusion below a cutoff gives a composite exclusion below its square. -/
theorem not_quartic_zero_of_composite_lt_cutoff_sq (n cutoff : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < cutoff ^ 2)
    (hexclude : ∀ p, p.Prime → 5 ≤ p → p < cutoff → p ∣ n →
      ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  intro hd
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hpn : p ∣ n := Nat.minFac_dvd n
  have h5 := ((prime_obstructions_of_quartic_zero n (by omega) ho hd).2 p hp hpn).1
  have hsq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
  have hlt : p < cutoff := by
    by_contra! h
    exact (not_le_of_gt hbound) ((Nat.pow_le_pow_left h 2).trans hsq)
  exact hexclude p hp h5 hlt hpn hd

/-- Every odd composite below 523² fails the quartic test. -/
theorem not_quartic_zero_of_composite_lt_523_sq (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hcomp : ¬ n.Prime) (hbound : n < 523 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_cutoff_sq n 523 hn ho hcomp hbound
  intro p hp h5 hlt hpn
  have hodd := hp.odd_of_ne_two (by omega)
  rw [Nat.odd_iff] at hodd
  let : Fact p.Prime := ⟨hp⟩
  exact not_quartic_zero_of_prime_dvd_up_to_521 n p hn ho h5 (by omega) hpn

end OMA.A284760
