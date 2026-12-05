import PrimeBatch2203
-- Generate this dependency with generate_prime_range.py 2204 2399 OUTPUT --batch-size 2.
import PrimeRange2204_2399

namespace OMA.A284760

open Finset

/-- The next shortlist batch extends the prime-factor exclusion through 2399. -/
theorem not_quartic_zero_of_prime_dvd_up_to_2399 (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hbound : p ≤ 2399) (hpn : p ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases h : p ≤ 2203
  · exact not_quartic_zero_of_prime_dvd_up_to_2203 n p hn ho hp h hpn
  · exact PrimeRange2204_2399.excluded n p hn ho (by omega) hbound hpn

/-- Every odd composite below 2411² fails the quartic test. -/
theorem not_quartic_zero_of_composite_lt_2411_sq (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hcomp : ¬ n.Prime) (hbound : n < 2411 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_cutoff_sq n 2411 hn ho hcomp hbound
  intro p hp h5 hlt hpn
  have hbound' : p ≤ 2399 := by
    by_contra! h
    have hgap : ∀ q : Fin 11, ¬ (2400 + q.val).Prime := by decide +kernel
    have heq : 2400 + (p - 2400) = p := by omega
    exact hgap ⟨p - 2400, by omega⟩ (heq.symm ▸ hp)
  let : Fact p.Prime := ⟨hp⟩
  exact not_quartic_zero_of_prime_dvd_up_to_2399 n p hn ho h5 hbound' hpn

end OMA.A284760

