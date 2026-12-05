import PrimeBatch2903
-- Generate this dependency with generate_prime_range.py 2904 3109 OUTPUT --batch-size 2.
import PrimeRange2904_3109

namespace OMA.A284760

open Finset

/-- The next shortlist batch extends the prime-factor exclusion through 3109. -/
theorem not_quartic_zero_of_prime_dvd_up_to_3109 (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hbound : p ≤ 3109) (hpn : p ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases h : p ≤ 2903
  · exact not_quartic_zero_of_prime_dvd_up_to_2903 n p hn ho hp h hpn
  · exact PrimeRange2904_3109.excluded n p hn ho (by omega) hbound hpn

set_option maxRecDepth 8192 in
/-- Every odd composite below 3119² fails the quartic test. -/
theorem not_quartic_zero_of_composite_lt_3119_sq (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hcomp : ¬ n.Prime) (hbound : n < 3119 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_cutoff_sq n 3119 hn ho hcomp hbound
  intro p hp h5 hlt hpn
  have hbound' : p ≤ 3109 := by
    by_contra! h
    have hgap : ∀ q : Fin 9, ¬ (3110 + q.val).Prime := by decide +kernel
    have heq : 3110 + (p - 3110) = p := by omega
    exact hgap ⟨p - 3110, by omega⟩ (heq.symm ▸ hp)
  let : Fact p.Prime := ⟨hp⟩
  exact not_quartic_zero_of_prime_dvd_up_to_3109 n p hn ho h5 hbound' hpn

end OMA.A284760
