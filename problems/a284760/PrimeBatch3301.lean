import PrimeBatch3109
-- Generate this dependency with generate_prime_range.py 3110 3301 OUTPUT --batch-size 2.
import PrimeRange3110_3301

namespace OMA.A284760

open Finset

/-- The next shortlist batch extends the prime-factor exclusion through 3301. -/
theorem not_quartic_zero_of_prime_dvd_up_to_3301 (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hbound : p ≤ 3301) (hpn : p ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases h : p ≤ 3109
  · exact not_quartic_zero_of_prime_dvd_up_to_3109 n p hn ho hp h hpn
  · exact PrimeRange3110_3301.excluded n p hn ho (by omega) hbound hpn

set_option maxRecDepth 8192 in
/-- Every odd composite below 3307² fails the quartic test. -/
theorem not_quartic_zero_of_composite_lt_3307_sq (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hcomp : ¬ n.Prime) (hbound : n < 3307 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_cutoff_sq n 3307 hn ho hcomp hbound
  intro p hp h5 hlt hpn
  have hbound' : p ≤ 3301 := by
    by_contra! h
    have hgap : ∀ q : Fin 5, ¬ (3302 + q.val).Prime := by decide +kernel
    have heq : 3302 + (p - 3302) = p := by omega
    exact hgap ⟨p - 3302, by omega⟩ (heq.symm ▸ hp)
  let : Fact p.Prime := ⟨hp⟩
  exact not_quartic_zero_of_prime_dvd_up_to_3301 n p hn ho h5 hbound' hpn

end OMA.A284760
