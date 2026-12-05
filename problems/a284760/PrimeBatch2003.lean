import PrimeBatch1801
-- Generate this dependency with generate_prime_range.py 1802 2003 OUTPUT --batch-size 3.
import PrimeRange1802_2003

namespace OMA.A284760

open Finset

/-- The ninth shortlist batch extends the prime-factor exclusion through 2003. -/
theorem not_quartic_zero_of_prime_dvd_up_to_2003 (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hbound : p ≤ 2003) (hpn : p ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases h : p ≤ 1801
  · exact not_quartic_zero_of_prime_dvd_up_to_1801 n p hn ho hp h hpn
  · exact PrimeRange1802_2003.excluded n p hn ho (by omega) hbound hpn

/-- Every odd composite below 2011² fails the quartic test. -/
theorem not_quartic_zero_of_composite_lt_2011_sq (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hcomp : ¬ n.Prime) (hbound : n < 2011 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_cutoff_sq n 2011 hn ho hcomp hbound
  intro p hp h5 hlt hpn
  have hbound' : p ≤ 2003 := by
    by_contra! h
    have hgap : ∀ q : Fin 7, ¬ (2004 + q.val).Prime := by decide +kernel
    have heq : 2004 + (p - 2004) = p := by omega
    exact hgap ⟨p - 2004, by omega⟩ (heq.symm ▸ hp)
  let : Fact p.Prime := ⟨hp⟩
  exact not_quartic_zero_of_prime_dvd_up_to_2003 n p hn ho h5 hbound' hpn

end OMA.A284760
