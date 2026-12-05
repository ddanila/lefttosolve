import PrimeBatch797
-- Generate this dependency with generate_prime_range.py 798 1009 OUTPUT --batch-size 2.
import PrimeRange798_1009

namespace OMA.A284760

open Finset

/-- The fourth shortlist batch extends the prime-factor exclusion through 1009. -/
theorem not_quartic_zero_of_prime_dvd_up_to_1009 (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hbound : p ≤ 1009) (hpn : p ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases h : p ≤ 797
  · exact not_quartic_zero_of_prime_dvd_up_to_797 n p hn ho hp h hpn
  · exact PrimeRange798_1009.excluded n p hn ho (by omega) hbound hpn

/-- Every odd composite below 1013² fails the quartic test. -/
theorem not_quartic_zero_of_composite_lt_1013_sq (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hcomp : ¬ n.Prime) (hbound : n < 1013 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_cutoff_sq n 1013 hn ho hcomp hbound
  intro p hp h5 hlt hpn
  have hbound' : p ≤ 1009 := by
    by_contra! h
    have hgap : ∀ q : Fin 3, ¬ (1010 + q.val).Prime := by decide +kernel
    have heq : 1010 + (p - 1010) = p := by omega
    exact hgap ⟨p - 1010, by omega⟩ (heq.symm ▸ hp)
  let : Fact p.Prime := ⟨hp⟩
  exact not_quartic_zero_of_prime_dvd_up_to_1009 n p hn ho h5 hbound' hpn

end OMA.A284760
