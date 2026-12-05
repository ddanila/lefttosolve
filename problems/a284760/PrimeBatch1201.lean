import PrimeBatch1009
-- Generate this dependency with generate_prime_range.py 1010 1201 OUTPUT --batch-size 3.
import PrimeRange1010_1201

namespace OMA.A284760

open Finset

/-- The fifth shortlist batch extends the prime-factor exclusion through 1201. -/
theorem not_quartic_zero_of_prime_dvd_up_to_1201 (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hbound : p ≤ 1201) (hpn : p ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases h : p ≤ 1009
  · exact not_quartic_zero_of_prime_dvd_up_to_1009 n p hn ho hp h hpn
  · exact PrimeRange1010_1201.excluded n p hn ho (by omega) hbound hpn

/-- Every odd composite below 1213² fails the quartic test. -/
theorem not_quartic_zero_of_composite_lt_1213_sq (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hcomp : ¬ n.Prime) (hbound : n < 1213 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_cutoff_sq n 1213 hn ho hcomp hbound
  intro p hp h5 hlt hpn
  have hbound' : p ≤ 1201 := by
    by_contra! h
    have hgap : ∀ q : Fin 11, ¬ (1202 + q.val).Prime := by decide +kernel
    have heq : 1202 + (p - 1202) = p := by omega
    exact hgap ⟨p - 1202, by omega⟩ (heq.symm ▸ hp)
  let : Fact p.Prime := ⟨hp⟩
  exact not_quartic_zero_of_prime_dvd_up_to_1201 n p hn ho h5 hbound' hpn

end OMA.A284760
