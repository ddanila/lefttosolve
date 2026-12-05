import PrimeBatch2707
-- Generate this dependency with generate_prime_range.py 2708 2903 OUTPUT --batch-size 2.
import PrimeRange2708_2903

namespace OMA.A284760

open Finset

/-- The next shortlist batch extends the prime-factor exclusion through 2903. -/
theorem not_quartic_zero_of_prime_dvd_up_to_2903 (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hbound : p ≤ 2903) (hpn : p ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases h : p ≤ 2707
  · exact not_quartic_zero_of_prime_dvd_up_to_2707 n p hn ho hp h hpn
  · exact PrimeRange2708_2903.excluded n p hn ho (by omega) hbound hpn

set_option maxRecDepth 8192 in
/-- Every odd composite below 2909² fails the quartic test. -/
theorem not_quartic_zero_of_composite_lt_2909_sq (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hcomp : ¬ n.Prime) (hbound : n < 2909 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_cutoff_sq n 2909 hn ho hcomp hbound
  intro p hp h5 hlt hpn
  have hbound' : p ≤ 2903 := by
    by_contra! h
    have hgap : ∀ q : Fin 5, ¬ (2904 + q.val).Prime := by decide +kernel
    have heq : 2904 + (p - 2904) = p := by omega
    exact hgap ⟨p - 2904, by omega⟩ (heq.symm ▸ hp)
  let : Fact p.Prime := ⟨hp⟩
  exact not_quartic_zero_of_prime_dvd_up_to_2903 n p hn ho h5 hbound' hpn

end OMA.A284760
