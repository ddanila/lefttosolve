import PrimeBatch521
-- Generate this dependency with generate_prime_range.py 522 797 OUTPUT --batch-size 3.
import PrimeRange522_797

namespace OMA.A284760

open Finset

/-- The third shortlist batch extends the prime-factor exclusion through 797. -/
theorem not_quartic_zero_of_prime_dvd_up_to_797 (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hbound : p ≤ 797) (hpn : p ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases h : p ≤ 521
  · exact not_quartic_zero_of_prime_dvd_up_to_521 n p hn ho hp h hpn
  · exact PrimeRange522_797.excluded n p hn ho (by omega) hbound hpn

/-- Every odd composite below 809² fails the quartic test. -/
theorem not_quartic_zero_of_composite_lt_809_sq (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hcomp : ¬ n.Prime) (hbound : n < 809 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_cutoff_sq n 809 hn ho hcomp hbound
  intro p hp h5 hlt hpn
  have hbound' : p ≤ 797 := by
    by_contra! h
    have hgap : ∀ q : Fin 11, ¬ (798 + q.val).Prime := by decide +kernel
    have heq : 798 + (p - 798) = p := by omega
    exact hgap ⟨p - 798, by omega⟩ (heq.symm ▸ hp)
  let : Fact p.Prime := ⟨hp⟩
  exact not_quartic_zero_of_prime_dvd_up_to_797 n p hn ho h5 hbound' hpn

end OMA.A284760
