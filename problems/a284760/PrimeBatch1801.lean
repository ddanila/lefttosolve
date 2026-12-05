import PrimeBatch1609
-- Generate this dependency with generate_prime_range.py 1610 1801 OUTPUT --batch-size 3.
import PrimeRange1610_1801

namespace OMA.A284760

open Finset

/-- The eighth shortlist batch extends the prime-factor exclusion through 1801. -/
theorem not_quartic_zero_of_prime_dvd_up_to_1801 (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hbound : p ≤ 1801) (hpn : p ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases h : p ≤ 1609
  · exact not_quartic_zero_of_prime_dvd_up_to_1609 n p hn ho hp h hpn
  · exact PrimeRange1610_1801.excluded n p hn ho (by omega) hbound hpn

/-- Every odd composite below 1811² fails the quartic test. -/
theorem not_quartic_zero_of_composite_lt_1811_sq (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hcomp : ¬ n.Prime) (hbound : n < 1811 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_cutoff_sq n 1811 hn ho hcomp hbound
  intro p hp h5 hlt hpn
  have hbound' : p ≤ 1801 := by
    by_contra! h
    have hgap : ∀ q : Fin 9, ¬ (1802 + q.val).Prime := by decide +kernel
    have heq : 1802 + (p - 1802) = p := by omega
    exact hgap ⟨p - 1802, by omega⟩ (heq.symm ▸ hp)
  let : Fact p.Prime := ⟨hp⟩
  exact not_quartic_zero_of_prime_dvd_up_to_1801 n p hn ho h5 hbound' hpn

end OMA.A284760
