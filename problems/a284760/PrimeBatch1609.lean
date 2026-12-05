import PrimeBatch1409
-- Generate this dependency with generate_prime_range.py 1410 1609 OUTPUT --batch-size 3.
import PrimeRange1410_1609

namespace OMA.A284760

open Finset

/-- The seventh shortlist batch extends the prime-factor exclusion through 1609. -/
theorem not_quartic_zero_of_prime_dvd_up_to_1609 (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hbound : p ≤ 1609) (hpn : p ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases h : p ≤ 1409
  · exact not_quartic_zero_of_prime_dvd_up_to_1409 n p hn ho hp h hpn
  · exact PrimeRange1410_1609.excluded n p hn ho (by omega) hbound hpn

/-- Every odd composite below 1613² fails the quartic test. -/
theorem not_quartic_zero_of_composite_lt_1613_sq (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hcomp : ¬ n.Prime) (hbound : n < 1613 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_cutoff_sq n 1613 hn ho hcomp hbound
  intro p hp h5 hlt hpn
  have hbound' : p ≤ 1609 := by
    by_contra! h
    have hgap : ∀ q : Fin 3, ¬ (1610 + q.val).Prime := by decide +kernel
    have heq : 1610 + (p - 1610) = p := by omega
    exact hgap ⟨p - 1610, by omega⟩ (heq.symm ▸ hp)
  let : Fact p.Prime := ⟨hp⟩
  exact not_quartic_zero_of_prime_dvd_up_to_1609 n p hn ho h5 hbound' hpn

end OMA.A284760
