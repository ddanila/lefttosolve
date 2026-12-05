import PrimeBatch1201
-- Generate this dependency with generate_prime_range.py 1202 1409 OUTPUT --batch-size 3.
import PrimeRange1202_1409

namespace OMA.A284760

open Finset

/-- The sixth shortlist batch extends the prime-factor exclusion through 1409. -/
theorem not_quartic_zero_of_prime_dvd_up_to_1409 (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hbound : p ≤ 1409) (hpn : p ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases h : p ≤ 1201
  · exact not_quartic_zero_of_prime_dvd_up_to_1201 n p hn ho hp h hpn
  · exact PrimeRange1202_1409.excluded n p hn ho (by omega) hbound hpn

/-- Every odd composite below 1423² fails the quartic test. -/
theorem not_quartic_zero_of_composite_lt_1423_sq (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hcomp : ¬ n.Prime) (hbound : n < 1423 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_cutoff_sq n 1423 hn ho hcomp hbound
  intro p hp h5 hlt hpn
  have hbound' : p ≤ 1409 := by
    by_contra! h
    have hgap : ∀ q : Fin 13, ¬ (1410 + q.val).Prime := by decide +kernel
    have heq : 1410 + (p - 1410) = p := by omega
    exact hgap ⟨p - 1410, by omega⟩ (heq.symm ▸ hp)
  let : Fact p.Prime := ⟨hp⟩
  exact not_quartic_zero_of_prime_dvd_up_to_1409 n p hn ho h5 hbound' hpn

end OMA.A284760
