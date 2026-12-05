import PrimeBatch2399
-- Generate each dependency with generate_bernoulli_certificate.py PRIME DEGREE OUTPUT --prime-screen.
import BernoulliMod2411_2408
import BernoulliMod2417_2414
import BernoulliMod2423_2420
import BernoulliMod2437_2434
import BernoulliMod2441_2438
import BernoulliMod2447_2444
import BernoulliMod2459_2456
import BernoulliMod2467_2464
import BernoulliMod2473_2470
import BernoulliMod2477_2474
import BernoulliMod2503_2500
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

namespace OMA.A284760

open Finset

private def screenedPrimes : List ℕ :=
  [2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503]

set_option maxHeartbeats 0 in
private theorem screened_complete (i : Fin 104) (hp : (2400 + i.val).Prime) :
    2400 + i.val ∈ screenedPrimes := by
  fin_cases i <;> first | decide | norm_num at hp

/-- The Bernoulli shortlist certificates extend the prime-factor bound through 2503. -/
theorem not_quartic_zero_of_prime_dvd_up_to_2503 (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hbound : p ≤ 2503) (hpn : p ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases h : p ≤ 2399
  · exact not_quartic_zero_of_prime_dvd_up_to_2399 n p hn ho hp h hpn
  let i : Fin 104 := ⟨p - 2400, by omega⟩
  have he : 2400 + i.val = p := by dsimp [i]; omega
  have hprime : p.Prime := Fact.out
  have hm := screened_complete i (he.symm ▸ hprime)
  rw [he] at hm
  simp only [screenedPrimes, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BernoulliMod2411_2408.excluded n hn ho hpn
  · exact BernoulliMod2417_2414.excluded n hn ho hpn
  · exact BernoulliMod2423_2420.excluded n hn ho hpn
  · exact BernoulliMod2437_2434.excluded n hn ho hpn
  · exact BernoulliMod2441_2438.excluded n hn ho hpn
  · exact BernoulliMod2447_2444.excluded n hn ho hpn
  · exact BernoulliMod2459_2456.excluded n hn ho hpn
  · exact BernoulliMod2467_2464.excluded n hn ho hpn
  · exact BernoulliMod2473_2470.excluded n hn ho hpn
  · exact BernoulliMod2477_2474.excluded n hn ho hpn
  · exact BernoulliMod2503_2500.excluded n hn ho hpn


theorem not_quartic_zero_of_composite_lt_2521_sq (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hcomp : ¬ n.Prime) (hbound : n < 2521 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_cutoff_sq n 2521 hn ho hcomp hbound
  intro p hp h5 hlt hpn
  have hbound' : p ≤ 2503 := by
    by_contra! h
    have hgap : ∀ i : Fin 17, ¬ (2504 + i.val).Prime := by decide +kernel
    have he : 2504 + (p - 2504) = p := by omega
    exact hgap ⟨p - 2504, by omega⟩ (he.symm ▸ hp)
  let : Fact p.Prime := ⟨hp⟩
  exact not_quartic_zero_of_prime_dvd_up_to_2503 n p hn ho h5 hbound' hpn

end OMA.A284760
