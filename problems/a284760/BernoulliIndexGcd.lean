import ExceptionalPrimeBound
import BernoulliTable
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

namespace OMA.A284760

open Finset

private theorem prime_of_binary_lucas (p a : ℕ) (factors : List ℕ)
    (hprod : factors.prod = p - 1) (hprime : ∀ q ∈ factors, q.Prime)
    (hone : modularPower p a (p - 1) = 1)
    (hcheck : factors.all (fun q => modularPower p a ((p - 1) / q) % p != 1 % p) = true) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← modularPower_cast, hone, Nat.cast_one]
  intro q hq hqd he
  have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
    (fun r hr => Nat.prime_iff.mp (hprime r hr)) (hprod ▸ hqd)
  have hc := List.all_eq_true.mp hcheck q hmem
  rw [← modularPower_cast] at he
  have hcast : (modularPower p a ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    simpa only [Nat.cast_one] using he
  have heq := (ZMod.natCast_eq_natCast_iff _ _ p).mp hcast
  change modularPower p a ((p - 1) / q) % p = 1 % p at heq
  simp [heq] at hc

set_option maxRecDepth 8192 in
private theorem prime_208153999 : Nat.Prime 208153999 := by
  apply prime_of_binary_lucas 208153999 7 [2, 3, 3, 13, 223, 3989] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_bernoulli_num_36 : Nat.Prime 26315271553053477373 := by
  apply prime_of_binary_lucas 26315271553053477373 29
    [2, 2, 3, 7, 17, 41, 59, 743, 8011, 1279877] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
private theorem prime_bernoulli_num_42 : Nat.Prime 1520097643918070802691 := by
  apply prime_of_binary_lucas 1520097643918070802691 3
    [2, 3, 5, 7, 43, 6899, 117223, 208153999] (by decide)
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_208153999 | norm_num
  · decide +kernel
  · decide +kernel

private theorem not_quartic_zero_of_three_dvd_short_index_add_three (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : 3 ∣ p - 1)
    (hk : 3 ∣ ((n - 3) % (p - 1)) + 3)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : False := by
  have hg := Nat.dvd_gcd hk hp
  rw [shortBernoulliIndex_gcd n p (by omega)] at hg
  exact ((prime_obstructions_of_quartic_zero n (by omega) ho hz).1)
    (hg.trans (Nat.gcd_dvd_left _ _))

/-- The numerators at indices 36 and 42 each have a single prime
factor. In both cases its predecessor is divisible by three, which
would force the input to be divisible by three as well. -/
theorem quartic_zero_short_index_ne_36_and_42 (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp5 : 5 ≤ p) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let k := (n - 3) % (p - 1)
    k ≠ 36 ∧ k ≠ 42 := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, _, _, hb⟩ := quartic_zero_bernoulli_index n p hn ho hp5 hpn hz
  constructor
  · intro hk
    rw [hk, ← bernoulliTableValue_eq] at hb
    have ha := Int.natCast_dvd.mp hb
    rw [show (bernoulliTableValue 36).num.natAbs = 26315271553053477373 by decide +kernel] at ha
    have hpval := (Nat.prime_dvd_prime_iff_eq hp prime_bernoulli_num_36).mp ha
    exact not_quartic_zero_of_three_dvd_short_index_add_three n p hn ho
      (by rw [hpval]; decide) (by rw [hk]; decide) hz
  · intro hk
    rw [hk, ← bernoulliTableValue_eq] at hb
    have ha := Int.natCast_dvd.mp hb
    rw [show (bernoulliTableValue 42).num.natAbs = 1520097643918070802691 by decide +kernel] at ha
    have hpval := (Nat.prime_dvd_prime_iff_eq hp prime_bernoulli_num_42).mp ha
    exact not_quartic_zero_of_three_dvd_short_index_add_three n p hn ho
      (by rw [hpval]; decide) (by rw [hk]; decide) hz

end OMA.A284760
