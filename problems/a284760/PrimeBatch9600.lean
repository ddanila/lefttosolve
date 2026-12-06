import PrimeBatch9400
-- Generate with generate_prime_range.py 9401 9600 OUTPUT --batch-size 1 --coverage-size 64 --exclude 9413 --exclude 9431 --exclude 9433 --exclude 9463 --exclude 9467 --exclude 9473 --exclude 9511 --exclude 9533 --exclude 9539 --exclude 9587.
import PrimeRange9401_9600
-- Generate each replacement at degree three below the prime with --prime-screen.
-- Also pass --coprime-rows for 9511.
import BernoulliMod9413_9410
import BernoulliMod9431_9428
import BernoulliMod9433_9430
import BernoulliMod9463_9460
import BernoulliMod9467_9464
import BernoulliMod9473_9470
import BernoulliMod9511_9508Coprime
import BernoulliMod9533_9530
import BernoulliMod9539_9536
import BernoulliMod9587_9584

namespace OMA.A284760

open Finset

/-- Among prime divisors below 9601, the only possible exception is 6263. -/
theorem eq_6263_of_prime_dvd_lt_9601_of_quartic_zero (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hlt : p < 9601) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : p = 6263 := by
  by_cases hsmall : p < 9403
  · exact eq_6263_of_prime_dvd_lt_9403_of_quartic_zero n p hn ho hp hsmall hpn hz
  have hup : p ≤ 9600 := by omega
  by_cases hskip : p ∈ ([9413, 9431, 9433, 9463, 9467, 9473, 9511, 9533, 9539, 9587] : List ℕ)
  · simp at hskip
    rcases hskip with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (BernoulliMod9413_9410.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod9431_9428.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod9433_9430.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod9463_9460.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod9467_9464.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod9473_9470.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 9511 hn ho hp (by decide) hz
      exact (BernoulliMod9511_9508Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod9533_9530.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod9539_9536.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod9587_9584.excluded n hn ho hpn hz).elim
  · let : Fact p.Prime := ⟨hp⟩
    exact (PrimeRange9401_9600.excluded n p hn ho (by omega) hup hskip hpn hz).elim

theorem not_quartic_zero_of_composite_lt_9601_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < 9601 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_sq_with_6263 n 9601 hn ho hcomp hbound (by decide)
  intro p hp _ hlt hpn hne hz
  exact hne (eq_6263_of_prime_dvd_lt_9601_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_factor_count_bound_9601 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    if 6263 ∣ n then 6263 * 9601 ^ (n.primeFactorsList.length - 1) ≤ n
    else 9601 ^ n.primeFactorsList.length ≤ n := by
  apply quartic_zero_factor_count_bound_with_6263 n 9601 hn ho _ hz
  intro p hp hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_9601_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_6263_has_prime_cofactor_lt_9601_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 9601 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9601 ≤ q ∧ q < 9601 ^ 2 ∧ n = 6263 * q ∧ q ≡ 3289 [MOD 6262] := by
  apply quartic_zero_6263_has_prime_cofactor_of_exceptional_bound n 9601 hn ho hcomp hp hbound _ hz
  intro p hprime hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_9601_of_quartic_zero n p hn ho hprime hlt hpn hz)

/-- The prime floor through 9600 gives an index filter through 2·6263·9601. -/
theorem shortBernoulliIndex_gcd_9601 (n p : ℕ) (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime)
    (hbound : p ≤ 2 * (6263 * 9601))
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    g = 1 ∨ g = 6263 ∨ (g.Prime ∧ 9601 ≤ g) := by
  apply shortBernoulliIndex_gcd_of_small_prime_with_6263 n p 9601 hn ho hp (by decide)
    hbound _ hz
  intro q hq hqn hne
  by_contra! h
  exact hne (eq_6263_of_prime_dvd_lt_9601_of_quartic_zero n q hn ho hq h hqn hz)

/-- The extended index filter tests primes through twice the square of 9601. -/
theorem shortBernoulliIndex_gcd_twice_9601_sq (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hbound : p ≤ 2 * 9601 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    g = 1 ∨ g = 6263 ∨ (g.Prime ∧ 9601 ≤ g) ∨
      ∃ q, q.Prime ∧ 9601 ≤ q ∧ q ≠ 6263 ∧ g = 6263 * q := by
  apply shortBernoulliIndex_gcd_of_prime_lt_twice_floor_sq n p 9601 hn ho hp hbound _ hz
  intro q hq hqn hne
  by_contra! h
  exact hne (eq_6263_of_prime_dvd_lt_9601_of_quartic_zero n q hn ho hq h hqn hz)

end OMA.A284760
