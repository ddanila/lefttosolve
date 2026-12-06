import PrimeBatch10400
-- Generate with generate_prime_range.py 10401 10600 OUTPUT --batch-size 1 --coverage-size 64
-- and --exclude 10427 --exclude 10429 --exclude 10453 --exclude 10457 --exclude 10463 --exclude 10487 --exclude 10499 --exclude 10531 --exclude 10559 --exclude 10589 --exclude 10597.
import PrimeRange10401_10600
-- Generate each replacement at degree three below the prime with --prime-screen.
-- Also pass --coprime-rows for 10453, 10487, 10531, 10597.
import BernoulliMod10427_10424
import BernoulliMod10429_10426
import BernoulliMod10453_10450Coprime
import BernoulliMod10457_10454
import BernoulliMod10463_10460
import BernoulliMod10487_10484Coprime
import BernoulliMod10499_10496
import BernoulliMod10531_10528Coprime
import BernoulliMod10559_10556
import BernoulliMod10589_10586
import BernoulliMod10597_10594Coprime

namespace OMA.A284760

open Finset

/-- Among prime divisors below 10601, the only possible exception is 6263. -/
theorem eq_6263_of_prime_dvd_lt_10601_of_quartic_zero (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hlt : p < 10601) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : p = 6263 := by
  by_cases hsmall : p < 10427
  · exact eq_6263_of_prime_dvd_lt_10427_of_quartic_zero n p hn ho hp hsmall hpn hz
  have hup : p ≤ 10600 := by omega
  by_cases hskip : p ∈ ([10427, 10429, 10453, 10457, 10463, 10487, 10499, 10531, 10559, 10589, 10597] : List ℕ)
  · simp at hskip
    rcases hskip with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (BernoulliMod10427_10424.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod10429_10426.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 10453 hn ho hp (by decide) hz
      exact (BernoulliMod10453_10450Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod10457_10454.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod10463_10460.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 10487 hn ho hp (by decide) hz
      exact (BernoulliMod10487_10484Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod10499_10496.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 10531 hn ho hp (by decide) hz
      exact (BernoulliMod10531_10528Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod10559_10556.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod10589_10586.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 10597 hn ho hp (by decide) hz
      exact (BernoulliMod10597_10594Coprime.excluded n hn ho hpn hc hz).elim
  · let : Fact p.Prime := ⟨hp⟩
    exact (PrimeRange10401_10600.excluded n p hn ho (by omega) hup hskip hpn hz).elim

theorem not_quartic_zero_of_composite_lt_10601_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < 10601 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_sq_with_6263 n 10601 hn ho hcomp hbound (by decide)
  intro p hp _ hlt hpn hne hz
  exact hne (eq_6263_of_prime_dvd_lt_10601_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_factor_count_bound_10601 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    if 6263 ∣ n then 6263 * 10601 ^ (n.primeFactorsList.length - 1) ≤ n
    else 10601 ^ n.primeFactorsList.length ≤ n := by
  apply quartic_zero_factor_count_bound_with_6263 n 10601 hn ho _ hz
  intro p hp hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_10601_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_6263_has_prime_cofactor_lt_10601_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 10601 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 10601 ≤ q ∧ q < 10601 ^ 2 ∧ n = 6263 * q ∧ q ≡ 3289 [MOD 6262] := by
  apply quartic_zero_6263_has_prime_cofactor_of_exceptional_bound n 10601 hn ho hcomp hp hbound _ hz
  intro p hprime hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_10601_of_quartic_zero n p hn ho hprime hlt hpn hz)

theorem shortBernoulliIndex_gcd_10601 (n p : ℕ) (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime)
    (hbound : p ≤ 2 * (6263 * 10601))
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    g = 1 ∨ g = 6263 ∨ (g.Prime ∧ 10601 ≤ g) := by
  apply shortBernoulliIndex_gcd_of_small_prime_with_6263 n p 10601 hn ho hp (by decide)
    hbound _ hz
  intro q hq hqn hne
  by_contra! h
  exact hne (eq_6263_of_prime_dvd_lt_10601_of_quartic_zero n q hn ho hq h hqn hz)

/-- The extended index filter tests primes through twice the square of 10601. -/
theorem shortBernoulliIndex_gcd_twice_10601_sq (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hbound : p ≤ 2 * 10601 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    g = 1 ∨ g = 6263 ∨ (g.Prime ∧ 10601 ≤ g) ∨
      ∃ q, q.Prime ∧ 10601 ≤ q ∧ q ≠ 6263 ∧ g = 6263 * q := by
  apply shortBernoulliIndex_gcd_of_prime_lt_twice_floor_sq n p 10601 hn ho hp hbound _ hz
  intro q hq hqn hne
  by_contra! h
  exact hne (eq_6263_of_prime_dvd_lt_10601_of_quartic_zero n q hn ho hq h hqn hz)

/-- The factor restrictions for the reduced index gcd hold at every prime. -/
theorem shortBernoulliIndex_gcd_factor_restrictions_10601 (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    (¬ 6263 ^ 2 ∣ g) ∧ (∀ q : ℕ, q.Prime → q ∣ g → q ≠ 6263 → 10601 ≤ q) := by
  apply shortBernoulliIndex_gcd_factor_restrictions n p 10601 hn ho _ hz
  intro q hq hqn hne
  by_contra! h
  exact hne (eq_6263_of_prime_dvd_lt_10601_of_quartic_zero n q hn ho hq h hqn hz)

end OMA.A284760
