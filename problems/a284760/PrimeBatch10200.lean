import PrimeBatch10000
-- Generate with generate_prime_range.py 10001 10200 OUTPUT --batch-size 1 --coverage-size 64
-- and --exclude 10007 --exclude 10009 --exclude 10037 --exclude 10061 --exclude 10069 --exclude 10079 --exclude 10093 --exclude 10103 --exclude 10133 --exclude 10163 --exclude 10193.
import PrimeRange10001_10200
-- Generate each replacement at degree three below the prime with --prime-screen.
-- Also pass --coprime-rows for 10061, 10069, 10093.
import BernoulliMod10007_10004
import BernoulliMod10009_10006
import BernoulliMod10037_10034
import BernoulliMod10061_10058Coprime
import BernoulliMod10069_10066Coprime
import BernoulliMod10079_10076
import BernoulliMod10093_10090Coprime
import BernoulliMod10103_10100
import BernoulliMod10133_10130
import BernoulliMod10163_10160
import BernoulliMod10193_10190

namespace OMA.A284760

open Finset

/-- Among prime divisors below 10211, the only possible exception is 6263. -/
theorem eq_6263_of_prime_dvd_lt_10211_of_quartic_zero (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hlt : p < 10211) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : p = 6263 := by
  by_cases hsmall : p < 10007
  · exact eq_6263_of_prime_dvd_lt_10007_of_quartic_zero n p hn ho hp hsmall hpn hz
  have hgap : ∀ q : Fin 10, ¬ (10201 + q.val).Prime := by
    intro q
    fin_cases q <;> norm_num
  have hup : p ≤ 10200 := by
    by_contra! h
    have heq : 10201 + (p - 10201) = p := by omega
    exact hgap ⟨p - 10201, by omega⟩ (heq.symm ▸ hp)
  by_cases hskip : p ∈ ([10007, 10009, 10037, 10061, 10069, 10079, 10093, 10103, 10133, 10163, 10193] : List ℕ)
  · simp at hskip
    rcases hskip with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (BernoulliMod10007_10004.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod10009_10006.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod10037_10034.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 10061 hn ho hp (by decide) hz
      exact (BernoulliMod10061_10058Coprime.excluded n hn ho hpn hc hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 10069 hn ho hp (by decide) hz
      exact (BernoulliMod10069_10066Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod10079_10076.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 10093 hn ho hp (by decide) hz
      exact (BernoulliMod10093_10090Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod10103_10100.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod10133_10130.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod10163_10160.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod10193_10190.excluded n hn ho hpn hz).elim
  · let : Fact p.Prime := ⟨hp⟩
    exact (PrimeRange10001_10200.excluded n p hn ho (by omega) hup hskip hpn hz).elim

theorem not_quartic_zero_of_composite_lt_10211_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < 10211 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_sq_with_6263 n 10211 hn ho hcomp hbound (by decide)
  intro p hp _ hlt hpn hne hz
  exact hne (eq_6263_of_prime_dvd_lt_10211_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_factor_count_bound_10211 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    if 6263 ∣ n then 6263 * 10211 ^ (n.primeFactorsList.length - 1) ≤ n
    else 10211 ^ n.primeFactorsList.length ≤ n := by
  apply quartic_zero_factor_count_bound_with_6263 n 10211 hn ho _ hz
  intro p hp hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_10211_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_6263_has_prime_cofactor_lt_10211_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 10211 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 10211 ≤ q ∧ q < 10211 ^ 2 ∧ n = 6263 * q ∧ q ≡ 3289 [MOD 6262] := by
  apply quartic_zero_6263_has_prime_cofactor_of_exceptional_bound n 10211 hn ho hcomp hp hbound _ hz
  intro p hprime hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_10211_of_quartic_zero n p hn ho hprime hlt hpn hz)

theorem shortBernoulliIndex_gcd_10211 (n p : ℕ) (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime)
    (hbound : p ≤ 2 * (6263 * 10211))
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    g = 1 ∨ g = 6263 ∨ (g.Prime ∧ 10211 ≤ g) := by
  apply shortBernoulliIndex_gcd_of_small_prime_with_6263 n p 10211 hn ho hp (by decide)
    hbound _ hz
  intro q hq hqn hne
  by_contra! h
  exact hne (eq_6263_of_prime_dvd_lt_10211_of_quartic_zero n q hn ho hq h hqn hz)

/-- The extended index filter tests primes through twice the square of 10211. -/
theorem shortBernoulliIndex_gcd_twice_10211_sq (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hbound : p ≤ 2 * 10211 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    g = 1 ∨ g = 6263 ∨ (g.Prime ∧ 10211 ≤ g) ∨
      ∃ q, q.Prime ∧ 10211 ≤ q ∧ q ≠ 6263 ∧ g = 6263 * q := by
  apply shortBernoulliIndex_gcd_of_prime_lt_twice_floor_sq n p 10211 hn ho hp hbound _ hz
  intro q hq hqn hne
  by_contra! h
  exact hne (eq_6263_of_prime_dvd_lt_10211_of_quartic_zero n q hn ho hq h hqn hz)

/-- The factor restrictions for the reduced index gcd hold at every prime. -/
theorem shortBernoulliIndex_gcd_factor_restrictions_10211 (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    (¬ 6263 ^ 2 ∣ g) ∧ (∀ q : ℕ, q.Prime → q ∣ g → q ≠ 6263 → 10211 ≤ q) := by
  apply shortBernoulliIndex_gcd_factor_restrictions n p 10211 hn ho _ hz
  intro q hq hqn hne
  by_contra! h
  exact hne (eq_6263_of_prime_dvd_lt_10211_of_quartic_zero n q hn ho hq h hqn hz)

end OMA.A284760
