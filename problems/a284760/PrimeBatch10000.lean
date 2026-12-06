import PrimeBatch9800
-- Generate with generate_prime_range.py 9801 10000 OUTPUT --batch-size 1 --coverage-size 64
-- and --exclude 9803 --exclude 9811 --exclude 9829 --exclude 9833 --exclude 9839 --exclude 9859 --exclude 9871 --exclude 9883 --exclude 9887 --exclude 9901 --exclude 9907 --exclude 9923 --exclude 9949.
import PrimeRange9801_10000
-- Generate each replacement at degree three below the prime with --prime-screen.
-- Also pass --coprime-rows for 9829 and 9901.
import BernoulliMod9803_9800
import BernoulliMod9811_9808
import BernoulliMod9829_9826Coprime
import BernoulliMod9833_9830
import BernoulliMod9839_9836
import BernoulliMod9859_9856
import BernoulliMod9871_9868
import BernoulliMod9883_9880
import BernoulliMod9887_9884
import BernoulliMod9901_9898Coprime
import BernoulliMod9907_9904
import BernoulliMod9923_9920
import BernoulliMod9949_9946

namespace OMA.A284760

open Finset

/-- Among prime divisors below 10007, the only possible exception is 6263. -/
theorem eq_6263_of_prime_dvd_lt_10007_of_quartic_zero (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hlt : p < 10007) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : p = 6263 := by
  by_cases hsmall : p < 9803
  · exact eq_6263_of_prime_dvd_lt_9803_of_quartic_zero n p hn ho hp hsmall hpn hz
  have hgap : ∀ q : Fin 6, ¬ (10001 + q.val).Prime := by
    intro q
    fin_cases q <;> norm_num
  have hup : p ≤ 10000 := by
    by_contra! h
    have heq : 10001 + (p - 10001) = p := by omega
    exact hgap ⟨p - 10001, by omega⟩ (heq.symm ▸ hp)
  by_cases hskip : p ∈ ([9803, 9811, 9829, 9833, 9839, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9949] : List ℕ)
  · simp at hskip
    rcases hskip with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (BernoulliMod9803_9800.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod9811_9808.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 9829 hn ho hp (by decide) hz
      exact (BernoulliMod9829_9826Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod9833_9830.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod9839_9836.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod9859_9856.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod9871_9868.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod9883_9880.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod9887_9884.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 9901 hn ho hp (by decide) hz
      exact (BernoulliMod9901_9898Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod9907_9904.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod9923_9920.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod9949_9946.excluded n hn ho hpn hz).elim
  · let : Fact p.Prime := ⟨hp⟩
    exact (PrimeRange9801_10000.excluded n p hn ho (by omega) hup hskip hpn hz).elim

theorem not_quartic_zero_of_composite_lt_10007_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < 10007 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_sq_with_6263 n 10007 hn ho hcomp hbound (by decide)
  intro p hp _ hlt hpn hne hz
  exact hne (eq_6263_of_prime_dvd_lt_10007_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_factor_count_bound_10007 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    if 6263 ∣ n then 6263 * 10007 ^ (n.primeFactorsList.length - 1) ≤ n
    else 10007 ^ n.primeFactorsList.length ≤ n := by
  apply quartic_zero_factor_count_bound_with_6263 n 10007 hn ho _ hz
  intro p hp hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_10007_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_6263_has_prime_cofactor_lt_10007_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 10007 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 10007 ≤ q ∧ q < 10007 ^ 2 ∧ n = 6263 * q ∧ q ≡ 3289 [MOD 6262] := by
  apply quartic_zero_6263_has_prime_cofactor_of_exceptional_bound n 10007 hn ho hcomp hp hbound _ hz
  intro p hprime hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_10007_of_quartic_zero n p hn ho hprime hlt hpn hz)

theorem shortBernoulliIndex_gcd_10007 (n p : ℕ) (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime)
    (hbound : p ≤ 2 * (6263 * 10007))
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    g = 1 ∨ g = 6263 ∨ (g.Prime ∧ 10007 ≤ g) := by
  apply shortBernoulliIndex_gcd_of_small_prime_with_6263 n p 10007 hn ho hp (by decide)
    hbound _ hz
  intro q hq hqn hne
  by_contra! h
  exact hne (eq_6263_of_prime_dvd_lt_10007_of_quartic_zero n q hn ho hq h hqn hz)

/-- The extended index filter tests primes through twice the square of 10007. -/
theorem shortBernoulliIndex_gcd_twice_10007_sq (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hbound : p ≤ 2 * 10007 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    g = 1 ∨ g = 6263 ∨ (g.Prime ∧ 10007 ≤ g) ∨
      ∃ q, q.Prime ∧ 10007 ≤ q ∧ q ≠ 6263 ∧ g = 6263 * q := by
  apply shortBernoulliIndex_gcd_of_prime_lt_twice_floor_sq n p 10007 hn ho hp hbound _ hz
  intro q hq hqn hne
  by_contra! h
  exact hne (eq_6263_of_prime_dvd_lt_10007_of_quartic_zero n q hn ho hq h hqn hz)

/-- The factor restrictions for the reduced index gcd hold at every prime. -/
theorem shortBernoulliIndex_gcd_factor_restrictions_10007 (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    (¬ 6263 ^ 2 ∣ g) ∧ (∀ q : ℕ, q.Prime → q ∣ g → q ≠ 6263 → 10007 ≤ q) := by
  apply shortBernoulliIndex_gcd_factor_restrictions n p 10007 hn ho _ hz
  intro q hq hqn hne
  by_contra! h
  exact hne (eq_6263_of_prime_dvd_lt_10007_of_quartic_zero n q hn ho hq h hqn hz)

end OMA.A284760
