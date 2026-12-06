import PrimeBatch10800
-- Generate with generate_prime_range.py 10801 11000 OUTPUT --batch-size 1 --coverage-size 64
-- and --exclude 10831 --exclude 10837 --exclude 10847 --exclude 10853 --exclude 10859 --exclude 10867 --exclude 10883 --exclude 10889 --exclude 10891 --exclude 10909 --exclude 10957 --exclude 10973 --exclude 10979 --exclude 10987.
import PrimeRange10801_11000
-- Generate each replacement at degree three below the prime with --prime-screen.
-- Also pass --coprime-rows for 10957.
import BernoulliMod10831_10828
import BernoulliMod10837_10834
import BernoulliMod10847_10844
import BernoulliMod10853_10850
import BernoulliMod10859_10856
import BernoulliMod10867_10864
import BernoulliMod10883_10880
import BernoulliMod10889_10886
import BernoulliMod10891_10888
import BernoulliMod10909_10906
import BernoulliMod10957_10954Coprime
import BernoulliMod10973_10970
import BernoulliMod10979_10976
import BernoulliMod10987_10984

namespace OMA.A284760

open Finset

/-- Among prime divisors below 11003, the only possible exception is 6263. -/
theorem eq_6263_of_prime_dvd_lt_11003_of_quartic_zero (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hlt : p < 11003) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : p = 6263 := by
  by_cases hsmall : p < 10831
  · exact eq_6263_of_prime_dvd_lt_10831_of_quartic_zero n p hn ho hp hsmall hpn hz
  have hgap : ∀ q : Fin 2, ¬ (11001 + q.val).Prime := by
    intro q
    fin_cases q <;> norm_num
  have hup : p ≤ 11000 := by
    by_contra! h
    have heq : 11001 + (p - 11001) = p := by omega
    exact hgap ⟨p - 11001, by omega⟩ (heq.symm ▸ hp)
  by_cases hskip : p ∈ ([10831, 10837, 10847, 10853, 10859, 10867, 10883, 10889, 10891, 10909, 10957, 10973, 10979, 10987] : List ℕ)
  · simp at hskip
    rcases hskip with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (BernoulliMod10831_10828.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod10837_10834.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod10847_10844.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod10853_10850.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod10859_10856.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod10867_10864.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod10883_10880.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod10889_10886.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod10891_10888.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod10909_10906.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 10957 hn ho hp (by decide) hz
      exact (BernoulliMod10957_10954Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod10973_10970.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod10979_10976.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod10987_10984.excluded n hn ho hpn hz).elim
  · let : Fact p.Prime := ⟨hp⟩
    exact (PrimeRange10801_11000.excluded n p hn ho (by omega) hup hskip hpn hz).elim

theorem not_quartic_zero_of_composite_lt_11003_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < 11003 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_sq_with_6263 n 11003 hn ho hcomp hbound (by decide)
  intro p hp _ hlt hpn hne hz
  exact hne (eq_6263_of_prime_dvd_lt_11003_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_factor_count_bound_11003 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    if 6263 ∣ n then 6263 * 11003 ^ (n.primeFactorsList.length - 1) ≤ n
    else 11003 ^ n.primeFactorsList.length ≤ n := by
  apply quartic_zero_factor_count_bound_with_6263 n 11003 hn ho _ hz
  intro p hp hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_11003_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_6263_has_prime_cofactor_lt_11003_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 11003 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 11003 ≤ q ∧ q < 11003 ^ 2 ∧ n = 6263 * q ∧ q ≡ 3289 [MOD 6262] := by
  apply quartic_zero_6263_has_prime_cofactor_of_exceptional_bound n 11003 hn ho hcomp hp hbound _ hz
  intro p hprime hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_11003_of_quartic_zero n p hn ho hprime hlt hpn hz)

theorem shortBernoulliIndex_gcd_11003 (n p : ℕ) (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime)
    (hbound : p ≤ 2 * (6263 * 11003))
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    g = 1 ∨ g = 6263 ∨ (g.Prime ∧ 11003 ≤ g) := by
  apply shortBernoulliIndex_gcd_of_small_prime_with_6263 n p 11003 hn ho hp (by decide)
    hbound _ hz
  intro q hq hqn hne
  by_contra! h
  exact hne (eq_6263_of_prime_dvd_lt_11003_of_quartic_zero n q hn ho hq h hqn hz)

/-- The extended index filter tests primes through twice the square of 11003. -/
theorem shortBernoulliIndex_gcd_twice_11003_sq (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hbound : p ≤ 2 * 11003 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    g = 1 ∨ g = 6263 ∨ (g.Prime ∧ 11003 ≤ g) ∨
      ∃ q, q.Prime ∧ 11003 ≤ q ∧ q ≠ 6263 ∧ g = 6263 * q := by
  apply shortBernoulliIndex_gcd_of_prime_lt_twice_floor_sq n p 11003 hn ho hp hbound _ hz
  intro q hq hqn hne
  by_contra! h
  exact hne (eq_6263_of_prime_dvd_lt_11003_of_quartic_zero n q hn ho hq h hqn hz)

/-- The factor restrictions for the reduced index gcd hold at every prime. -/
theorem shortBernoulliIndex_gcd_factor_restrictions_11003 (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    (¬ 6263 ^ 2 ∣ g) ∧ (∀ q : ℕ, q.Prime → q ∣ g → q ≠ 6263 → 11003 ≤ q) := by
  apply shortBernoulliIndex_gcd_factor_restrictions n p 11003 hn ho _ hz
  intro q hq hqn hne
  by_contra! h
  exact hne (eq_6263_of_prime_dvd_lt_11003_of_quartic_zero n q hn ho hq h hqn hz)

end OMA.A284760
