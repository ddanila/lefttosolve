import PrimeBatch10200
-- Generate with generate_prime_range.py 10201 10400 OUTPUT --batch-size 1 --coverage-size 64
-- and --exclude 10243 --exclude 10247 --exclude 10337 --exclude 10343.
import PrimeRange10201_10400
-- Generate each replacement at degree three below the prime with --prime-screen.
import BernoulliMod10243_10240
import BernoulliMod10247_10244
import BernoulliMod10337_10334
import BernoulliMod10343_10340

namespace OMA.A284760

open Finset

/-- Among prime divisors below 10427, the only possible exception is 6263. -/
theorem eq_6263_of_prime_dvd_lt_10427_of_quartic_zero (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hlt : p < 10427) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : p = 6263 := by
  by_cases hsmall : p < 10211
  · exact eq_6263_of_prime_dvd_lt_10211_of_quartic_zero n p hn ho hp hsmall hpn hz
  have hgap : ∀ q : Fin 26, ¬ (10401 + q.val).Prime := by
    intro q
    fin_cases q <;> norm_num
  have hup : p ≤ 10400 := by
    by_contra! h
    have heq : 10401 + (p - 10401) = p := by omega
    exact hgap ⟨p - 10401, by omega⟩ (heq.symm ▸ hp)
  by_cases hskip : p ∈ ([10243, 10247, 10337, 10343] : List ℕ)
  · simp at hskip
    rcases hskip with rfl | rfl | rfl | rfl
    · exact (BernoulliMod10243_10240.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod10247_10244.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod10337_10334.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod10343_10340.excluded n hn ho hpn hz).elim
  · let : Fact p.Prime := ⟨hp⟩
    exact (PrimeRange10201_10400.excluded n p hn ho (by omega) hup hskip hpn hz).elim

theorem not_quartic_zero_of_composite_lt_10427_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < 10427 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_sq_with_6263 n 10427 hn ho hcomp hbound (by decide)
  intro p hp _ hlt hpn hne hz
  exact hne (eq_6263_of_prime_dvd_lt_10427_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_factor_count_bound_10427 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    if 6263 ∣ n then 6263 * 10427 ^ (n.primeFactorsList.length - 1) ≤ n
    else 10427 ^ n.primeFactorsList.length ≤ n := by
  apply quartic_zero_factor_count_bound_with_6263 n 10427 hn ho _ hz
  intro p hp hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_10427_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_6263_has_prime_cofactor_lt_10427_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 10427 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 10427 ≤ q ∧ q < 10427 ^ 2 ∧ n = 6263 * q ∧ q ≡ 3289 [MOD 6262] := by
  apply quartic_zero_6263_has_prime_cofactor_of_exceptional_bound n 10427 hn ho hcomp hp hbound _ hz
  intro p hprime hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_10427_of_quartic_zero n p hn ho hprime hlt hpn hz)

theorem shortBernoulliIndex_gcd_10427 (n p : ℕ) (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime)
    (hbound : p ≤ 2 * (6263 * 10427))
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    g = 1 ∨ g = 6263 ∨ (g.Prime ∧ 10427 ≤ g) := by
  apply shortBernoulliIndex_gcd_of_small_prime_with_6263 n p 10427 hn ho hp (by decide)
    hbound _ hz
  intro q hq hqn hne
  by_contra! h
  exact hne (eq_6263_of_prime_dvd_lt_10427_of_quartic_zero n q hn ho hq h hqn hz)

/-- The extended index filter tests primes through twice the square of 10427. -/
theorem shortBernoulliIndex_gcd_twice_10427_sq (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hbound : p ≤ 2 * 10427 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    g = 1 ∨ g = 6263 ∨ (g.Prime ∧ 10427 ≤ g) ∨
      ∃ q, q.Prime ∧ 10427 ≤ q ∧ q ≠ 6263 ∧ g = 6263 * q := by
  apply shortBernoulliIndex_gcd_of_prime_lt_twice_floor_sq n p 10427 hn ho hp hbound _ hz
  intro q hq hqn hne
  by_contra! h
  exact hne (eq_6263_of_prime_dvd_lt_10427_of_quartic_zero n q hn ho hq h hqn hz)

/-- The factor restrictions for the reduced index gcd hold at every prime. -/
theorem shortBernoulliIndex_gcd_factor_restrictions_10427 (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    (¬ 6263 ^ 2 ∣ g) ∧ (∀ q : ℕ, q.Prime → q ∣ g → q ≠ 6263 → 10427 ≤ q) := by
  apply shortBernoulliIndex_gcd_factor_restrictions n p 10427 hn ho _ hz
  intro q hq hqn hne
  by_contra! h
  exact hne (eq_6263_of_prime_dvd_lt_10427_of_quartic_zero n q hn ho hq h hqn hz)

end OMA.A284760
