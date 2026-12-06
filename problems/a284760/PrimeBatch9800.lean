import PrimeBatch9600
-- Generate with generate_prime_range.py 9601 9800 OUTPUT --batch-size 1 --coverage-size 64 --exclude 9613 --exclude 9631 --exclude 9677 --exclude 9689 --exclude 9733 --exclude 9739 --exclude 9743 --exclude 9767 --exclude 9791.
import PrimeRange9601_9800
-- Generate each replacement at degree three below the prime with --prime-screen.
-- Also pass --coprime-rows for 9613, 9733, 9767.
import BernoulliMod9613_9610Coprime
import BernoulliMod9631_9628
import BernoulliMod9677_9674
import BernoulliMod9689_9686
import BernoulliMod9733_9730Coprime
import BernoulliMod9739_9736
import BernoulliMod9743_9740
import BernoulliMod9767_9764Coprime
import BernoulliMod9791_9788

namespace OMA.A284760

open Finset

/-- Among prime divisors below 9803, the only possible exception is 6263. -/
theorem eq_6263_of_prime_dvd_lt_9803_of_quartic_zero (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hlt : p < 9803) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : p = 6263 := by
  by_cases hsmall : p < 9601
  · exact eq_6263_of_prime_dvd_lt_9601_of_quartic_zero n p hn ho hp hsmall hpn hz
  have hgap : ∀ q : Fin 2, ¬ (9801 + q.val).Prime := by
    intro q
    fin_cases q <;> norm_num
  have hup : p ≤ 9800 := by
    by_contra! h
    have heq : 9801 + (p - 9801) = p := by omega
    exact hgap ⟨p - 9801, by omega⟩ (heq.symm ▸ hp)
  by_cases hskip : p ∈ ([9613, 9631, 9677, 9689, 9733, 9739, 9743, 9767, 9791] : List ℕ)
  · simp at hskip
    rcases hskip with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hc := quartic_zero_coprime_pred_lt_12527 n 9613 hn ho hp (by decide) hz
      exact (BernoulliMod9613_9610Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod9631_9628.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod9677_9674.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod9689_9686.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 9733 hn ho hp (by decide) hz
      exact (BernoulliMod9733_9730Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod9739_9736.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod9743_9740.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 9767 hn ho hp (by decide) hz
      exact (BernoulliMod9767_9764Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod9791_9788.excluded n hn ho hpn hz).elim
  · let : Fact p.Prime := ⟨hp⟩
    exact (PrimeRange9601_9800.excluded n p hn ho (by omega) hup hskip hpn hz).elim

theorem not_quartic_zero_of_composite_lt_9803_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < 9803 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_sq_with_6263 n 9803 hn ho hcomp hbound (by decide)
  intro p hp _ hlt hpn hne hz
  exact hne (eq_6263_of_prime_dvd_lt_9803_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_factor_count_bound_9803 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    if 6263 ∣ n then 6263 * 9803 ^ (n.primeFactorsList.length - 1) ≤ n
    else 9803 ^ n.primeFactorsList.length ≤ n := by
  apply quartic_zero_factor_count_bound_with_6263 n 9803 hn ho _ hz
  intro p hp hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_9803_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_6263_has_prime_cofactor_lt_9803_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 9803 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9803 ≤ q ∧ q < 9803 ^ 2 ∧ n = 6263 * q ∧ q ≡ 3289 [MOD 6262] := by
  apply quartic_zero_6263_has_prime_cofactor_of_exceptional_bound n 9803 hn ho hcomp hp hbound _ hz
  intro p hprime hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_9803_of_quartic_zero n p hn ho hprime hlt hpn hz)

theorem shortBernoulliIndex_gcd_9803 (n p : ℕ) (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime)
    (hbound : p ≤ 2 * (6263 * 9803))
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    g = 1 ∨ g = 6263 ∨ (g.Prime ∧ 9803 ≤ g) := by
  apply shortBernoulliIndex_gcd_of_small_prime_with_6263 n p 9803 hn ho hp (by decide)
    hbound _ hz
  intro q hq hqn hne
  by_contra! h
  exact hne (eq_6263_of_prime_dvd_lt_9803_of_quartic_zero n q hn ho hq h hqn hz)

/-- The extended index filter tests primes through twice the square of 9803. -/
theorem shortBernoulliIndex_gcd_twice_9803_sq (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hbound : p ≤ 2 * 9803 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    g = 1 ∨ g = 6263 ∨ (g.Prime ∧ 9803 ≤ g) ∨
      ∃ q, q.Prime ∧ 9803 ≤ q ∧ q ≠ 6263 ∧ g = 6263 * q := by
  apply shortBernoulliIndex_gcd_of_prime_lt_twice_floor_sq n p 9803 hn ho hp hbound _ hz
  intro q hq hqn hne
  by_contra! h
  exact hne (eq_6263_of_prime_dvd_lt_9803_of_quartic_zero n q hn ho hq h hqn hz)

end OMA.A284760
