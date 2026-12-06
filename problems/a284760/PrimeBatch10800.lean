import PrimeBatch10600
-- Generate with generate_prime_range.py 10601 10800 OUTPUT --batch-size 1 --coverage-size 64
-- and --exclude 10607 --exclude 10657 --exclude 10663 --exclude 10667 --exclude 10687 --exclude 10709 --exclude 10723 --exclude 10729 --exclude 10733 --exclude 10739 --exclude 10771 --exclude 10799.
import PrimeRange10601_10800
-- Generate each replacement at degree three below the prime with --prime-screen.
-- Also pass --coprime-rows for 10657, 10687, 10723, 10771.
import BernoulliMod10607_10604
import BernoulliMod10657_10654Coprime
import BernoulliMod10663_10660
import BernoulliMod10667_10664
import BernoulliMod10687_10684Coprime
import BernoulliMod10709_10706
import BernoulliMod10723_10720Coprime
import BernoulliMod10729_10726
import BernoulliMod10733_10730
import BernoulliMod10739_10736
import BernoulliMod10771_10768Coprime
import BernoulliMod10799_10796

namespace OMA.A284760

open Finset

/-- Among prime divisors below 10831, the only possible exception is 6263. -/
theorem eq_6263_of_prime_dvd_lt_10831_of_quartic_zero (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hlt : p < 10831) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : p = 6263 := by
  by_cases hsmall : p < 10601
  · exact eq_6263_of_prime_dvd_lt_10601_of_quartic_zero n p hn ho hp hsmall hpn hz
  have hgap : ∀ q : Fin 30, ¬ (10801 + q.val).Prime := by
    intro q
    fin_cases q <;> norm_num
  have hup : p ≤ 10800 := by
    by_contra! h
    have heq : 10801 + (p - 10801) = p := by omega
    exact hgap ⟨p - 10801, by omega⟩ (heq.symm ▸ hp)
  by_cases hskip : p ∈ ([10607, 10657, 10663, 10667, 10687, 10709, 10723, 10729, 10733, 10739, 10771, 10799] : List ℕ)
  · simp at hskip
    rcases hskip with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (BernoulliMod10607_10604.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 10657 hn ho hp (by decide) hz
      exact (BernoulliMod10657_10654Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod10663_10660.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod10667_10664.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 10687 hn ho hp (by decide) hz
      exact (BernoulliMod10687_10684Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod10709_10706.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 10723 hn ho hp (by decide) hz
      exact (BernoulliMod10723_10720Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod10729_10726.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod10733_10730.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod10739_10736.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 10771 hn ho hp (by decide) hz
      exact (BernoulliMod10771_10768Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod10799_10796.excluded n hn ho hpn hz).elim
  · let : Fact p.Prime := ⟨hp⟩
    exact (PrimeRange10601_10800.excluded n p hn ho (by omega) hup hskip hpn hz).elim

theorem not_quartic_zero_of_composite_lt_10831_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < 10831 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_sq_with_6263 n 10831 hn ho hcomp hbound (by decide)
  intro p hp _ hlt hpn hne hz
  exact hne (eq_6263_of_prime_dvd_lt_10831_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_factor_count_bound_10831 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    if 6263 ∣ n then 6263 * 10831 ^ (n.primeFactorsList.length - 1) ≤ n
    else 10831 ^ n.primeFactorsList.length ≤ n := by
  apply quartic_zero_factor_count_bound_with_6263 n 10831 hn ho _ hz
  intro p hp hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_10831_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_6263_has_prime_cofactor_lt_10831_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 10831 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 10831 ≤ q ∧ q < 10831 ^ 2 ∧ n = 6263 * q ∧ q ≡ 3289 [MOD 6262] := by
  apply quartic_zero_6263_has_prime_cofactor_of_exceptional_bound n 10831 hn ho hcomp hp hbound _ hz
  intro p hprime hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_10831_of_quartic_zero n p hn ho hprime hlt hpn hz)

theorem shortBernoulliIndex_gcd_10831 (n p : ℕ) (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime)
    (hbound : p ≤ 2 * (6263 * 10831))
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    g = 1 ∨ g = 6263 ∨ (g.Prime ∧ 10831 ≤ g) := by
  apply shortBernoulliIndex_gcd_of_small_prime_with_6263 n p 10831 hn ho hp (by decide)
    hbound _ hz
  intro q hq hqn hne
  by_contra! h
  exact hne (eq_6263_of_prime_dvd_lt_10831_of_quartic_zero n q hn ho hq h hqn hz)

/-- The extended index filter tests primes through twice the square of 10831. -/
theorem shortBernoulliIndex_gcd_twice_10831_sq (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hbound : p ≤ 2 * 10831 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    g = 1 ∨ g = 6263 ∨ (g.Prime ∧ 10831 ≤ g) ∨
      ∃ q, q.Prime ∧ 10831 ≤ q ∧ q ≠ 6263 ∧ g = 6263 * q := by
  apply shortBernoulliIndex_gcd_of_prime_lt_twice_floor_sq n p 10831 hn ho hp hbound _ hz
  intro q hq hqn hne
  by_contra! h
  exact hne (eq_6263_of_prime_dvd_lt_10831_of_quartic_zero n q hn ho hq h hqn hz)

/-- The factor restrictions for the reduced index gcd hold at every prime. -/
theorem shortBernoulliIndex_gcd_factor_restrictions_10831 (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    (¬ 6263 ^ 2 ∣ g) ∧ (∀ q : ℕ, q.Prime → q ∣ g → q ≠ 6263 → 10831 ≤ q) := by
  apply shortBernoulliIndex_gcd_factor_restrictions n p 10831 hn ho _ hz
  intro q hq hqn hne
  by_contra! h
  exact hne (eq_6263_of_prime_dvd_lt_10831_of_quartic_zero n q hn ho hq h hqn hz)

end OMA.A284760
