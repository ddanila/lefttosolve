import PrimeBatch7993
-- Generate with generate_prime_range.py 7994 8191 OUTPUT --batch-size 1 --coverage-size 64 --exclude 8011 --exclude 8039 --exclude 8059 --exclude 8069 --exclude 8087 --exclude 8089 --exclude 8101 --exclude 8123 --exclude 8161 --exclude 8179 --exclude 8191.
import PrimeRange7994_8191
-- Generate each replacement at degree three below the prime with --prime-screen.
-- Also pass --coprime-rows for 8011, 8089, 8161, 8191.
import BernoulliMod8011_8008Coprime
import BernoulliMod8039_8036
import BernoulliMod8059_8056
import BernoulliMod8069_8066
import BernoulliMod8087_8084
import BernoulliMod8089_8086Coprime
import BernoulliMod8101_8098
import BernoulliMod8123_8120
import BernoulliMod8161_8158Coprime
import BernoulliMod8179_8176
import BernoulliMod8191_8188Coprime

namespace OMA.A284760

open Finset

/-- Among prime divisors below 8209, the only possible exception is 6263. -/
theorem eq_6263_of_prime_dvd_lt_8209_of_quartic_zero (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hlt : p < 8209) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : p = 6263 := by
  by_cases hsmall : p < 8009
  · exact eq_6263_of_prime_dvd_lt_8009_of_quartic_zero n p hn ho hp hsmall hpn hz
  have hgap : ∀ q : Fin 17, ¬ (8192 + q.val).Prime := by
    intro q
    fin_cases q <;> norm_num
  have hup : p ≤ 8191 := by
    by_contra! h
    have heq : 8192 + (p - 8192) = p := by omega
    exact hgap ⟨p - 8192, by omega⟩ (heq.symm ▸ hp)
  by_cases hskip : p ∈ ([8011, 8039, 8059, 8069, 8087, 8089, 8101, 8123, 8161, 8179, 8191] : List ℕ)
  · simp at hskip
    rcases hskip with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hc := quartic_zero_coprime_pred_lt_12527 n 8011 hn ho hp (by decide) hz
      exact (BernoulliMod8011_8008Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod8039_8036.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod8059_8056.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod8069_8066.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod8087_8084.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 8089 hn ho hp (by decide) hz
      exact (BernoulliMod8089_8086Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod8101_8098.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod8123_8120.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 8161 hn ho hp (by decide) hz
      exact (BernoulliMod8161_8158Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod8179_8176.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 8191 hn ho hp (by decide) hz
      exact (BernoulliMod8191_8188Coprime.excluded n hn ho hpn hc hz).elim
  · let : Fact p.Prime := ⟨hp⟩
    exact (PrimeRange7994_8191.excluded n p hn ho (by omega) hup hskip hpn hz).elim

theorem not_quartic_zero_of_composite_lt_8209_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < 8209 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_sq_with_6263 n 8209 hn ho hcomp hbound (by decide)
  intro p hp _ hlt hpn hne hz
  exact hne (eq_6263_of_prime_dvd_lt_8209_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_factor_count_bound_8209 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    if 6263 ∣ n then 6263 * 8209 ^ (n.primeFactorsList.length - 1) ≤ n
    else 8209 ^ n.primeFactorsList.length ≤ n := by
  apply quartic_zero_factor_count_bound_with_6263 n 8209 hn ho _ hz
  intro p hp hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_8209_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_6263_has_prime_cofactor_lt_8209_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 8209 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 8209 ≤ q ∧ q < 8209 ^ 2 ∧ n = 6263 * q ∧ q ≡ 3289 [MOD 6262] := by
  apply quartic_zero_6263_has_prime_cofactor_of_exceptional_bound n 8209 hn ho hcomp hp hbound _ hz
  intro p hprime hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_8209_of_quartic_zero n p hn ho hprime hlt hpn hz)

end OMA.A284760
