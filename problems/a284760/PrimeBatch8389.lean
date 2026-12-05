import PrimeBatch8191
-- Generate with generate_prime_range.py 8192 8389 OUTPUT --batch-size 1 --coverage-size 64 --exclude 8209 --exclude 8219 --exclude 8221 --exclude 8231 --exclude 8293 --exclude 8317 --exclude 8369.
import PrimeRange8192_8389
-- Generate each replacement at degree three below the prime with --prime-screen.
-- Also pass --coprime-rows for 8293, 8317.
import BernoulliMod8209_8206
import BernoulliMod8219_8216
import BernoulliMod8221_8218
import BernoulliMod8231_8228
import BernoulliMod8293_8290Coprime
import BernoulliMod8317_8314Coprime
import BernoulliMod8369_8366

namespace OMA.A284760

open Finset

/-- Among prime divisors below 8419, the only possible exception is 6263. -/
theorem eq_6263_of_prime_dvd_lt_8419_of_quartic_zero (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hlt : p < 8419) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : p = 6263 := by
  by_cases hsmall : p < 8209
  · exact eq_6263_of_prime_dvd_lt_8209_of_quartic_zero n p hn ho hp hsmall hpn hz
  have hgap : ∀ q : Fin 29, ¬ (8390 + q.val).Prime := by
    intro q
    fin_cases q <;> norm_num
  have hup : p ≤ 8389 := by
    by_contra! h
    have heq : 8390 + (p - 8390) = p := by omega
    exact hgap ⟨p - 8390, by omega⟩ (heq.symm ▸ hp)
  by_cases hskip : p ∈ ([8209, 8219, 8221, 8231, 8293, 8317, 8369] : List ℕ)
  · simp at hskip
    rcases hskip with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (BernoulliMod8209_8206.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod8219_8216.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod8221_8218.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod8231_8228.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 8293 hn ho hp (by decide) hz
      exact (BernoulliMod8293_8290Coprime.excluded n hn ho hpn hc hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 8317 hn ho hp (by decide) hz
      exact (BernoulliMod8317_8314Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod8369_8366.excluded n hn ho hpn hz).elim
  · let : Fact p.Prime := ⟨hp⟩
    exact (PrimeRange8192_8389.excluded n p hn ho (by omega) hup hskip hpn hz).elim

theorem not_quartic_zero_of_composite_lt_8419_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < 8419 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_sq_with_6263 n 8419 hn ho hcomp hbound (by decide)
  intro p hp _ hlt hpn hne hz
  exact hne (eq_6263_of_prime_dvd_lt_8419_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_factor_count_bound_8419 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    if 6263 ∣ n then 6263 * 8419 ^ (n.primeFactorsList.length - 1) ≤ n
    else 8419 ^ n.primeFactorsList.length ≤ n := by
  apply quartic_zero_factor_count_bound_with_6263 n 8419 hn ho _ hz
  intro p hp hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_8419_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_6263_has_prime_cofactor_lt_8419_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 8419 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 8419 ≤ q ∧ q < 8419 ^ 2 ∧ n = 6263 * q ∧ q ≡ 3289 [MOD 6262] := by
  apply quartic_zero_6263_has_prime_cofactor_of_exceptional_bound n 8419 hn ho hcomp hp hbound _ hz
  intro p hprime hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_8419_of_quartic_zero n p hn ho hprime hlt hpn hz)

end OMA.A284760
