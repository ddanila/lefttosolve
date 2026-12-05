import PrimeBatch8783
-- Generate with generate_prime_range.py 8784 8999 OUTPUT --batch-size 1 --coverage-size 64 --exclude 8819 --exclude 8821 --exclude 8831 --exclude 8837 --exclude 8839 --exclude 8849 --exclude 8893 --exclude 8923 --exclude 8929 --exclude 8933 --exclude 8951 --exclude 8963 --exclude 8999.
import PrimeRange8784_8999
-- Generate each replacement at degree three below the prime with --prime-screen.
-- Also pass --coprime-rows for 8821, 8831, 8893, 8923, 8933.
import BernoulliMod8819_8816
import BernoulliMod8821_8818Coprime
import BernoulliMod8831_8828Coprime
import BernoulliMod8837_8834
import BernoulliMod8839_8836
import BernoulliMod8849_8846
import BernoulliMod8893_8890Coprime
import BernoulliMod8923_8920Coprime
import BernoulliMod8929_8926
import BernoulliMod8933_8930Coprime
import BernoulliMod8951_8948
import BernoulliMod8963_8960
import BernoulliMod8999_8996

namespace OMA.A284760

open Finset

/-- Among prime divisors below 9001, the only possible exception is 6263. -/
theorem eq_6263_of_prime_dvd_lt_9001_of_quartic_zero (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hlt : p < 9001) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : p = 6263 := by
  by_cases hsmall : p < 8803
  · exact eq_6263_of_prime_dvd_lt_8803_of_quartic_zero n p hn ho hp hsmall hpn hz
  have hgap : ∀ q : Fin 1, ¬ (9000 + q.val).Prime := by
    intro q
    fin_cases q; norm_num
  have hup : p ≤ 8999 := by
    by_contra! h
    have heq : 9000 + (p - 9000) = p := by omega
    exact hgap ⟨p - 9000, by omega⟩ (heq.symm ▸ hp)
  by_cases hskip : p ∈ ([8819, 8821, 8831, 8837, 8839, 8849, 8893, 8923, 8929, 8933, 8951, 8963, 8999] : List ℕ)
  · simp at hskip
    rcases hskip with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (BernoulliMod8819_8816.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 8821 hn ho hp (by decide) hz
      exact (BernoulliMod8821_8818Coprime.excluded n hn ho hpn hc hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 8831 hn ho hp (by decide) hz
      exact (BernoulliMod8831_8828Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod8837_8834.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod8839_8836.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod8849_8846.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 8893 hn ho hp (by decide) hz
      exact (BernoulliMod8893_8890Coprime.excluded n hn ho hpn hc hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 8923 hn ho hp (by decide) hz
      exact (BernoulliMod8923_8920Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod8929_8926.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 8933 hn ho hp (by decide) hz
      exact (BernoulliMod8933_8930Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod8951_8948.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod8963_8960.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod8999_8996.excluded n hn ho hpn hz).elim
  · let : Fact p.Prime := ⟨hp⟩
    exact (PrimeRange8784_8999.excluded n p hn ho (by omega) hup hskip hpn hz).elim

theorem not_quartic_zero_of_composite_lt_9001_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < 9001 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_sq_with_6263 n 9001 hn ho hcomp hbound (by decide)
  intro p hp _ hlt hpn hne hz
  exact hne (eq_6263_of_prime_dvd_lt_9001_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_factor_count_bound_9001 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    if 6263 ∣ n then 6263 * 9001 ^ (n.primeFactorsList.length - 1) ≤ n
    else 9001 ^ n.primeFactorsList.length ≤ n := by
  apply quartic_zero_factor_count_bound_with_6263 n 9001 hn ho _ hz
  intro p hp hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_9001_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_6263_has_prime_cofactor_lt_9001_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 9001 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9001 ≤ q ∧ q < 9001 ^ 2 ∧ n = 6263 * q ∧ q ≡ 3289 [MOD 6262] := by
  apply quartic_zero_6263_has_prime_cofactor_of_exceptional_bound n 9001 hn ho hcomp hp hbound _ hz
  intro p hprime hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_9001_of_quartic_zero n p hn ho hprime hlt hpn hz)

end OMA.A284760
