import PrimeBatch7793
-- Generate with generate_prime_range.py 7794 7993 OUTPUT --batch-size 1 --coverage-size 64 --exclude 7817 --exclude 7823 --exclude 7829 --exclude 7901 --exclude 7907 --exclude 7919 --exclude 7927 --exclude 7937 --exclude 7949 --exclude 7951 --exclude 7963.
import PrimeRange7794_7993
-- Generate each replacement at degree three below the prime with --prime-screen.
-- For 7901 also pass --coprime-rows.
import BernoulliMod7817_7814
import BernoulliMod7823_7820
import BernoulliMod7829_7826
import BernoulliMod7901_7898Coprime
import BernoulliMod7907_7904
import BernoulliMod7919_7916
import BernoulliMod7927_7924
import BernoulliMod7937_7934
import BernoulliMod7949_7946
import BernoulliMod7951_7948
import BernoulliMod7963_7960

namespace OMA.A284760

open Finset

/-- Among prime divisors below 8009, the only possible exception is 6263. -/
theorem eq_6263_of_prime_dvd_lt_8009_of_quartic_zero (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hlt : p < 8009) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : p = 6263 := by
  by_cases hsmall : p < 7817
  · exact eq_6263_of_prime_dvd_lt_7817_of_quartic_zero n p hn ho hp hsmall hpn hz
  have hgap : ∀ q : Fin 15, ¬ (7994 + q.val).Prime := by
    intro q
    fin_cases q <;> norm_num
  have hup : p ≤ 7993 := by
    by_contra! h
    have heq : 7994 + (p - 7994) = p := by omega
    exact hgap ⟨p - 7994, by omega⟩ (heq.symm ▸ hp)
  by_cases hskip : p ∈ ([7817, 7823, 7829, 7901, 7907, 7919, 7927, 7937, 7949, 7951, 7963] : List ℕ)
  · simp at hskip
    rcases hskip with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (BernoulliMod7817_7814.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod7823_7820.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod7829_7826.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 7901 hn ho hp (by decide) hz
      exact (BernoulliMod7901_7898Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod7907_7904.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod7919_7916.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod7927_7924.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod7937_7934.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod7949_7946.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod7951_7948.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod7963_7960.excluded n hn ho hpn hz).elim
  · let : Fact p.Prime := ⟨hp⟩
    exact (PrimeRange7794_7993.excluded n p hn ho (by omega) hup hskip hpn hz).elim

theorem not_quartic_zero_of_composite_lt_8009_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < 8009 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_sq_with_6263 n 8009 hn ho hcomp hbound (by decide)
  intro p hp _ hlt hpn hne hz
  exact hne (eq_6263_of_prime_dvd_lt_8009_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_factor_count_bound_8009 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    if 6263 ∣ n then 6263 * 8009 ^ (n.primeFactorsList.length - 1) ≤ n
    else 8009 ^ n.primeFactorsList.length ≤ n := by
  apply quartic_zero_factor_count_bound_with_6263 n 8009 hn ho _ hz
  intro p hp hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_8009_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_6263_has_prime_cofactor_lt_8009_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 8009 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 8009 ≤ q ∧ q < 8009 ^ 2 ∧ n = 6263 * q ∧ q ≡ 3289 [MOD 6262] := by
  apply quartic_zero_6263_has_prime_cofactor_of_exceptional_bound n 8009 hn ho hcomp hp hbound _ hz
  intro p hprime hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_8009_of_quartic_zero n p hn ho hprime hlt hpn hz)

end OMA.A284760
