import PrimeBatch6997
-- Generate with generate_prime_range.py 6998 7207 OUTPUT --batch-size 1 --coverage-size 64 --exclude 7057 --exclude 7069 --exclude 7187 --exclude 7207.
import PrimeRange6998_7207
-- Generate each replacement at degree three below the prime with --prime-screen.
import BernoulliMod7057_7054
import BernoulliMod7069_7066
import BernoulliMod7187_7184
import BernoulliMod7207_7204

namespace OMA.A284760

open Finset

/-- Among prime divisors below 7211, the only possible exception is 6263. -/
theorem eq_6263_of_prime_dvd_lt_7211_of_quartic_zero (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hlt : p < 7211) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : p = 6263 := by
  by_cases hsmall : p < 7001
  · exact eq_6263_of_prime_dvd_lt_7001_of_quartic_zero n p hn ho hp hsmall hpn hz
  have hgap : ∀ q : Fin 3, ¬ (7208 + q.val).Prime := by
    intro q
    fin_cases q <;> norm_num
  have hup : p ≤ 7207 := by
    by_contra! h
    have heq : 7208 + (p - 7208) = p := by omega
    exact hgap ⟨p - 7208, by omega⟩ (heq.symm ▸ hp)
  by_cases hskip : p ∈ ([7057, 7069, 7187, 7207] : List ℕ)
  · simp at hskip
    rcases hskip with rfl | rfl | rfl | rfl
    · exact (BernoulliMod7057_7054.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod7069_7066.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod7187_7184.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod7207_7204.excluded n hn ho hpn hz).elim
  · let : Fact p.Prime := ⟨hp⟩
    exact (PrimeRange6998_7207.excluded n p hn ho (by omega) hup hskip hpn hz).elim

theorem not_quartic_zero_of_composite_lt_7211_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < 7211 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_sq_with_6263 n 7211 hn ho hcomp hbound (by decide)
  intro p hp _ hlt hpn hne hz
  exact hne (eq_6263_of_prime_dvd_lt_7211_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_factor_count_bound_7211 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    if 6263 ∣ n then 6263 * 7211 ^ (n.primeFactorsList.length - 1) ≤ n
    else 7211 ^ n.primeFactorsList.length ≤ n := by
  apply quartic_zero_factor_count_bound_with_6263 n 7211 hn ho _ hz
  intro p hp hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_7211_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_6263_has_prime_cofactor_lt_7211_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 7211 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 7211 ≤ q ∧ q < 7211 ^ 2 ∧ n = 6263 * q ∧ q ≡ 3289 [MOD 6262] := by
  apply quartic_zero_6263_has_prime_cofactor_of_exceptional_bound n 7211 hn ho hcomp hp hbound _ hz
  intro p hprime hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_7211_of_quartic_zero n p hn ho hprime hlt hpn hz)

end OMA.A284760
