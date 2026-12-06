import PrimeBatch9200
-- Generate with generate_prime_range.py 9201 9400 OUTPUT --batch-size 1 --coverage-size 64 --exclude 9221 --exclude 9277 --exclude 9311 --exclude 9323 --exclude 9337 --exclude 9349 --exclude 9377.
import PrimeRange9201_9400
-- Generate each replacement at degree three below the prime with --prime-screen.
-- Also pass --coprime-rows for 9221, 9311.
import BernoulliMod9221_9218Coprime
import BernoulliMod9277_9274
import BernoulliMod9311_9308Coprime
import BernoulliMod9323_9320
import BernoulliMod9337_9334
import BernoulliMod9349_9346
import BernoulliMod9377_9374

namespace OMA.A284760

open Finset

/-- Among prime divisors below 9403, the only possible exception is 6263. -/
theorem eq_6263_of_prime_dvd_lt_9403_of_quartic_zero (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hlt : p < 9403) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : p = 6263 := by
  by_cases hsmall : p < 9203
  · exact eq_6263_of_prime_dvd_lt_9203_of_quartic_zero n p hn ho hp hsmall hpn hz
  have hgap : ∀ q : Fin 2, ¬ (9401 + q.val).Prime := by
    intro q
    fin_cases q <;> norm_num
  have hup : p ≤ 9400 := by
    by_contra! h
    have heq : 9401 + (p - 9401) = p := by omega
    exact hgap ⟨p - 9401, by omega⟩ (heq.symm ▸ hp)
  by_cases hskip : p ∈ ([9221, 9277, 9311, 9323, 9337, 9349, 9377] : List ℕ)
  · simp at hskip
    rcases hskip with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hc := quartic_zero_coprime_pred_lt_12527 n 9221 hn ho hp (by decide) hz
      exact (BernoulliMod9221_9218Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod9277_9274.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 9311 hn ho hp (by decide) hz
      exact (BernoulliMod9311_9308Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod9323_9320.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod9337_9334.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod9349_9346.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod9377_9374.excluded n hn ho hpn hz).elim
  · let : Fact p.Prime := ⟨hp⟩
    exact (PrimeRange9201_9400.excluded n p hn ho (by omega) hup hskip hpn hz).elim

theorem not_quartic_zero_of_composite_lt_9403_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < 9403 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_sq_with_6263 n 9403 hn ho hcomp hbound (by decide)
  intro p hp _ hlt hpn hne hz
  exact hne (eq_6263_of_prime_dvd_lt_9403_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_factor_count_bound_9403 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    if 6263 ∣ n then 6263 * 9403 ^ (n.primeFactorsList.length - 1) ≤ n
    else 9403 ^ n.primeFactorsList.length ≤ n := by
  apply quartic_zero_factor_count_bound_with_6263 n 9403 hn ho _ hz
  intro p hp hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_9403_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_6263_has_prime_cofactor_lt_9403_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 9403 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9403 ≤ q ∧ q < 9403 ^ 2 ∧ n = 6263 * q ∧ q ≡ 3289 [MOD 6262] := by
  apply quartic_zero_6263_has_prime_cofactor_of_exceptional_bound n 9403 hn ho hcomp hp hbound _ hz
  intro p hprime hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_9403_of_quartic_zero n p hn ho hprime hlt hpn hz)

end OMA.A284760
