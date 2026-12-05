import PrimeBatch8999
-- Generate with generate_prime_range.py 9000 9200 OUTPUT --batch-size 1 --coverage-size 64 --exclude 9011 --exclude 9013 --exclude 9041 --exclude 9043 --exclude 9059 --exclude 9103 --exclude 9133 --exclude 9137 --exclude 9199.
import PrimeRange9000_9200
-- Generate each replacement at degree three below the prime with --prime-screen.
-- Also pass --coprime-rows for 9011, 9013, 9041, 9043, 9133, 9199.
import BernoulliMod9011_9008Coprime
import BernoulliMod9013_9010Coprime
import BernoulliMod9041_9038Coprime
import BernoulliMod9043_9040Coprime
import BernoulliMod9059_9056
import BernoulliMod9103_9100
import BernoulliMod9133_9130Coprime
import BernoulliMod9137_9134
import BernoulliMod9199_9196Coprime

namespace OMA.A284760

open Finset

/-- Among prime divisors below 9203, the only possible exception is 6263. -/
theorem eq_6263_of_prime_dvd_lt_9203_of_quartic_zero (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hlt : p < 9203) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : p = 6263 := by
  by_cases hsmall : p < 9001
  · exact eq_6263_of_prime_dvd_lt_9001_of_quartic_zero n p hn ho hp hsmall hpn hz
  have hgap : ∀ q : Fin 2, ¬ (9201 + q.val).Prime := by
    intro q
    fin_cases q <;> norm_num
  have hup : p ≤ 9200 := by
    by_contra! h
    have heq : 9201 + (p - 9201) = p := by omega
    exact hgap ⟨p - 9201, by omega⟩ (heq.symm ▸ hp)
  by_cases hskip : p ∈ ([9011, 9013, 9041, 9043, 9059, 9103, 9133, 9137, 9199] : List ℕ)
  · simp at hskip
    rcases hskip with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hc := quartic_zero_coprime_pred_lt_12527 n 9011 hn ho hp (by decide) hz
      exact (BernoulliMod9011_9008Coprime.excluded n hn ho hpn hc hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 9013 hn ho hp (by decide) hz
      exact (BernoulliMod9013_9010Coprime.excluded n hn ho hpn hc hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 9041 hn ho hp (by decide) hz
      exact (BernoulliMod9041_9038Coprime.excluded n hn ho hpn hc hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 9043 hn ho hp (by decide) hz
      exact (BernoulliMod9043_9040Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod9059_9056.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod9103_9100.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 9133 hn ho hp (by decide) hz
      exact (BernoulliMod9133_9130Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod9137_9134.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 9199 hn ho hp (by decide) hz
      exact (BernoulliMod9199_9196Coprime.excluded n hn ho hpn hc hz).elim
  · let : Fact p.Prime := ⟨hp⟩
    exact (PrimeRange9000_9200.excluded n p hn ho (by omega) hup hskip hpn hz).elim

theorem not_quartic_zero_of_composite_lt_9203_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < 9203 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_sq_with_6263 n 9203 hn ho hcomp hbound (by decide)
  intro p hp _ hlt hpn hne hz
  exact hne (eq_6263_of_prime_dvd_lt_9203_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_factor_count_bound_9203 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    if 6263 ∣ n then 6263 * 9203 ^ (n.primeFactorsList.length - 1) ≤ n
    else 9203 ^ n.primeFactorsList.length ≤ n := by
  apply quartic_zero_factor_count_bound_with_6263 n 9203 hn ho _ hz
  intro p hp hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_9203_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_6263_has_prime_cofactor_lt_9203_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 9203 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 9203 ≤ q ∧ q < 9203 ^ 2 ∧ n = 6263 * q ∧ q ≡ 3289 [MOD 6262] := by
  apply quartic_zero_6263_has_prime_cofactor_of_exceptional_bound n 9203 hn ho hcomp hp hbound _ hz
  intro p hprime hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_9203_of_quartic_zero n p hn ho hprime hlt hpn hz)

end OMA.A284760
