import PrimeBatch8599
-- Generate with generate_prime_range.py 8600 8783 OUTPUT --batch-size 1 --coverage-size 64 --exclude 8609 --exclude 8623 --exclude 8627 --exclude 8629 --exclude 8641 --exclude 8647 --exclude 8663 --exclude 8669 --exclude 8677 --exclude 8689 --exclude 8699 --exclude 8719 --exclude 8731 --exclude 8747 --exclude 8753 --exclude 8779 --exclude 8783.
import PrimeRange8600_8783
-- Generate each replacement at degree three below the prime with --prime-screen.
-- Also pass --coprime-rows for 8647, 8677, 8719, 8731.
import BernoulliMod8609_8606
import BernoulliMod8623_8620
import BernoulliMod8627_8624
import BernoulliMod8629_8626
import BernoulliMod8641_8638
import BernoulliMod8647_8644Coprime
import BernoulliMod8663_8660
import BernoulliMod8669_8666
import BernoulliMod8677_8674Coprime
import BernoulliMod8689_8686
import BernoulliMod8699_8696
import BernoulliMod8719_8716Coprime
import BernoulliMod8731_8728Coprime
import BernoulliMod8747_8744
import BernoulliMod8753_8750
import BernoulliMod8779_8776
import BernoulliMod8783_8780

namespace OMA.A284760

open Finset

/-- Among prime divisors below 8803, the only possible exception is 6263. -/
theorem eq_6263_of_prime_dvd_lt_8803_of_quartic_zero (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hlt : p < 8803) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : p = 6263 := by
  by_cases hsmall : p < 8609
  · exact eq_6263_of_prime_dvd_lt_8609_of_quartic_zero n p hn ho hp hsmall hpn hz
  have hgap : ∀ q : Fin 19, ¬ (8784 + q.val).Prime := by
    intro q
    fin_cases q <;> norm_num
  have hup : p ≤ 8783 := by
    by_contra! h
    have heq : 8784 + (p - 8784) = p := by omega
    exact hgap ⟨p - 8784, by omega⟩ (heq.symm ▸ hp)
  by_cases hskip : p ∈ ([8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8689, 8699, 8719, 8731, 8747, 8753, 8779, 8783] : List ℕ)
  · simp at hskip
    rcases hskip with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (BernoulliMod8609_8606.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod8623_8620.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod8627_8624.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod8629_8626.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod8641_8638.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 8647 hn ho hp (by decide) hz
      exact (BernoulliMod8647_8644Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod8663_8660.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod8669_8666.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 8677 hn ho hp (by decide) hz
      exact (BernoulliMod8677_8674Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod8689_8686.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod8699_8696.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 8719 hn ho hp (by decide) hz
      exact (BernoulliMod8719_8716Coprime.excluded n hn ho hpn hc hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 8731 hn ho hp (by decide) hz
      exact (BernoulliMod8731_8728Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod8747_8744.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod8753_8750.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod8779_8776.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod8783_8780.excluded n hn ho hpn hz).elim
  · let : Fact p.Prime := ⟨hp⟩
    exact (PrimeRange8600_8783.excluded n p hn ho (by omega) hup hskip hpn hz).elim

theorem not_quartic_zero_of_composite_lt_8803_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < 8803 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_sq_with_6263 n 8803 hn ho hcomp hbound (by decide)
  intro p hp _ hlt hpn hne hz
  exact hne (eq_6263_of_prime_dvd_lt_8803_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_factor_count_bound_8803 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    if 6263 ∣ n then 6263 * 8803 ^ (n.primeFactorsList.length - 1) ≤ n
    else 8803 ^ n.primeFactorsList.length ≤ n := by
  apply quartic_zero_factor_count_bound_with_6263 n 8803 hn ho _ hz
  intro p hp hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_8803_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_6263_has_prime_cofactor_lt_8803_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 8803 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 8803 ≤ q ∧ q < 8803 ^ 2 ∧ n = 6263 * q ∧ q ≡ 3289 [MOD 6262] := by
  apply quartic_zero_6263_has_prime_cofactor_of_exceptional_bound n 8803 hn ho hcomp hp hbound _ hz
  intro p hprime hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_8803_of_quartic_zero n p hn ho hprime hlt hpn hz)

end OMA.A284760
