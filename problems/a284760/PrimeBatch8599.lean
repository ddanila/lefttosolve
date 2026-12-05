import PrimeBatch8389
-- Generate with generate_prime_range.py 8390 8599 OUTPUT --batch-size 1 --coverage-size 64 --exclude 8419 --exclude 8429 --exclude 8443 --exclude 8447 --exclude 8467 --exclude 8527 --exclude 8537 --exclude 8573 --exclude 8597 --exclude 8599.
import PrimeRange8390_8599
-- Generate each replacement at degree three below the prime with --prime-screen.
-- Also pass --coprime-rows for 8419, 8443, 8527, 8537, 8597.
import BernoulliMod8419_8416Coprime
import BernoulliMod8429_8426
import BernoulliMod8443_8440Coprime
import BernoulliMod8447_8444
import BernoulliMod8467_8464
import BernoulliMod8527_8524Coprime
import BernoulliMod8537_8534Coprime
import BernoulliMod8573_8570
import BernoulliMod8597_8594Coprime
import BernoulliMod8599_8596

namespace OMA.A284760

open Finset

/-- Among prime divisors below 8609, the only possible exception is 6263. -/
theorem eq_6263_of_prime_dvd_lt_8609_of_quartic_zero (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hlt : p < 8609) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : p = 6263 := by
  by_cases hsmall : p < 8419
  · exact eq_6263_of_prime_dvd_lt_8419_of_quartic_zero n p hn ho hp hsmall hpn hz
  have hgap : ∀ q : Fin 9, ¬ (8600 + q.val).Prime := by
    intro q
    fin_cases q <;> norm_num
  have hup : p ≤ 8599 := by
    by_contra! h
    have heq : 8600 + (p - 8600) = p := by omega
    exact hgap ⟨p - 8600, by omega⟩ (heq.symm ▸ hp)
  by_cases hskip : p ∈ ([8419, 8429, 8443, 8447, 8467, 8527, 8537, 8573, 8597, 8599] : List ℕ)
  · simp at hskip
    rcases hskip with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hc := quartic_zero_coprime_pred_lt_12527 n 8419 hn ho hp (by decide) hz
      exact (BernoulliMod8419_8416Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod8429_8426.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 8443 hn ho hp (by decide) hz
      exact (BernoulliMod8443_8440Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod8447_8444.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod8467_8464.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 8527 hn ho hp (by decide) hz
      exact (BernoulliMod8527_8524Coprime.excluded n hn ho hpn hc hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 8537 hn ho hp (by decide) hz
      exact (BernoulliMod8537_8534Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod8573_8570.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 8597 hn ho hp (by decide) hz
      exact (BernoulliMod8597_8594Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod8599_8596.excluded n hn ho hpn hz).elim
  · let : Fact p.Prime := ⟨hp⟩
    exact (PrimeRange8390_8599.excluded n p hn ho (by omega) hup hskip hpn hz).elim

theorem not_quartic_zero_of_composite_lt_8609_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < 8609 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_sq_with_6263 n 8609 hn ho hcomp hbound (by decide)
  intro p hp _ hlt hpn hne hz
  exact hne (eq_6263_of_prime_dvd_lt_8609_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_factor_count_bound_8609 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    if 6263 ∣ n then 6263 * 8609 ^ (n.primeFactorsList.length - 1) ≤ n
    else 8609 ^ n.primeFactorsList.length ≤ n := by
  apply quartic_zero_factor_count_bound_with_6263 n 8609 hn ho _ hz
  intro p hp hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_8609_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_6263_has_prime_cofactor_lt_8609_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 8609 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 8609 ≤ q ∧ q < 8609 ^ 2 ∧ n = 6263 * q ∧ q ≡ 3289 [MOD 6262] := by
  apply quartic_zero_6263_has_prime_cofactor_of_exceptional_bound n 8609 hn ho hcomp hp hbound _ hz
  intro p hprime hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_8609_of_quartic_zero n p hn ho hprime hlt hpn hz)

end OMA.A284760
