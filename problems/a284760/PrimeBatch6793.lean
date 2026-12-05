import PrimeBatch6607
-- Generate with generate_prime_range.py 6608 6793 OUTPUT --batch-size 1 --coverage-size 8 --exclude 6619 --exclude 6659 --exclude 6763 --exclude 6779.
import PrimeRange6608_6793
-- Generate each replacement at degree three below the prime with --prime-screen.
import BernoulliMod6619_6616
import BernoulliMod6659_6656
import BernoulliMod6763_6760
import BernoulliMod6779_6776

namespace OMA.A284760

open Finset

/-- Among prime divisors below 6803, the only possible exception is 6263. -/
theorem eq_6263_of_prime_dvd_lt_6803_of_quartic_zero (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hlt : p < 6803) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : p = 6263 := by
  by_cases hsmall : p < 6619
  · exact eq_6263_of_prime_dvd_lt_6619_of_quartic_zero n p hn ho hp hsmall hpn hz
  have hgap : ∀ q : Fin 9, ¬ (6794 + q.val).Prime := by
    intro q
    fin_cases q <;> norm_num
  have hup : p ≤ 6793 := by
    by_contra! h
    have heq : 6794 + (p - 6794) = p := by omega
    exact hgap ⟨p - 6794, by omega⟩ (heq.symm ▸ hp)
  by_cases hskip : p ∈ ([6619, 6659, 6763, 6779] : List ℕ)
  · simp at hskip
    rcases hskip with rfl | rfl | rfl | rfl
    · exact (BernoulliMod6619_6616.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod6659_6656.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod6763_6760.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod6779_6776.excluded n hn ho hpn hz).elim
  · let : Fact p.Prime := ⟨hp⟩
    exact (PrimeRange6608_6793.excluded n p hn ho (by omega) hup hskip hpn hz).elim

theorem not_quartic_zero_of_composite_lt_6803_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < 6803 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_sq_with_6263 n 6803 hn ho hcomp hbound (by decide)
  intro p hp _ hlt hpn hne hz
  exact hne (eq_6263_of_prime_dvd_lt_6803_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_factor_count_bound_6803 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    if 6263 ∣ n then 6263 * 6803 ^ (n.primeFactorsList.length - 1) ≤ n
    else 6803 ^ n.primeFactorsList.length ≤ n := by
  apply quartic_zero_factor_count_bound_with_6263 n 6803 hn ho _ hz
  intro p hp hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_6803_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_6263_has_prime_cofactor_lt_6803_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 6803 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 6803 ≤ q ∧ q < 6803 ^ 2 ∧ n = 6263 * q ∧ q ≡ 3289 [MOD 6262] := by
  apply quartic_zero_6263_has_prime_cofactor_of_exceptional_bound n 6803 hn ho hcomp hp hbound _ hz
  intro p hprime hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_6803_of_quartic_zero n p hn ho hprime hlt hpn hz)

end OMA.A284760
