import PrimeBatch7591
-- Generate with generate_prime_range.py 7592 7793 OUTPUT --batch-size 1 --coverage-size 64 --exclude 7607 --exclude 7643 --exclude 7687 --exclude 7691 --exclude 7727.
import PrimeRange7592_7793
-- Generate each replacement at degree three below the prime with --prime-screen.
import BernoulliMod7607_7604
import BernoulliMod7643_7640
import BernoulliMod7687_7684
import BernoulliMod7691_7688
import BernoulliMod7727_7724

namespace OMA.A284760

open Finset

/-- Among prime divisors below 7817, the only possible exception is 6263. -/
theorem eq_6263_of_prime_dvd_lt_7817_of_quartic_zero (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hlt : p < 7817) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : p = 6263 := by
  by_cases hsmall : p < 7603
  · exact eq_6263_of_prime_dvd_lt_7603_of_quartic_zero n p hn ho hp hsmall hpn hz
  have hgap : ∀ q : Fin 23, ¬ (7794 + q.val).Prime := by
    intro q
    fin_cases q <;> norm_num
  have hup : p ≤ 7793 := by
    by_contra! h
    have heq : 7794 + (p - 7794) = p := by omega
    exact hgap ⟨p - 7794, by omega⟩ (heq.symm ▸ hp)
  by_cases hskip : p ∈ ([7607, 7643, 7687, 7691, 7727] : List ℕ)
  · simp at hskip
    rcases hskip with rfl | rfl | rfl | rfl | rfl
    · exact (BernoulliMod7607_7604.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod7643_7640.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod7687_7684.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod7691_7688.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod7727_7724.excluded n hn ho hpn hz).elim
  · let : Fact p.Prime := ⟨hp⟩
    exact (PrimeRange7592_7793.excluded n p hn ho (by omega) hup hskip hpn hz).elim

theorem not_quartic_zero_of_composite_lt_7817_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < 7817 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_sq_with_6263 n 7817 hn ho hcomp hbound (by decide)
  intro p hp _ hlt hpn hne hz
  exact hne (eq_6263_of_prime_dvd_lt_7817_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_factor_count_bound_7817 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    if 6263 ∣ n then 6263 * 7817 ^ (n.primeFactorsList.length - 1) ≤ n
    else 7817 ^ n.primeFactorsList.length ≤ n := by
  apply quartic_zero_factor_count_bound_with_6263 n 7817 hn ho _ hz
  intro p hp hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_7817_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_6263_has_prime_cofactor_lt_7817_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 7817 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 7817 ≤ q ∧ q < 7817 ^ 2 ∧ n = 6263 * q ∧ q ≡ 3289 [MOD 6262] := by
  apply quartic_zero_6263_has_prime_cofactor_of_exceptional_bound n 7817 hn ho hcomp hp hbound _ hz
  intro p hprime hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_7817_of_quartic_zero n p hn ho hprime hlt hpn hz)

theorem shortBernoulliIndex_gcd_7817 (n p : ℕ) (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime)
    (hbound : p ≤ 2 * (6263 * 7817))
    (hz : n ^ 4 ∣ ∑ i ∈ Finset.Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    g = 1 ∨ g = 6263 ∨ (g.Prime ∧ 7817 ≤ g) := by
  apply shortBernoulliIndex_gcd_of_small_prime_with_6263 n p 7817 hn ho hp (by decide)
    hbound _ hz
  intro q hq hqn hne
  by_contra! h
  exact hne (eq_6263_of_prime_dvd_lt_7817_of_quartic_zero n q hn ho hq h hqn hz)

/-- A tested prime through twice the least possible factor has a
predecessor coprime to every odd quartic zero. -/
theorem quartic_zero_coprime_pred_lt_12527 (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hlt : p < 12527)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : n.Coprime (p - 1) := by
  apply Nat.coprime_of_dvd
  intro q hq hqn hqp
  have hql : 6263 ≤ q := by
    by_cases he : q = 6263
    · omega
    · by_contra! h
      exact he (eq_6263_of_prime_dvd_lt_7817_of_quartic_zero n q hn ho hq (by omega) hqn hz)
  have hp2 := hp.two_le
  have hqodd := ho.coprime_two_left.coprime_dvd_right hqn
  by_cases he : p = 2
  · subst p
    exact hq.not_dvd_one hqp
  have heven : 2 ∣ p - 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two he
    exact ⟨k, by omega⟩
  have hh := Nat.le_of_dvd (by omega : 0 < p - 1) (hqodd.mul_dvd_of_dvd_of_dvd heven hqp)
  omega

end OMA.A284760
