import PrimeBatch6469
-- Generate with generate_prime_range.py 6470 6607 OUTPUT --batch-size 1 --coverage-size 8 --exclude 6569.
import PrimeRange6470_6607
-- Generate with generate_bernoulli_certificate.py 6569 6566 OUTPUT --prime-screen.
import BernoulliMod6569_6566

namespace OMA.A284760

open Finset

/-- Among prime divisors below 6619, the only possible exception is 6263. -/
theorem eq_6263_of_prime_dvd_lt_6619_of_quartic_zero (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hlt : p < 6619) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : p = 6263 := by
  by_cases hsmall : p < 6473
  · exact eq_6263_of_prime_dvd_lt_6473_of_quartic_zero n p hn ho hp hsmall hpn hz
  have hgap : ∀ q : Fin 11, ¬ (6608 + q.val).Prime := by
    intro q
    fin_cases q <;> norm_num
  have hup : p ≤ 6607 := by
    by_contra! h
    have heq : 6608 + (p - 6608) = p := by omega
    exact hgap ⟨p - 6608, by omega⟩ (heq.symm ▸ hp)
  by_cases hskip : p = 6569
  · subst p
    exact (BernoulliMod6569_6566.excluded n hn ho hpn hz).elim
  · let : Fact p.Prime := ⟨hp⟩
    exact (PrimeRange6470_6607.excluded n p hn ho (by omega) hup (by simpa using hskip)
      hpn hz).elim

theorem not_quartic_zero_of_composite_lt_6619_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < 6619 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_sq_with_6263 n 6619 hn ho hcomp hbound (by decide)
  intro p hp _ hlt hpn hne hz
  exact hne (eq_6263_of_prime_dvd_lt_6619_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_factor_count_bound_6619 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    if 6263 ∣ n then 6263 * 6619 ^ (n.primeFactorsList.length - 1) ≤ n
    else 6619 ^ n.primeFactorsList.length ≤ n := by
  apply quartic_zero_factor_count_bound_with_6263 n 6619 hn ho _ hz
  intro p hp hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_6619_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_6263_has_prime_cofactor_lt_6619_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 6619 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 6619 ≤ q ∧ q < 6619 ^ 2 ∧ n = 6263 * q ∧ q ≡ 3289 [MOD 6262] := by
  apply quartic_zero_6263_has_prime_cofactor_of_exceptional_bound n 6619 hn ho hcomp hp hbound _ hz
  intro p hprime hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_6619_of_quartic_zero n p hn ho hprime hlt hpn hz)

end OMA.A284760
