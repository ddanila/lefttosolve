import PrimeBatch6262
import ExceptionalPrimeBound
-- Generate the range with generate_prime_range.py 6263 6469 OUTPUT --batch-size 1 --coverage-size 8 --exclude 6263 --exclude 6287 --exclude 6343 --exclude 6373 --exclude 6449.
-- Generate each replacement with generate_bernoulli_certificate.py PRIME DEGREE OUTPUT --prime-screen.
import PrimeRange6263_6469
import BernoulliMod6287_6284
import BernoulliMod6343_6340
import BernoulliMod6373_6370
import BernoulliMod6449_6446

namespace OMA.A284760

open Finset

/-- Among prime divisors below 6473, the only possible exception is 6263. -/
theorem eq_6263_of_prime_dvd_lt_6473_of_quartic_zero (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hlt : p < 6473) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : p = 6263 := by
  by_contra hne
  have hfloor := prime_dvd_ge_6263_of_quartic_zero n p hn ho hp hpn hz
  have hgap : ∀ q : Fin 3, ¬ (6470 + q.val).Prime := by
    intro q
    fin_cases q <;> norm_num
  have hup : p ≤ 6469 := by
    by_contra! h
    have heq : 6470 + (p - 6470) = p := by omega
    exact hgap ⟨p - 6470, by omega⟩ (heq.symm ▸ hp)
  by_cases hskip : p ∈ ([6287, 6343, 6373, 6449] : List ℕ)
  · simp at hskip
    rcases hskip with rfl | rfl | rfl | rfl
    · exact BernoulliMod6287_6284.excluded n hn ho hpn hz
    · exact BernoulliMod6343_6340.excluded n hn ho hpn hz
    · exact BernoulliMod6373_6370.excluded n hn ho hpn hz
    · exact BernoulliMod6449_6446.excluded n hn ho hpn hz
  · let : Fact p.Prime := ⟨hp⟩
    exact PrimeRange6263_6469.excluded n p hn ho hfloor hup (by simpa [hne] using hskip) hpn hz

theorem not_quartic_zero_of_composite_lt_6473_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < 6473 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_sq_with_6263 n 6473 hn ho hcomp hbound (by decide)
  intro p hp _ hlt hpn hne hz
  exact hne (eq_6263_of_prime_dvd_lt_6473_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_factor_count_bound_6473 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    if 6263 ∣ n then 6263 * 6473 ^ (n.primeFactorsList.length - 1) ≤ n
    else 6473 ^ n.primeFactorsList.length ≤ n := by
  apply quartic_zero_factor_count_bound_with_6263 n 6473 hn ho _ hz
  intro p hp hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_6473_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_6263_has_prime_cofactor_lt_6473_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 6473 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 6473 ≤ q ∧ q < 6473 ^ 2 ∧ n = 6263 * q ∧ q ≡ 3289 [MOD 6262] := by
  apply quartic_zero_6263_has_prime_cofactor_of_exceptional_bound n 6473 hn ho hcomp hp hbound _ hz
  intro p hprime hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_6473_of_quartic_zero n p hn ho hprime hlt hpn hz)

end OMA.A284760
