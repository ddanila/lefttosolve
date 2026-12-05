import PrimeBatch7393
-- Generate with generate_prime_range.py 7394 7591 OUTPUT --batch-size 1 --coverage-size 64 --exclude 7499 --exclude 7507 --exclude 7559.
import PrimeRange7394_7591
-- Generate each replacement at degree three below the prime with --prime-screen.
import BernoulliMod7499_7496
import BernoulliMod7507_7504
import BernoulliMod7559_7556

namespace OMA.A284760

open Finset

/-- Among prime divisors below 7603, the only possible exception is 6263. -/
theorem eq_6263_of_prime_dvd_lt_7603_of_quartic_zero (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hlt : p < 7603) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : p = 6263 := by
  by_cases hsmall : p < 7411
  · exact eq_6263_of_prime_dvd_lt_7411_of_quartic_zero n p hn ho hp hsmall hpn hz
  have hgap : ∀ q : Fin 11, ¬ (7592 + q.val).Prime := by
    intro q
    fin_cases q <;> norm_num
  have hup : p ≤ 7591 := by
    by_contra! h
    have heq : 7592 + (p - 7592) = p := by omega
    exact hgap ⟨p - 7592, by omega⟩ (heq.symm ▸ hp)
  by_cases hskip : p ∈ ([7499, 7507, 7559] : List ℕ)
  · simp at hskip
    rcases hskip with rfl | rfl | rfl
    · exact (BernoulliMod7499_7496.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod7507_7504.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod7559_7556.excluded n hn ho hpn hz).elim
  · let : Fact p.Prime := ⟨hp⟩
    exact (PrimeRange7394_7591.excluded n p hn ho (by omega) hup hskip hpn hz).elim

theorem not_quartic_zero_of_composite_lt_7603_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < 7603 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_sq_with_6263 n 7603 hn ho hcomp hbound (by decide)
  intro p hp _ hlt hpn hne hz
  exact hne (eq_6263_of_prime_dvd_lt_7603_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_factor_count_bound_7603 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    if 6263 ∣ n then 6263 * 7603 ^ (n.primeFactorsList.length - 1) ≤ n
    else 7603 ^ n.primeFactorsList.length ≤ n := by
  apply quartic_zero_factor_count_bound_with_6263 n 7603 hn ho _ hz
  intro p hp hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_7603_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_6263_has_prime_cofactor_lt_7603_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 7603 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 7603 ≤ q ∧ q < 7603 ^ 2 ∧ n = 6263 * q ∧ q ≡ 3289 [MOD 6262] := by
  apply quartic_zero_6263_has_prime_cofactor_of_exceptional_bound n 7603 hn ho hcomp hp hbound _ hz
  intro p hprime hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_7603_of_quartic_zero n p hn ho hprime hlt hpn hz)

end OMA.A284760
