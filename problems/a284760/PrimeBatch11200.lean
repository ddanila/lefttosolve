import PrimeBatch11000
-- Generate with generate_prime_range.py 11001 11200 OUTPUT --batch-size 1 --coverage-size 64
-- and --exclude 11003 --exclude 11027 --exclude 11047 --exclude 11059 --exclude 11069 --exclude 11083 --exclude 11087 --exclude 11093 --exclude 11117 --exclude 11119 --exclude 11149 --exclude 11161 --exclude 11171 --exclude 11173 --exclude 11177.
import PrimeRange11001_11200
-- Generate each replacement at degree three below the prime with --prime-screen.
-- Also pass --coprime-rows for 11119 and 11161.
import BernoulliMod11003_11000
import BernoulliMod11027_11024
import BernoulliMod11047_11044
import BernoulliMod11059_11056
import BernoulliMod11069_11066
import BernoulliMod11083_11080
import BernoulliMod11087_11084
import BernoulliMod11093_11090
import BernoulliMod11117_11114
import BernoulliMod11119_11116Coprime
import BernoulliMod11149_11146
import BernoulliMod11161_11158Coprime
import BernoulliMod11171_11168
import BernoulliMod11173_11170
import BernoulliMod11177_11174

namespace OMA.A284760

open Finset

/-- Among prime divisors below 11213, the only possible exception is 6263. -/
theorem eq_6263_of_prime_dvd_lt_11213_of_quartic_zero (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hlt : p < 11213) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : p = 6263 := by
  by_cases hsmall : p < 11003
  · exact eq_6263_of_prime_dvd_lt_11003_of_quartic_zero n p hn ho hp hsmall hpn hz
  have hgap : ∀ q : Fin 12, ¬ (11201 + q.val).Prime := by
    intro q
    fin_cases q <;> norm_num
  have hup : p ≤ 11200 := by
    by_contra! h
    have heq : 11201 + (p - 11201) = p := by omega
    exact hgap ⟨p - 11201, by omega⟩ (heq.symm ▸ hp)
  by_cases hskip : p ∈ ([11003, 11027, 11047, 11059, 11069, 11083, 11087, 11093, 11117, 11119, 11149, 11161, 11171, 11173, 11177] : List ℕ)
  · simp at hskip
    rcases hskip with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (BernoulliMod11003_11000.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod11027_11024.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod11047_11044.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod11059_11056.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod11069_11066.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod11083_11080.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod11087_11084.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod11093_11090.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod11117_11114.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 11119 hn ho hp (by decide) hz
      exact (BernoulliMod11119_11116Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod11149_11146.excluded n hn ho hpn hz).elim
    · have hc := quartic_zero_coprime_pred_lt_12527 n 11161 hn ho hp (by decide) hz
      exact (BernoulliMod11161_11158Coprime.excluded n hn ho hpn hc hz).elim
    · exact (BernoulliMod11171_11168.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod11173_11170.excluded n hn ho hpn hz).elim
    · exact (BernoulliMod11177_11174.excluded n hn ho hpn hz).elim
  · let : Fact p.Prime := ⟨hp⟩
    exact (PrimeRange11001_11200.excluded n p hn ho (by omega) hup hskip hpn hz).elim

theorem not_quartic_zero_of_composite_lt_11213_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < 11213 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_sq_with_6263 n 11213 hn ho hcomp hbound (by decide)
  intro p hp _ hlt hpn hne hz
  exact hne (eq_6263_of_prime_dvd_lt_11213_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_factor_count_bound_11213 (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    if 6263 ∣ n then 6263 * 11213 ^ (n.primeFactorsList.length - 1) ≤ n
    else 11213 ^ n.primeFactorsList.length ≤ n := by
  apply quartic_zero_factor_count_bound_with_6263 n 11213 hn ho _ hz
  intro p hp hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_11213_of_quartic_zero n p hn ho hp hlt hpn hz)

theorem quartic_zero_6263_has_prime_cofactor_lt_11213_sq (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * 11213 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ 11213 ≤ q ∧ q < 11213 ^ 2 ∧ n = 6263 * q ∧ q ≡ 3289 [MOD 6262] := by
  apply quartic_zero_6263_has_prime_cofactor_of_exceptional_bound n 11213 hn ho hcomp hp hbound _ hz
  intro p hprime hpn hne
  by_contra! hlt
  exact hne (eq_6263_of_prime_dvd_lt_11213_of_quartic_zero n p hn ho hprime hlt hpn hz)

theorem shortBernoulliIndex_gcd_11213 (n p : ℕ) (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime)
    (hbound : p ≤ 2 * (6263 * 11213))
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    g = 1 ∨ g = 6263 ∨ (g.Prime ∧ 11213 ≤ g) := by
  apply shortBernoulliIndex_gcd_of_small_prime_with_6263 n p 11213 hn ho hp (by decide)
    hbound _ hz
  intro q hq hqn hne
  by_contra! h
  exact hne (eq_6263_of_prime_dvd_lt_11213_of_quartic_zero n q hn ho hq h hqn hz)

/-- The extended index filter tests primes through twice the square of 11213. -/
theorem shortBernoulliIndex_gcd_twice_11213_sq (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hbound : p ≤ 2 * 11213 ^ 2)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    g = 1 ∨ g = 6263 ∨ (g.Prime ∧ 11213 ≤ g) ∨
      ∃ q, q.Prime ∧ 11213 ≤ q ∧ q ≠ 6263 ∧ g = 6263 * q := by
  apply shortBernoulliIndex_gcd_of_prime_lt_twice_floor_sq n p 11213 hn ho hp hbound _ hz
  intro q hq hqn hne
  by_contra! h
  exact hne (eq_6263_of_prime_dvd_lt_11213_of_quartic_zero n q hn ho hq h hqn hz)

/-- The factor restrictions for the reduced index gcd hold at every prime. -/
theorem shortBernoulliIndex_gcd_factor_restrictions_11213 (n p : ℕ)
    (hn : 7 ≤ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    (¬ 6263 ^ 2 ∣ g) ∧ (∀ q : ℕ, q.Prime → q ∣ g → q ≠ 6263 → 11213 ≤ q) := by
  apply shortBernoulliIndex_gcd_factor_restrictions n p 11213 hn ho _ hz
  intro q hq hqn hne
  by_contra! h
  exact hne (eq_6263_of_prime_dvd_lt_11213_of_quartic_zero n q hn ho hq h hqn hz)

end OMA.A284760
