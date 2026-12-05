import PrimeBatch6097
-- Generate this dependency with generate_prime_range.py 6098 6262 OUTPUT --batch-size 1 --exclude 6173 --exclude 6247.
-- Generate the two packed Bernoulli certificates with generate_bernoulli_certificate.py --prime-screen.
import PrimeRange6098_6262
import BernoulliMod6173_6170
import BernoulliMod6247_6244

namespace OMA.A284760

open Finset

/-- The next shortlist batch extends the prime-factor exclusion through 6262. -/
theorem not_quartic_zero_of_prime_dvd_up_to_6262 (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hbound : p ≤ 6262) (hpn : p ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases h : p ≤ 6097
  · exact not_quartic_zero_of_prime_dvd_up_to_6097 n p hn ho hp h hpn
  · by_cases hskip : p ∈ ([6173, 6247] : List ℕ)
    · simp at hskip
      rcases hskip with rfl | rfl
      · exact BernoulliMod6173_6170.excluded n hn ho hpn
      · exact BernoulliMod6247_6244.excluded n hn ho hpn
    · exact PrimeRange6098_6262.excluded n p hn ho (by omega) hbound hskip hpn

private theorem prime_le_6262_of_lt_6263 (p : ℕ) (hlt : p < 6263) : p ≤ 6262 := by omega

/-- Every prime divisor of an odd quartic zero is at least 6263. -/
theorem prime_dvd_ge_6263_of_quartic_zero (n p : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    6263 ≤ p := by
  by_contra! hlt
  have h5 := ((prime_obstructions_of_quartic_zero n (by omega) ho hd).2 p hp hpn).1
  let : Fact p.Prime := ⟨hp⟩
  exact not_quartic_zero_of_prime_dvd_up_to_6262 n p hn ho h5
    (prime_le_6262_of_lt_6263 p hlt) hpn hd

/-- Every odd composite below 6263² fails the quartic test. -/
theorem not_quartic_zero_of_composite_lt_6263_sq (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hcomp : ¬ n.Prime) (hbound : n < 6263 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_cutoff_sq n 6263 hn ho hcomp hbound
  intro p hp h5 hlt hpn
  have hbound' := prime_le_6262_of_lt_6263 p hlt
  let : Fact p.Prime := ⟨hp⟩
  exact not_quartic_zero_of_prime_dvd_up_to_6262 n p hn ho h5 hbound' hpn

/-- The same prime screen gives a cubic cutoff when at least three
prime factors divide n, with multiplicity. -/
theorem not_quartic_zero_of_three_prime_factors_lt_6263_cube (n p q r : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hfactor : p * q * r ∣ n) (hbound : n < 6263 ^ 3) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  intro hd
  have hlarge (s : ℕ) (hs : s.Prime) (hsn : s ∣ n) : 6263 ≤ s :=
    prime_dvd_ge_6263_of_quartic_zero n s hn ho hs hsn hd
  have hp' := hlarge p hp ((dvd_mul_right p q).trans ((dvd_mul_right _ r).trans hfactor))
  have hq' := hlarge q hq ((dvd_mul_left q p).trans ((dvd_mul_right _ r).trans hfactor))
  have hr' := hlarge r hr ((dvd_mul_left r _).trans hfactor)
  have he := Nat.mul_le_mul (Nat.mul_le_mul hp' hq') hr'
  have hn' := Nat.le_of_dvd (by omega : 0 < n) hfactor
  exact (not_le_of_gt hbound) ((show 6263 ^ 3 ≤ p * q * r from he).trans hn')

/-- The prime-factor floor gives an exponential lower bound in the
total number of prime factors counted with multiplicity. -/
theorem pow_prime_factor_count_le_of_quartic_zero_6263 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    6263 ^ n.primeFactorsList.length ≤ n := by
  have hlarge (s : ℕ) (hs : s ∈ n.primeFactorsList) : 6263 ≤ s :=
    prime_dvd_ge_6263_of_quartic_zero n s hn ho (Nat.prime_of_mem_primeFactorsList hs)
      (Nat.dvd_of_mem_primeFactorsList hs) hd
  have hprod (xs : List ℕ) (h : ∀ s ∈ xs, 6263 ≤ s) : 6263 ^ xs.length ≤ xs.prod := by
    induction xs with
    | nil => simp
    | cons s xs ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (h s (by simp)) (ih fun t ht => h t (by simp [ht]))
  simpa only [Nat.prod_primeFactorsList (by omega : n ≠ 0)] using hprod n.primeFactorsList hlarge

end OMA.A284760
