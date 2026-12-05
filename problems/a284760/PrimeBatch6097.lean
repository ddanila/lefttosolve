import PrimeBatch5897
-- Generate this dependency with generate_prime_range.py 5898 6097 OUTPUT --batch-size 1 --exclude 5903 --exclude 5939.
-- Generate the two packed Bernoulli certificates with generate_bernoulli_certificate.py --prime-screen.
import PrimeRange5898_6097
import BernoulliMod5903_5900
import BernoulliMod5939_5936

namespace OMA.A284760

open Finset

/-- The next shortlist batch extends the prime-factor exclusion through 6097. -/
theorem not_quartic_zero_of_prime_dvd_up_to_6097 (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hbound : p ≤ 6097) (hpn : p ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases h : p ≤ 5897
  · exact not_quartic_zero_of_prime_dvd_up_to_5897 n p hn ho hp h hpn
  · by_cases hskip : p ∈ ([5903, 5939] : List ℕ)
    · simp at hskip
      rcases hskip with rfl | rfl
      · exact BernoulliMod5903_5900.excluded n hn ho hpn
      · exact BernoulliMod5939_5936.excluded n hn ho hpn
    · exact PrimeRange5898_6097.excluded n p hn ho (by omega) hbound hskip hpn

set_option maxRecDepth 8192 in
private theorem prime_le_6097_of_lt_6101 (p : ℕ) (hp : p.Prime) (hlt : p < 6101) : p ≤ 6097 := by
  by_contra! h
  have hgap : ∀ q : Fin 3, ¬ (6098 + q.val).Prime := by decide +kernel
  have heq : 6098 + (p - 6098) = p := by omega
  exact hgap ⟨p - 6098, by omega⟩ (heq.symm ▸ hp)

/-- Every prime divisor of an odd quartic zero is at least 6101. -/
theorem prime_dvd_ge_6101_of_quartic_zero (n p : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    6101 ≤ p := by
  by_contra! hlt
  have h5 := ((prime_obstructions_of_quartic_zero n (by omega) ho hd).2 p hp hpn).1
  let : Fact p.Prime := ⟨hp⟩
  exact not_quartic_zero_of_prime_dvd_up_to_6097 n p hn ho h5
    (prime_le_6097_of_lt_6101 p hp hlt) hpn hd

/-- Every odd composite below 6101² fails the quartic test. -/
theorem not_quartic_zero_of_composite_lt_6101_sq (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hcomp : ¬ n.Prime) (hbound : n < 6101 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_cutoff_sq n 6101 hn ho hcomp hbound
  intro p hp h5 hlt hpn
  have hbound' := prime_le_6097_of_lt_6101 p hp hlt
  let : Fact p.Prime := ⟨hp⟩
  exact not_quartic_zero_of_prime_dvd_up_to_6097 n p hn ho h5 hbound' hpn

/-- The same prime screen gives a cubic cutoff when at least three
prime factors divide n, with multiplicity. -/
theorem not_quartic_zero_of_three_prime_factors_lt_6101_cube (n p q r : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hfactor : p * q * r ∣ n) (hbound : n < 6101 ^ 3) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  intro hd
  have hlarge (s : ℕ) (hs : s.Prime) (hsn : s ∣ n) : 6101 ≤ s :=
    prime_dvd_ge_6101_of_quartic_zero n s hn ho hs hsn hd
  have hp' := hlarge p hp ((dvd_mul_right p q).trans ((dvd_mul_right _ r).trans hfactor))
  have hq' := hlarge q hq ((dvd_mul_left q p).trans ((dvd_mul_right _ r).trans hfactor))
  have hr' := hlarge r hr ((dvd_mul_left r _).trans hfactor)
  have he := Nat.mul_le_mul (Nat.mul_le_mul hp' hq') hr'
  have hn' := Nat.le_of_dvd (by omega : 0 < n) hfactor
  exact (not_le_of_gt hbound) ((show 6101 ^ 3 ≤ p * q * r from he).trans hn')

/-- The prime-factor floor gives an exponential lower bound in the
total number of prime factors counted with multiplicity. -/
theorem pow_prime_factor_count_le_of_quartic_zero_6101 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    6101 ^ n.primeFactorsList.length ≤ n := by
  have hlarge (s : ℕ) (hs : s ∈ n.primeFactorsList) : 6101 ≤ s :=
    prime_dvd_ge_6101_of_quartic_zero n s hn ho (Nat.prime_of_mem_primeFactorsList hs)
      (Nat.dvd_of_mem_primeFactorsList hs) hd
  have hprod (xs : List ℕ) (h : ∀ s ∈ xs, 6101 ≤ s) : 6101 ^ xs.length ≤ xs.prod := by
    induction xs with
    | nil => simp
    | cons s xs ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (h s (by simp)) (ih fun t ht => h t (by simp [ht]))
  simpa only [Nat.prod_primeFactorsList (by omega : n ≠ 0)] using hprod n.primeFactorsList hlarge

end OMA.A284760
