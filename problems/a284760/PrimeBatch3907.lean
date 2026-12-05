import PrimeBatch3709
-- Generate this dependency with generate_prime_range.py 3710 3907 OUTPUT --batch-size 1.
import PrimeRange3710_3907

namespace OMA.A284760

open Finset

/-- The next shortlist batch extends the prime-factor exclusion through 3907. -/
theorem not_quartic_zero_of_prime_dvd_up_to_3907 (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hbound : p ≤ 3907) (hpn : p ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases h : p ≤ 3709
  · exact not_quartic_zero_of_prime_dvd_up_to_3709 n p hn ho hp h hpn
  · exact PrimeRange3710_3907.excluded n p hn ho (by omega) hbound hpn

set_option maxRecDepth 8192 in
private theorem prime_le_3907_of_lt_3911 (p : ℕ) (hp : p.Prime) (hlt : p < 3911) : p ≤ 3907 := by
  by_contra! h
  have hgap : ∀ q : Fin 3, ¬ (3908 + q.val).Prime := by decide +kernel
  have heq : 3908 + (p - 3908) = p := by omega
  exact hgap ⟨p - 3908, by omega⟩ (heq.symm ▸ hp)

/-- Every odd composite below 3911² fails the quartic test. -/
theorem not_quartic_zero_of_composite_lt_3911_sq (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hcomp : ¬ n.Prime) (hbound : n < 3911 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_cutoff_sq n 3911 hn ho hcomp hbound
  intro p hp h5 hlt hpn
  have hbound' := prime_le_3907_of_lt_3911 p hp hlt
  let : Fact p.Prime := ⟨hp⟩
  exact not_quartic_zero_of_prime_dvd_up_to_3907 n p hn ho h5 hbound' hpn

/-- The same prime screen gives a cubic cutoff when at least three
prime factors divide n, with multiplicity. -/
theorem not_quartic_zero_of_three_prime_factors_lt_3911_cube (n p q r : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hfactor : p * q * r ∣ n) (hbound : n < 3911 ^ 3) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  intro hd
  have hlarge (s : ℕ) (hs : s.Prime) (hsn : s ∣ n) : 3911 ≤ s := by
    by_contra! hlt
    have h5 := ((prime_obstructions_of_quartic_zero n (by omega) ho hd).2 s hs hsn).1
    let : Fact s.Prime := ⟨hs⟩
    exact not_quartic_zero_of_prime_dvd_up_to_3907 n s hn ho h5
      (prime_le_3907_of_lt_3911 s hs hlt) hsn hd
  have hp' := hlarge p hp ((dvd_mul_right p q).trans ((dvd_mul_right _ r).trans hfactor))
  have hq' := hlarge q hq ((dvd_mul_left q p).trans ((dvd_mul_right _ r).trans hfactor))
  have hr' := hlarge r hr ((dvd_mul_left r _).trans hfactor)
  have he := Nat.mul_le_mul (Nat.mul_le_mul hp' hq') hr'
  have hn' := Nat.le_of_dvd (by omega : 0 < n) hfactor
  exact (not_le_of_gt hbound) ((show 3911 ^ 3 ≤ p * q * r from he).trans hn')

/-- The prime-factor floor gives an exponential lower bound in the
total number of prime factors counted with multiplicity. -/
theorem pow_prime_factor_count_le_of_quartic_zero_3911 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    3911 ^ n.primeFactorsList.length ≤ n := by
  have hlarge (s : ℕ) (hs : s ∈ n.primeFactorsList) : 3911 ≤ s := by
    by_contra! hlt
    have hp := Nat.prime_of_mem_primeFactorsList hs
    have hpn := Nat.dvd_of_mem_primeFactorsList hs
    have h5 := ((prime_obstructions_of_quartic_zero n (by omega) ho hd).2 s hp hpn).1
    let : Fact s.Prime := ⟨hp⟩
    exact not_quartic_zero_of_prime_dvd_up_to_3907 n s hn ho h5
      (prime_le_3907_of_lt_3911 s hp hlt) hpn hd
  have hprod (xs : List ℕ) (h : ∀ s ∈ xs, 3911 ≤ s) : 3911 ^ xs.length ≤ xs.prod := by
    induction xs with
    | nil => simp
    | cons s xs ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (h s (by simp)) (ih fun t ht => h t (by simp [ht]))
  simpa only [Nat.prod_primeFactorsList (by omega : n ≠ 0)] using hprod n.primeFactorsList hlarge

end OMA.A284760
