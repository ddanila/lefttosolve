import PrimeBatch4889
-- Generate this dependency with generate_prime_range.py 4890 5099 OUTPUT --batch-size 1 --exclude 4951.
import PrimeRange4890_5099
-- Generate this dependency with generate_bernoulli_certificate.py 4951 4948 OUTPUT --prime-screen.
import BernoulliMod4951_4948

namespace OMA.A284760

open Finset

/-- The next shortlist batch extends the prime-factor exclusion through 5099. -/
theorem not_quartic_zero_of_prime_dvd_up_to_5099 (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hbound : p ≤ 5099) (hpn : p ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases h : p ≤ 4889
  · exact not_quartic_zero_of_prime_dvd_up_to_4889 n p hn ho hp h hpn
  · by_cases hspecial : p = 4951
    · subst p
      exact BernoulliMod4951_4948.excluded n hn ho hpn
    · exact PrimeRange4890_5099.excluded n p hn ho (by omega) hbound
        (by simpa only [List.mem_singleton] using hspecial) hpn

set_option maxRecDepth 8192 in
private theorem prime_le_5099_of_lt_5101 (p : ℕ) (hp : p.Prime) (hlt : p < 5101) : p ≤ 5099 := by
  by_contra! h
  have hgap : ∀ q : Fin 1, ¬ (5100 + q.val).Prime := by decide +kernel
  have heq : 5100 + (p - 5100) = p := by omega
  exact hgap ⟨p - 5100, by omega⟩ (heq.symm ▸ hp)

/-- Every prime divisor of an odd quartic zero is at least 5101. -/
theorem prime_dvd_ge_5101_of_quartic_zero (n p : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    5101 ≤ p := by
  by_contra! hlt
  have h5 := ((prime_obstructions_of_quartic_zero n (by omega) ho hd).2 p hp hpn).1
  let : Fact p.Prime := ⟨hp⟩
  exact not_quartic_zero_of_prime_dvd_up_to_5099 n p hn ho h5
    (prime_le_5099_of_lt_5101 p hp hlt) hpn hd

/-- Every odd composite below 5101² fails the quartic test. -/
theorem not_quartic_zero_of_composite_lt_5101_sq (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hcomp : ¬ n.Prime) (hbound : n < 5101 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_cutoff_sq n 5101 hn ho hcomp hbound
  intro p hp h5 hlt hpn
  have hbound' := prime_le_5099_of_lt_5101 p hp hlt
  let : Fact p.Prime := ⟨hp⟩
  exact not_quartic_zero_of_prime_dvd_up_to_5099 n p hn ho h5 hbound' hpn

/-- The same prime screen gives a cubic cutoff when at least three
prime factors divide n, with multiplicity. -/
theorem not_quartic_zero_of_three_prime_factors_lt_5101_cube (n p q r : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hfactor : p * q * r ∣ n) (hbound : n < 5101 ^ 3) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  intro hd
  have hlarge (s : ℕ) (hs : s.Prime) (hsn : s ∣ n) : 5101 ≤ s :=
    prime_dvd_ge_5101_of_quartic_zero n s hn ho hs hsn hd
  have hp' := hlarge p hp ((dvd_mul_right p q).trans ((dvd_mul_right _ r).trans hfactor))
  have hq' := hlarge q hq ((dvd_mul_left q p).trans ((dvd_mul_right _ r).trans hfactor))
  have hr' := hlarge r hr ((dvd_mul_left r _).trans hfactor)
  have he := Nat.mul_le_mul (Nat.mul_le_mul hp' hq') hr'
  have hn' := Nat.le_of_dvd (by omega : 0 < n) hfactor
  exact (not_le_of_gt hbound) ((show 5101 ^ 3 ≤ p * q * r from he).trans hn')

/-- The prime-factor floor gives an exponential lower bound in the
total number of prime factors counted with multiplicity. -/
theorem pow_prime_factor_count_le_of_quartic_zero_5101 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    5101 ^ n.primeFactorsList.length ≤ n := by
  have hlarge (s : ℕ) (hs : s ∈ n.primeFactorsList) : 5101 ≤ s :=
    prime_dvd_ge_5101_of_quartic_zero n s hn ho (Nat.prime_of_mem_primeFactorsList hs)
      (Nat.dvd_of_mem_primeFactorsList hs) hd
  have hprod (xs : List ℕ) (h : ∀ s ∈ xs, 5101 ≤ s) : 5101 ^ xs.length ≤ xs.prod := by
    induction xs with
    | nil => simp
    | cons s xs ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (h s (by simp)) (ih fun t ht => h t (by simp [ht]))
  simpa only [Nat.prod_primeFactorsList (by omega : n ≠ 0)] using hprod n.primeFactorsList hlarge

end OMA.A284760
