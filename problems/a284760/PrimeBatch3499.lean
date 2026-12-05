import PrimeBatch3301
-- Generate this dependency with generate_prime_range.py 3302 3499 OUTPUT --batch-size 2.
import PrimeRange3302_3499

namespace OMA.A284760

open Finset

/-- The next shortlist batch extends the prime-factor exclusion through 3499. -/
theorem not_quartic_zero_of_prime_dvd_up_to_3499 (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hbound : p ≤ 3499) (hpn : p ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases h : p ≤ 3301
  · exact not_quartic_zero_of_prime_dvd_up_to_3301 n p hn ho hp h hpn
  · exact PrimeRange3302_3499.excluded n p hn ho (by omega) hbound hpn

set_option maxRecDepth 8192 in
private theorem prime_le_3499_of_lt_3511 (p : ℕ) (hp : p.Prime) (hlt : p < 3511) : p ≤ 3499 := by
  by_contra! h
  have hgap : ∀ q : Fin 11, ¬ (3500 + q.val).Prime := by decide +kernel
  have heq : 3500 + (p - 3500) = p := by omega
  exact hgap ⟨p - 3500, by omega⟩ (heq.symm ▸ hp)

/-- Every odd composite below 3511² fails the quartic test. -/
theorem not_quartic_zero_of_composite_lt_3511_sq (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hcomp : ¬ n.Prime) (hbound : n < 3511 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_composite_lt_cutoff_sq n 3511 hn ho hcomp hbound
  intro p hp h5 hlt hpn
  have hbound' := prime_le_3499_of_lt_3511 p hp hlt
  let : Fact p.Prime := ⟨hp⟩
  exact not_quartic_zero_of_prime_dvd_up_to_3499 n p hn ho h5 hbound' hpn

/-- The same prime screen gives a cubic cutoff when at least three
prime factors divide n, with multiplicity. -/
theorem not_quartic_zero_of_three_prime_factors_lt_3511_cube (n p q r : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hfactor : p * q * r ∣ n) (hbound : n < 3511 ^ 3) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  intro hd
  have hlarge (s : ℕ) (hs : s.Prime) (hsn : s ∣ n) : 3511 ≤ s := by
    by_contra! hlt
    have h5 := ((prime_obstructions_of_quartic_zero n (by omega) ho hd).2 s hs hsn).1
    let : Fact s.Prime := ⟨hs⟩
    exact not_quartic_zero_of_prime_dvd_up_to_3499 n s hn ho h5
      (prime_le_3499_of_lt_3511 s hs hlt) hsn hd
  have hp' := hlarge p hp ((dvd_mul_right p q).trans ((dvd_mul_right _ r).trans hfactor))
  have hq' := hlarge q hq ((dvd_mul_left q p).trans ((dvd_mul_right _ r).trans hfactor))
  have hr' := hlarge r hr ((dvd_mul_left r _).trans hfactor)
  have he := Nat.mul_le_mul (Nat.mul_le_mul hp' hq') hr'
  have hn' := Nat.le_of_dvd (by omega : 0 < n) hfactor
  exact (not_le_of_gt hbound) ((show 3511 ^ 3 ≤ p * q * r from he).trans hn')

end OMA.A284760
