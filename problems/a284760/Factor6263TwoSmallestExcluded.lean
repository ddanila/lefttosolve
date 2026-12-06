import Factor6263Powers
-- Generate part 0 with generate_prime_range.py 10201 10400 OUTPUT --batch-size 1 --coverage-size 64.
-- Exclude 10243, 10247, 10337 and 10343 when generating the range.
import PrimeRange10201_10400_part0

namespace OMA.A284760

open Finset

/-- The survivor class forces 10211 to divide a hypothetical zero in
this family, and the certified local recurrence excludes that prime. -/
theorem not_quartic_zero_of_two_smallest_cofactor_primes_6263 (a b : ℕ)
    (hn : 7 ≤ 6263 * (10211 ^ a * 10223 ^ b))
    (ho : Odd (6263 * (10211 ^ a * 10223 ^ b))) :
    ¬ (6263 * (10211 ^ a * 10223 ^ b)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (10211 ^ a * 10223 ^ b)),
        i ^ (6263 * (10211 ^ a * 10223 ^ b) - 2) := by
  intro hz
  have hm := cofactor_two_smallest_prime_exponents_6263 a b hn ho hz
  simp at hm
  have ha := Nat.mod_le a 60
  have hapos : 0 < a := by omega
  have hdiv : 10211 ∣ 6263 * (10211 ^ a * 10223 ^ b) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ hapos.ne') _) _
  let : Fact (Nat.Prime 10211) := ⟨by norm_num⟩
  exact not_quartic_zero_of_checked_recurrence_seeds _ 10211
    PrimeRange10201_10400.part0 PrimeRange10201_10400.part0_checked (by decide)
    hn ho hdiv hz

end OMA.A284760

