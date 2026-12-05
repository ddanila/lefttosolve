import Prime6263
import Squared6263
import TriangleRecurrence

namespace OMA.A284760

open Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The recurrence certifies the complete square shortlist in one kernel check. -/
theorem primeSquareRows_6263 :
    primeSquareRows 6263 3131 5 (by decide) = [1643, 2113] := by
  rw [← recurrenceSquareRows_eq]
  decide +kernel

theorem quartic_zero_6263_class (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hp : 6263 ∣ n) (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    n ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_class_of_rows n hn ho hp hd primeSquareRows_6263

theorem not_quartic_zero_of_6263_square_dvd (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hp : 6263 ^ 2 ∣ n) : ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  intro hd
  have hp' : 6263 ∣ n := (pow_dvd_pow _ (by decide : 1 ≤ 2)).trans hp
  exact not_quartic_zero_of_6263_square_dvd_in_class n hn ho hp
    (quartic_zero_6263_class n hn ho hp' hd) hd

end OMA.A284760
