import ArithmeticBound
import Certificates

/-! Digit sum of the least qualifying prime, using any prime below the prefix bound. -/
namespace DigitRange
open OMA.S_oeis_a371511 OMA.R_oeis_a371511_R1_H2_R1

theorem digit_sum {n : ℕ} (hn : 3 < n) (hu : n ≤ 50) :
    (Nat.digits n (a n)).sum =
      if n % 4 = 3 then 2 + (n-2)*(n-1)/2 else 1 + (n-2)*(n-1)/2 := by
  obtain ⟨⟨hs,lower⟩,valid⟩ := OMA.solution n hn
  have bound : ∃ p, good n p ∧ ∀ q ≤ p, good n q →
      (Nat.digits n q).sum ≤ (n-2)*(n-1)/2 + (if n%4 = 3 then 2 else 1) := by
    by_cases small : n < 7
    · rw [if_neg (by omega : n%4 ≠ 3)]
      exact small_cases n hn small
    obtain ⟨p,hp,cut⟩ := DigitCertificates.table n (by omega) hu
    refine ⟨p,hp,?_⟩
    intro q hq hgood
    split at cut
    · next h =>
        rw [if_pos h]
        exact four n q hn hgood.2.1 (hq.trans_lt cut)
    · next h =>
        rw [if_neg h]
        exact three n q hn hgood.2.1 (hq.trans_lt cut)
  obtain ⟨p,hp,ub⟩ := bound
  have ha : good n (a n) := Nat.sInf_mem (s := {q | good n q}) ⟨p,hp⟩
  have hi := ub (a n) (Nat.sInf_le (s := {q | good n q}) hp) ha
  apply le_antisymm _ (lower (valid (a n) ha.1 ha.2.1))
  split at hi <;> split <;> omega

#print axioms digit_sum
end DigitRange
