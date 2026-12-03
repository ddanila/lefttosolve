import OMAReductions.R_oeis_a237612_R1_H1_R1

namespace OMA.R_oeis_a237612_R1_H1_R1_H4_R1

open OMA.S_oeis_a237612

/-- Count primes up to the product of the index and its witness. -/
def H1 : Prop :=
  Nat.primeCounting' 3000000 = 216816 → Nat.primeCounting' 3853305 = 273529

/-- Identify the rank of the prime that bounds the witness. -/
def H2 : Prop :=
  Nat.primeCounting' 7369 = 937

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_oeis_a237612_R1_H1_R1.H4 := by
  intro hc hr h
  have hp : Nat.Prime 7369 := by norm_num
  have hnth := Nat.nth_count hp
  change Nat.nth Nat.Prime (Nat.primeCounting' 7369) = 7369 at hnth
  rw [hr] at hnth
  have hk : 4108 < pr 938 := by
    change 4108 < Nat.nth Nat.Prime 937
    rw [hnth]
    decide
  have hs : Nat.primeCounting (4108 * 938) = 273529 := hc h
  exact ⟨4108, by decide, hk, 523, hs.trans (by decide)⟩

end OMA.R_oeis_a237612_R1_H1_R1_H4_R1
