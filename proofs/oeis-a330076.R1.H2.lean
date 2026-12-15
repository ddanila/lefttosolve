import OMAReductions.R_oeis_a330076_R1
import Mathlib

open OMA.S_oeis_a330076

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a330076_R1.H2 := by
  intro n hn
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hn
  change 0 < n ∧ (n.divisors.card : ℚ) < H n
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    decide +kernel
