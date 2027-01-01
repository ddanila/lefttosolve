import Batches

/-!
# Certifying A381003 through position 10,000

The only facts about the data used below are the kernel evaluations in
Batches. The proposed digits are separate from the diagram and proof logs.
-/

namespace A381003.Prefix
open OMA.S_oeis_a381003

theorem good : tab.Good := by
  refine ⟨by decide,fun i hi => ?_⟩
  have e := passed i (Nat.zero_le _) hi
  rw [passing,Bool.and_eq_true] at e
  exact e.1

theorem exact_prefix {b : Line} (least : LexLeast b) {i : ℕ} (h : i ≤ 10000) :
    b i = proposed i := by
  have e := passed i (Nat.zero_le _) (by omega)
  rw [passing,Bool.and_eq_true] at e
  rw [Cert.least good least i h]
  simpa [show ¬ 10000 < i by omega] using e.2

/-- The entry at i is the exact minimum over all infinite continuations. -/
theorem sharp {i : ℕ} (h : i ≤ 10000) :
    IsLeast {d : ℕ | ∃ b, Valid b ∧ (∀ j < i, b j = proposed j) ∧ b i = d} (proposed i) := by
  have v : LexLeast term := least_iff.mpr rfl
  have p : ∀ j < i, term j = proposed j := fun j hj => exact_prefix v (by omega)
  refine ⟨⟨term,v.1,p,exact_prefix v h⟩,?_⟩
  rintro d ⟨b,hb,q,rfl⟩
  rw [← exact_prefix v h]
  exact v.2 b hb i fun j hj => (p j hj).trans (q j hj).symm

theorem half {b : Line} (v : LexLeast b) {i : ℕ} (h : i ≤ 10000) :
    2 * b i ≤ i+1 := Cert.envelope good v h

/-- The OEIS inequality on the full published range. -/
theorem strict {b : Line} (v : LexLeast b) {i : ℕ} (h₁ : 1 < i) (h₂ : i ≤ 10000) :
    b i < i := by
  have := half v h₂
  omega

theorem examples {b : Line} (v : LexLeast b) :
    b 36 = 5 ∧ b 2916 = 452 ∧ b 5853 = 581 ∧ b 10000 = 3343 := by
  rw [exact_prefix v (by decide : 36 ≤ 10000),
      exact_prefix v (by decide : 2916 ≤ 10000),
      exact_prefix v (by decide : 5853 ≤ 10000),
      exact_prefix v (by decide : 10000 ≤ 10000)]
  decide +kernel

/-- Link the proved program to the independent certificate. -/
theorem table : first 10001 = (List.range 10001).map proposed := by
  rw [first_eq]
  exact List.map_congr_left fun i h =>
    exact_prefix (least_iff.mpr rfl) (Nat.le_of_lt_succ (List.mem_range.mp h))

end A381003.Prefix

#print axioms A381003.Prefix.exact_prefix
#print axioms A381003.Prefix.sharp
#print axioms A381003.Prefix.half
#print axioms A381003.Prefix.strict
#print axioms A381003.Prefix.examples
#print axioms A381003.Prefix.table
