import Mathlib

/-!
Comparison for OEIS A145606, corrected statement. Source for the enumeration is
M. M. Ross, Minimal Repair of Largest Prime Factors in Short Blocks, §9 (C1),
doi:10.5281/zenodo.24807960. The archive is doi:10.5281/zenodo.24830864.
This is a conditional implication. The external computation is an input.
-/

namespace A145606

noncomputable def P (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

noncomputable def a (n : ℕ) : ℕ :=
  sSup {x : ℕ | x ∈ Nat.smoothNumbers (P n + 1) ∧ x + 1 ∈ Nat.smoothNumbers (P n + 1) ∧
    ¬ (x ∈ Nat.smoothNumbers (P (n - 1) + 1) ∧ x + 1 ∈ Nat.smoothNumbers (P (n - 1) + 1))}

def L (q : ℕ) : Set ℕ := {x | x * (x + 1) ∈ Nat.smoothNumbers (q + 1)}

theorem pair (q x : ℕ) : x ∈ L q ↔
    x ∈ Nat.smoothNumbers (q + 1) ∧ x + 1 ∈ Nat.smoothNumbers (q + 1) :=
  ⟨fun h => ⟨Nat.mem_smoothNumbers_of_dvd h (dvd_mul_right _ _),
      Nat.mem_smoothNumbers_of_dvd h (dvd_mul_left _ _)⟩,
    fun h => Nat.mul_mem_smoothNumbers h.1 h.2⟩

theorem complete {T : Finset ℕ} (ross : (L 151).ncard = 86125)
    (size : T.card = 86125) (valid : ∀ x ∈ T, x ∈ L 151) :
    (↑T : Set ℕ) = L 151 := by
  refine Set.eq_of_subset_of_ncard_le (fun x hx => valid x hx) ?_ ?_
  · simpa only [Set.ncard_coe_finset, size] using ross.le
  · exact Set.finite_of_ncard_pos (by rw [ross]; decide)

theorem read_row {T : Finset ℕ} {n p q x : ℕ}
    (table : (↑T : Set ℕ) = L 151) (prev : P (n - 1) = p)
    (next : P n = q) (small : q ≤ 151)
    (greatest : IsGreatest {b | b ∈ T ∧ b ∈ L q ∧ b ∉ L p} x) : a n = x := by
  unfold a
  rw [prev, next]
  have eq : {b | b ∈ T ∧ b ∈ L q ∧ b ∉ L p} =
      {b : ℕ | b ∈ Nat.smoothNumbers (q + 1) ∧ b + 1 ∈ Nat.smoothNumbers (q + 1) ∧
        ¬ (b ∈ Nat.smoothNumbers (p + 1) ∧ b + 1 ∈ Nat.smoothNumbers (p + 1))} := by
    ext b
    simp only [Set.mem_ofPred_eq, ← Finset.mem_coe, table]
    constructor
    · rintro ⟨_, hq, hp⟩
      exact ⟨((pair _ _).mp hq).1, ((pair _ _).mp hq).2, mt (pair _ _).mpr hp⟩
    · rintro ⟨u, v, w⟩
      have h := (pair q b).mpr ⟨u, v⟩
      exact ⟨Nat.smoothNumbers_mono (Nat.add_le_add_right small 1) h, h, mt (pair _ _).mp w⟩
  rw [← eq]
  exact greatest.csSup_eq

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem indices :
    P 28 = 107 ∧ P 29 = 109 ∧ P 30 = 113 ∧ P 31 = 127 ∧ P 32 = 131 ∧ P 33 = 137 := by
  unfold P
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 28 - 1 = Nat.count Nat.Prime 107 by decide]
    exact Nat.nth_count (by decide)
  · rw [show 29 - 1 = Nat.count Nat.Prime 109 by decide]
    exact Nat.nth_count (by decide)
  · rw [show 30 - 1 = Nat.count Nat.Prime 113 by decide]
    exact Nat.nth_count (by decide)
  · rw [show 31 - 1 = Nat.count Nat.Prime 127 by decide]
    exact Nat.nth_count (by decide)
  · rw [show 32 - 1 = Nat.count Nat.Prime 131 by decide]
    exact Nat.nth_count (by decide)
  · rw [show 33 - 1 = Nat.count Nat.Prime 137 by decide]
    exact Nat.nth_count (by decide)

theorem fromPublished {T : Finset ℕ} (ross : (L 151).ncard = 86125)
    (size : T.card = 86125) (valid : ∀ b ∈ T, b ∈ L 151)
    (h29 : IsGreatest {b | b ∈ T ∧ b ∈ L 109 ∧ b ∉ L 107} 90550606380841216610)
    (h30 : IsGreatest {b | b ∈ T ∧ b ∈ L 113 ∧ b ∉ L 109} 205142063213188103639)
    (h31 : IsGreatest {b | b ∈ T ∧ b ∈ L 127 ∧ b ∉ L 113} 53234795127882729824)
    (h32 : IsGreatest {b | b ∈ T ∧ b ∈ L 131 ∧ b ∉ L 127} 4114304445616636016031)
    (h33 : IsGreatest {b | b ∈ T ∧ b ∈ L 137 ∧ b ∉ L 131} 124225935845233319439173) :
    a 29 = 90550606380841216610 ∧ a 30 = 205142063213188103639 ∧
      a 31 = 53234795127882729824 ∧ a 32 = 4114304445616636016031 ∧
        a 33 = 124225935845233319439173 := by
  have t := complete ross size valid
  obtain ⟨a28, a29, a30, a31, a32, a33⟩ := indices
  exact ⟨read_row t a28 a29 (by decide) h29, read_row t a29 a30 (by decide) h30,
    read_row t a30 a31 (by decide) h31, read_row t a31 a32 (by decide) h32,
    read_row t a32 a33 (by decide) h33⟩

#print axioms fromPublished

end A145606
