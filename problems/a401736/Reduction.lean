import OMAStatements.S_oeis_a401735
import OMAStatements.S_oeis_a401736
import Mathlib.Combinatorics.HalesJewett

open OMA.S_oeis_a401735 OMA.S_oeis_a401736

namespace A401736

private theorem color_isT : IsT color := by
  intro x y
  rw [color.eq_1]
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq, not_exists, not_and]
  constructor
  · intro h d hd hdy
    exact h d ⟨by omega, (le_min_iff.mp hdy).1, (le_min_iff.mp hdy).2⟩
  · intro h d hd
    exact h d (by omega) (le_min hd.2.1 hd.2.2)

private theorem color_symm (x y : ℕ) : color x y = color y x := by
  rw [color_isT x y, color_isT y x]
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq, min_comm y x]
  constructor
  · rintro h ⟨d, hd, hdy, ha, hb, hc⟩
    exact h ⟨d, hd, hdy,
      (color_symm (x - d) y).trans hb,
      (color_symm x (y - d)).trans ha,
      (color_symm (x - d) (y - d)).trans hc⟩
  · rintro h ⟨d, hd, hdy, ha, hb, hc⟩
    exact h ⟨d, hd, hdy,
      (color_symm x (y - d)).symm.trans hb,
      (color_symm (x - d) y).symm.trans ha,
      (color_symm (x - d) (y - d)).symm.trans hc⟩
termination_by x + y
decreasing_by all_goals have := le_min_iff.mp hdy; omega

private theorem forbidden (x y : ℕ) :
    ¬ ∃ d : ℕ, 1 ≤ d ∧ d ≤ min x y ∧
      color (x - d) y = color x y ∧
      color x (y - d) = color x y ∧
      color (x - d) (y - d) = color x y := by
  let s : Set ℕ := {c | ¬ ∃ d : ℕ, 1 ≤ d ∧ d ≤ min x y ∧
    color (x - d) y = c ∧ color x (y - d) = c ∧ color (x - d) (y - d) = c}
  have hne : s.Nonempty := by
    refine ⟨(Finset.range (min x y + 1)).sup (fun d => color (x - d) (y - d)) + 1, ?_⟩
    rintro ⟨d, _, hle, _, _, he⟩
    have hsup := Finset.le_sup (f := fun k => color (x - k) (y - k))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    exact (Nat.not_succ_le_self _) (he ▸ hsup)
  have hm := Nat.sInf_mem hne
  have he : color x y = sInf s := color_isT x y
  rw [← he] at hm
  exact hm

/-- Every smaller color already occurs at an earlier diagonal entry. -/
theorem smaller_color_on_diagonal (n c : ℕ) (hc : c < color n n) :
    ∃ m < n, color m m = c := by
  have hw : ∃ d : ℕ, 1 ≤ d ∧ d ≤ min n n ∧
      color (n - d) n = c ∧ color n (n - d) = c ∧ color (n - d) (n - d) = c := by
    by_contra h
    apply hc.not_ge
    rw [color_isT n n]
    exact Nat.sInf_le h
  obtain ⟨d, hd, _, _, _, he⟩ := hw
  have hn : 0 < n := by omega
  exact ⟨n - d, by omega, he⟩

/-- The full array cannot have a finite color bound. -/
theorem array_unbounded (C : ℕ) : ∃ x y, C < color x y := by
  by_contra! h
  let f (p : ℕ × ℕ) : Fin (C + 1) := ⟨color p.1 p.2, Nat.lt_succ_of_le (h p.1 p.2)⟩
  let corners : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (0, 1), (1, 1)}
  obtain ⟨d, hd, ⟨x, y⟩, c, hm⟩ := Combinatorics.exists_mono_homothetic_copy corners f
  have h₀ : color x y = c.val := by
    simpa [f] using congrArg Fin.val (hm (0, 0) (by simp [corners]))
  have h₁ : color (d + x) y = c.val := by
    simpa [f] using congrArg Fin.val (hm (1, 0) (by simp [corners]))
  have h₂ : color x (d + y) = c.val := by
    simpa [f] using congrArg Fin.val (hm (0, 1) (by simp [corners]))
  have h₃ : color (d + x) (d + y) = c.val := by
    simpa [f] using congrArg Fin.val (hm (1, 1) (by simp [corners]))
  apply forbidden (d + x) (d + y)
  refine ⟨d, hd, le_min (by omega) (by omega), ?_⟩
  rw [show d + x - d = x by omega, show d + y - d = y by omega]
  exact ⟨h₂.trans h₃.symm, h₁.trans h₃.symm, h₀.trans h₃.symm⟩

/-- The first-appearance bound in A401735 implies the exact A401736 conjecture. -/
theorem diagonal_unbounded_of_first_appearance
    (hfirst : type_of% @OMA.S_oeis_a401735.main) :
    type_of% @OMA.S_oeis_a401736.main := by
  intro c
  by_contra! h
  obtain ⟨x, y, hxy⟩ := array_unbounded c
  have off_diagonal (a b : ℕ) (hab : b < a) : color a b ≤ c :=
    (hfirst color color_isT a b hab).trans (Finset.sup_le fun k _ => h k)
  rcases lt_trichotomy x y with hlt | heq | hgt
  · rw [color_symm x y] at hxy
    exact (off_diagonal y x hlt).not_gt hxy
  · subst y
    exact (h x).not_gt hxy
  · exact (off_diagonal x y hgt).not_gt hxy

end A401736
