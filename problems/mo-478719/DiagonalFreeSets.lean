import OMAReductions.R_mo_478719_R1_H3_R2

namespace MO478719

open OMA.S_mo_478719

private theorem win_nonneg {X : Type} (s : Finset X) (w : X → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (g : List X → Finset X) (n : ℕ) (l : List X) :
    0 ≤ win s w g n l := by
  classical
  induction n generalizing l with
  | zero =>
    rw [win]
    exact Finset.sum_nonneg fun x hx => by split <;> simp [hw x hx]
  | succ n ih =>
    rw [win]
    exact Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx) (ih (x :: l))

/-- The diagonal value is zero exactly when every finite-valued map has
arbitrarily large finite free sets. The equivalence applies in particular
to four observations on a domain of cardinality aleph four. -/
theorem zero_value_iff_free (X : Type) (n : ℕ) (hn : 0 < n) :
    IsLUB (guarantees X n) 0 ↔
      ∀ (F : Finset X → Finset X) (m : ℕ), ∃ s : Finset X, m ≤ s.card ∧
        ∀ t : Finset X, t ⊆ s → t.card = n → ∀ x ∈ s, x ∉ t → x ∉ F t := by
  classical
  rw [← OMA.R_mo_478719_R1_H3_R2.zero_upper_iff_large_free X n hn]
  have hzero : (0 : ℝ) ∈ guarantees X n :=
    ⟨fun _ => ∅, fun s w hw _ => win_nonneg s w hw _ n []⟩
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ upper => upper hzero⟩⟩

end MO478719
