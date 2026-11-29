import Detour

namespace A324274

open OMA.S_oeis_a324274

private def westVisits (k : ℕ) (v : Finset Square) : Finset Square :=
  insert (4 * k + 2, 2)
    (insert (4 * k + 3, 2) (insert (4 * k + 5, 2) (insert (4 * k + 4, 2) v)))

private theorem mem_westVisits (k x : ℕ) (v : Finset Square) :
    (x, 2) ∈ westVisits k v ↔
      (4 * k + 2 ≤ x ∧ x ≤ 4 * k + 5) ∨ (x, 2) ∈ v := by
  simp only [westVisits, Finset.mem_insert, Prod.mk.injEq, and_true]
  by_cases h : (x, 2) ∈ v <;> simp [h]
  all_goals omega

private theorem westVisits_other (k : ℕ) (v : Finset Square) (x y : ℕ) (hy : y ≠ 2) :
    (x, y) ∈ westVisits k v ↔ (x, y) ∈ v := by
  simp [westVisits, hy]

/-- A detour starting east of column two sweeps west and takes the long ending. -/
theorem row_two_positive (k : ℕ) (v : Finset Square)
    (htop : ∀ x ≤ 4 * k + 6, (x, 0) ∈ v)
    (hmiddle : ∀ x ≤ 4 * k + 6, (x, 1) ∈ v)
    (hrow : ∀ x ≤ 4 * k + 6, (x, 2) ∈ v ↔ x = 0 ∨ x = 4 * k + 6)
    (hlower : ∀ x ≤ 2, ∀ y : ℕ, 3 ≤ y → (x, y) ∉ v) :
    Stops ((4 * k + 6, 2), v) := by
  induction k generalizing v with
  | zero =>
    have hf (x : ℕ) (hx : x ≤ 4 * 0 + 5) (hp : 0 < x) : (x, 2) ∉ v := by
      rw [hrow x (by omega)]
      omega
    apply detour_block 0 v (htop _ (by omega)) (hmiddle _ (by omega)) (htop _ (by omega))
      (hf _ (by omega) (by omega)) (hf _ (by omega) (by omega))
      (hf _ (by omega) (by omega)) (hf _ (by omega) (by omega))
    change Stops ((4 * 0 + 2, 2), westVisits 0 v)
    apply detour_tail_positive
    all_goals first
      | exact (mem_westVisits 0 0 v).2 (Or.inr ((hrow 0 (by decide)).2 (Or.inl rfl)))
      | exact (mem_westVisits 0 _ v).2 (Or.inl (by decide))
      | solve
        | rw [mem_westVisits, hrow 1 (by decide)]
          decide
      | exact (westVisits_other _ _ _ _ (by decide)).2 (htop _ (by decide))
      | exact (westVisits_other _ _ _ _ (by decide)).2 (hmiddle _ (by decide))
      | exact fun h => hlower _ (by decide) _ (by decide)
          ((westVisits_other _ _ _ _ (by decide)).1 h)
  | succ k ih =>
    have hf (x : ℕ) (hx : x ≤ 4 * (k + 1) + 5) (hp : 0 < x) : (x, 2) ∉ v := by
      rw [hrow x (by omega)]
      omega
    apply detour_block (k + 1) v (htop _ (by omega)) (hmiddle _ (by omega)) (htop _ (by omega))
      (hf _ (by omega) (by omega)) (hf _ (by omega) (by omega))
      (hf _ (by omega) (by omega)) (hf _ (by omega) (by omega))
    change Stops ((4 * (k + 1) + 2, 2), westVisits (k + 1) v)
    have hcol : 4 * (k + 1) + 2 = 4 * k + 6 := by omega
    rw [hcol]
    exact ih _ (fun x hx => (westVisits_other _ _ _ _ (by decide)).2 (htop x (by omega)))
      (fun x hx => (westVisits_other _ _ _ _ (by decide)).2 (hmiddle x (by omega)))
      (fun x hx => by rw [mem_westVisits, hrow x (by omega)]; omega)
      (fun x hx y hy => by rw [westVisits_other _ _ _ _ (by omega)]; exact hlower x hx y hy)

/-- A blocked row-one exit terminates when the completed rows cover its upward moves. -/
theorem detour_stops (k : ℕ) (v : Finset Square)
    (htop : ∀ x ≤ 4 * k + 2, (x, 0) ∈ v)
    (hmiddle : ∀ x ≤ 4 * k + 5, (x, 1) ∈ v)
    (hblock : (4 * k + 7, 1) ∈ v)
    (hup : (4 * k + 5, 0) ∈ v)
    (hrow : ∀ x ≤ 4 * k + 5, (x, 2) ∈ v ↔ x = 0)
    (hdeep : ∀ x ≤ 4 * k + 5, ∀ y : ℕ, 3 ≤ y → (x, y) ∉ v) :
    Stops ((4 * k + 5, 1), v) := by
  have fresh (x : ℕ) (hx : x ≤ 4 * k + 5) (hp : 0 < x) : (x, 2) ∉ v := by
    rw [hrow x hx]
    omega
  apply detour_entry k v (hmiddle _ (by omega)) hblock hup (hdeep _ (by omega) 3 (by omega))
    (fresh _ (by omega) (by omega)) (fresh _ (by omega) (by omega))
    (fresh _ (by omega) (by omega))
  cases k with
  | zero =>
    apply detour_tail_zero
    · simp [(hrow 0 (by decide)).2 rfl]
    · simp [htop 2 (by decide)]
    · simp [hmiddle 4 (by decide)]
    · simp [fresh 4 (by decide) (by decide)]
    · simp
  | succ k =>
    have hc : 4 * (k + 1) + 2 = 4 * k + 6 := by omega
    rw [hc]
    apply row_two_positive
    · intro x hx
      simp [htop x (by omega)]
    · intro x hx
      simp [hmiddle x (by omega)]
    · intro x hx
      simp only [Finset.mem_insert, Prod.mk.injEq, and_true, hrow x (by omega)]
      omega
    · intro x hx y hy
      have h₁ : x ≠ 4 * (k + 1) + 5 := by omega
      have h₂ : x ≠ 4 * k + 6 := by omega
      have h₃ : x ≠ 4 * (k + 1) + 3 := by omega
      simp [h₁, h₂, h₃, hdeep x (by omega) y hy]

end A324274
