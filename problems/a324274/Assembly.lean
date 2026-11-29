import RowTwo

namespace A324274

open OMA.S_oeis_a324274

/-- The common sweeps, up to the start of the last horizontal block. -/
private theorem reach_block (k n : ℕ) (v : Finset Square)
    (hroof : ∀ x < 4 * k + 4, (x, 0) ∈ v ↔ x = 4 * k + 2)
    (h02 : (0, 2) ∉ v)
    (hrow : ∀ x ≤ 4 * n, (x, 1) ∉ v)
    (htop : ∀ i < n, (4 * i + 3, 0) ∈ v ∨ 4 * i + 3 < 4 * k + 4)
    (finish : ∀ w : Finset Square,
      (∀ x, (x, 0) ∈ w ↔ (x, 0) ∈ v ∨ x < 4 * k + 4) →
      (∀ x, (x, 1) ∈ w ↔ (x, 1) ∈ v ∨ x ≤ 4 * n) →
      (∀ x y : ℕ, 2 ≤ y → ((x, y) ∈ w ↔ (x, y) ∈ v ∨ (x = 0 ∧ y = 2))) →
      Stops ((4 * n, 1), w)) :
    Stops ((4 * k + 2, 0), v) := by
  apply top_down_stops k v hroof h02
  let b := insert (0, 2) (v ∪ roof (4 * k + 4))
  change Stops ((0, 2), b)
  have hb (x : ℕ) : (x, 1) ∈ b ↔ (x, 1) ∈ v := by simp [b, mem_roof]
  apply enter_row_one b (fun h => hrow 0 (by omega) ((hb 0).1 h))
  let c := insert (0, 1) b
  change Stops ((4 * 0, 1), c)
  have hc (x : ℕ) : (x, 1) ∈ c ↔ x = 0 ∨ (x, 1) ∈ v := by simp [c, hb]
  have hc0 (x : ℕ) : (x, 0) ∈ c ↔ (x, 0) ∈ v ∨ x < 4 * k + 4 := by
    simp [c, b, mem_roof]
  apply row_one_sweep n 0 c
  · intro x hx
    rw [hc]
    simp [hrow x (by omega : x ≤ 4 * n)]
  · intro i _ hi
    exact (hc0 _).2 (htop i (by omega))
  · intro w hw hoff
    simp only [Nat.zero_add, Nat.mul_zero] at hw ⊢
    have hw' (x : ℕ) : (x, 1) ∈ w ↔ (x, 1) ∈ v ∨ x ≤ 4 * n := by
      rw [hw, hc]
      by_cases h : (x, 1) ∈ v <;> simp [h]
      all_goals omega
    apply finish w
    · intro x
      exact (hoff (x, 0) (by simp)).trans (hc0 x)
    · exact hw'
    · intro x y hy
      have hy₁ : y ≠ 1 := by omega
      have hy₀ : y ≠ 0 := by omega
      simp [hoff (x, y) hy₁, c, b, mem_roof, hy₁, hy₀, or_comm]

/-- The common sweeps, up to and including the last horizontal block before a tail. -/
private theorem reach_tail (k n : ℕ) (v : Finset Square)
    (hroof : ∀ x < 4 * k + 4, (x, 0) ∈ v ↔ x = 4 * k + 2)
    (h02 : (0, 2) ∉ v)
    (hrow : ∀ x ≤ 4 * n + 3, (x, 1) ∉ v)
    (htop : ∀ i < n, (4 * i + 3, 0) ∈ v ∨ 4 * i + 3 < 4 * k + 4)
    (finish : ∀ w : Finset Square,
      (∀ x, (x, 0) ∈ w ↔ (x, 0) ∈ v ∨ x < 4 * k + 4) →
      (∀ x, (x, 1) ∈ w ↔ (x, 1) ∈ v ∨ x ≤ 4 * n + 3) →
      (∀ x y : ℕ, 2 ≤ y → ((x, y) ∈ w ↔ (x, y) ∈ v ∨ (x = 0 ∧ y = 2))) →
      Stops ((4 * n + 3, 1), w)) :
    Stops ((4 * k + 2, 0), v) := by
  apply reach_block k n v hroof h02 (fun x hx => hrow x (by omega)) htop
  intro w hw₀ hw' hoff
  apply row_one_block n w
  · intro x hx
    simp [hw', hrow x (by omega : x ≤ 4 * n + 3)]
  apply finish
  · intro x
    simp [hw₀]
  · intro x
    simp only [Finset.mem_insert, Prod.mk.injEq, and_true, hw']
    by_cases h : (x, 1) ∈ v <;> simp [h]
    all_goals omega
  · intro x y hy
    have hy₁ : y ≠ 1 := by omega
    simp [hoff x y hy, hy₁]

private theorem before_exclusion {v : Finset Square} {a b x y : ℕ}
    (h : BeforeTop a b v) (hxy : x < a ∨ y < b) : (x, y) ∉ v := by
  intro hm
  obtain ⟨hx, hy⟩ := h _ hm
  omega

private theorem finish_up (k n : ℕ) (v : Finset Square)
    (hroof : ∀ x < 4 * k + 4, (x, 0) ∈ v ↔ x = 4 * k + 2)
    (h02 : (0, 2) ∉ v)
    (hrow : ∀ x ≤ 4 * n + 3, (x, 1) ∉ v)
    (htop : ∀ i < n, (4 * i + 3, 0) ∈ v ∨ 4 * i + 3 < 4 * k + 4)
    (hfresh : (4 * n + 3, 0) ∉ v)
    (hfar : 4 * k + 4 ≤ 4 * n + 3)
    (finish : ∀ w : Finset Square,
      (∀ x, (x, 0) ∈ w ↔ x = 4 * n + 3 ∨ (x, 0) ∈ v ∨ x < 4 * k + 4) →
      (∀ x, (x, 1) ∈ w ↔ (x, 1) ∈ v ∨ x ≤ 4 * n + 3) →
      Stops ((4 * n + 3, 0), w)) :
    Stops ((4 * k + 2, 0), v) := by
  apply reach_tail k n v hroof h02 hrow htop
  intro w hw₀ hw₁ _
  apply row_one_exit n w
  · rw [hw₀]
    exact fun h => h.elim hfresh (Nat.not_lt_of_ge hfar)
  apply finish
  · intro x
    simp [hw₀]
  · intro x
    simp [hw₁]

private theorem regular_turn_stops (k n : ℕ) (v : Finset Square)
    (hn : n = k + 1 ∨ n = k + 2)
    (hroof : ∀ x < 4 * k + 4, (x, 0) ∈ v ↔ x = 4 * k + 2)
    (h02 : (0, 2) ∉ v)
    (hrow : ∀ x, (x, 1) ∉ v)
    (hcover : n = k + 2 → (4 * k + 7, 0) ∈ v)
    (hfresh : (4 * n + 3, 0) ∉ v)
    (finish : ∀ w : Finset Square,
      (∀ x, (x, 0) ∈ w ↔ x = 4 * n + 3 ∨ (x, 0) ∈ v ∨ x < 4 * k + 4) →
      (∀ x, (x, 1) ∈ w ↔ x ≤ 4 * n + 3) →
      Stops ((4 * n + 3, 0), w)) :
    Stops ((4 * k + 2, 0), v) := by
  refine finish_up k n v hroof h02 (fun x _ => hrow x) ?_ hfresh (by omega) ?_
  · intro i hi
    by_cases h : i ≤ k
    · exact Or.inr (by omega)
    · have he : 4 * i + 3 = 4 * k + 7 := by omega
      exact Or.inl (he.symm ▸ hcover (by omega))
  · intro w hw₀ hw₁
    exact finish w hw₀ (fun x => by simp [hw₁, hrow])

private theorem regular_first (k : ℕ) (old : Finset Square) (h : BeforeTop (4 * k + 2) 2 old) :
    Stops ((4 * k + 2, 0), insert (4 * k + 2, 0) old) := by
  have h₀ (x : ℕ) : (x, 0) ∉ old := before_exclusion h (Or.inr (by decide))
  have h₁ (x : ℕ) : (x, 1) ∉ old := before_exclusion h (Or.inr (by decide))
  have h₂ : (0, 2) ∉ old := before_exclusion h (Or.inl (by omega))
  apply regular_turn_stops k (k + 1) _ (Or.inl rfl)
  · intro x _
    simp [h₀]
  · simp [h₂]
  · intro x
    simp [h₁]
  · omega
  · simp [h₀]
    omega
  · intro w hw₀ _
    rw [show 4 * (k + 1) + 3 = 4 * k + 7 by omega]
    apply top_tail_first
    all_goals rw [hw₀]
    all_goals simp [h₀]
    all_goals omega

private theorem regular_second (k : ℕ) :
    Stops ((4 * k + 2, 0), ({(4 * k + 2, 0), (4 * k + 4, 0)} : Finset Square)) := by
  apply regular_turn_stops k (k + 1) _ (Or.inl rfl)
  · intro x hx
    simp
    omega
  · simp
  · intro x
    simp
  · omega
  · simp
    omega
  · intro w hw₀ hw₁
    rw [show 4 * (k + 1) + 3 = 4 * k + 7 by omega]
    apply top_tail_second
    all_goals first | rw [hw₀] | rw [hw₁]
    all_goals simp
    all_goals omega

private theorem regular_third (k : ℕ) (old : Finset Square) (h : BeforeTop (4 * k + 5) 2 old) :
    Stops ((4 * k + 2, 0), (insert (4 * k + 2, 0) (insert (4 * k + 4, 0) (insert (4 * k + 5, 0) old)))) := by
  have h₀ (x : ℕ) : (x, 0) ∉ old := before_exclusion h (Or.inr (by decide))
  have h₁ (x : ℕ) : (x, 1) ∉ old := before_exclusion h (Or.inr (by decide))
  have h₂ : (0, 2) ∉ old := before_exclusion h (Or.inl (by omega))
  apply regular_turn_stops k (k + 1) _ (Or.inl rfl)
  · intro x hx
    simp [h₀]
    omega
  · simp [h₂]
  · intro x
    simp [h₁]
  · omega
  · simp [h₀]
    omega
  · intro w hw₀ _
    rw [show 4 * (k + 1) + 3 = 4 * k + 7 by omega]
    apply top_tail_third
    all_goals rw [hw₀]
    all_goals simp [h₀]
    all_goals omega

private theorem regular_fourth (k : ℕ) :
    Stops ((4 * k + 2, 0), ({(4 * k + 2, 0), (4 * k + 4, 0), (4 * k + 5, 0), (4 * k + 7, 0)} : Finset Square)) := by
  apply regular_turn_stops k (k + 2) _ (Or.inr rfl)
  · intro x hx
    simp
    omega
  · simp
  · intro x
    simp
  · intro _; simp
  · simp
    omega
  · intro w hw₀ _
    rw [show 4 * (k + 2) + 3 = 4 * k + 11 by omega]
    apply top_tail_fourth
    all_goals rw [hw₀]
    all_goals simp
    all_goals omega

private theorem blocked_turn (k : ℕ) (old : Finset Square)
    (h : BeforeTop (4 * k + 7) 1 old) (hblock : (4 * k + 7, 1) ∈ old) :
    Stops ((4 * k + 2, 0), insert (4 * k + 2, 0)
      (insert (4 * k + 4, 0) (insert (4 * k + 5, 0) (insert (4 * k + 7, 0) old)))) := by
  have h₀ (x : ℕ) : (x, 0) ∉ old := before_exclusion h (Or.inr (by decide))
  have hoff (x y : ℕ) (hx : x < 4 * k + 7) : (x, y) ∉ old :=
    before_exclusion h (Or.inl hx)
  apply reach_block k (k + 1)
  · intro x hx
    simp [h₀]
    omega
  · simp [hoff 0 2 (by omega)]
  · intro x hx
    simp [hoff x 1 (by omega)]
  · intro j hj
    exact Or.inr (by omega)
  · intro w hw₀ hw₁ hw₂
    apply row_one_prefix (k + 1) w
    · intro x hx
      simp [hw₁, hoff x 1 (by omega : x < 4 * k + 7)]
    have h₄ : 4 * (k + 1) = 4 * k + 4 := by omega
    have h₅ : 4 * (k + 1) + 1 = 4 * k + 5 := by omega
    have h₆ : 4 * (k + 1) + 2 = 4 * k + 6 := by omega
    simp only [h₅, h₆]
    apply detour_stops k
    · intro x hx
      simp [hw₀, show x < 4 * k + 4 by omega]
    · intro x hx
      simp [hw₁, h₄]
      omega
    · simp [hw₁, hblock]
    · simp [hw₀]
    · intro x hx
      simp [hw₂ x 2 (by decide), hoff x 2 (by omega : x < 4 * k + 7)]
    · intro x hx y hy
      have hy₁ : y ≠ 1 := by omega
      have hy₂ : y ≠ 2 := by omega
      simp [show y ≠ 0 by omega, hy₁, hy₂, hw₂ x y (by omega), hoff x y (by omega : x < 4 * k + 7)]

theorem top_turn_stops (p : Square) (k : ℕ) (v : Finset Square)
    (hd : DescentFrom p ((4 * k + 2, 0), v)) : Stops ((4 * k + 2, 0), v) := by
  cases top_turn_history hd with
  | first h => exact regular_first k _ h
  | second => exact regular_second k
  | third h => exact regular_third k _ h
  | fourth => exact regular_fourth k
  | detour h hb => exact blocked_turn k _ h hb

end A324274

theorem A324274.solution : type_of% @OMA.S_oeis_a324274.main :=
  classification_of_top_termination top_turn_stops
