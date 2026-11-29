import TopTails

namespace A324274

open OMA.S_oeis_a324274

/-- At the blocked row-one exit, the pawn turns down and then left along row two. -/
theorem detour_entry (k : ℕ) (v : Finset Square)
    (hleft : (4 * k + 3, 1) ∈ v)
    (hright : (4 * k + 7, 1) ∈ v)
    (htop : (4 * k + 5, 0) ∈ v)
    (hu : (4 * k + 5, 3) ∉ v)
    (hf : (4 * k + 5, 2) ∉ v)
    (hm : (4 * k + 3, 2) ∉ v)
    (he : (4 * k + 2, 2) ∉ v)
    (htail : Stops ((4 * k + 2, 2), insert (4 * k + 2, 2)
      (insert (4 * k + 3, 2) (insert (4 * k + 5, 2) (insert (4 * k + 5, 3) v))))) :
    Stops ((4 * k + 5, 1), v) := by
  let v₁ := insert (4 * k + 5, 3) v
  let v₂ := insert (4 * k + 5, 2) v₁
  let v₃ := insert (4 * k + 3, 2) v₂
  let v₄ := insert (4 * k + 2, 2) v₃
  have h5 : 2 ≤ 4 * k + 5 := by omega
  have hl : 4 * k + 5 - 2 = 4 * k + 3 := by omega
  have hr : 4 * k + 5 + 2 = 4 * k + 7 := by omega
  apply Stops.step (r := ((4 * k + 5, 3), v₁))
  · simp [advance, destinations, offset_label_parity, h5, hl, hr, hleft, hright, hu, v₁]
  apply Stops.step (r := ((4 * k + 5, 2), v₂))
  · have h : 1 ≤ 4 * k + 5 := by omega
    have hs : 4 * k + 5 - 1 = 4 * k + 4 := by omega
    have ha : 4 * k + 5 + 1 = 4 * k + 6 := by omega
    simp [advance, destinations, offset_label_parity, h, hs, ha, hf, v₂, v₁]
  apply Stops.step (r := ((4 * k + 3, 2), v₃))
  · simp [advance, destinations, offset_label_parity, h5, hl, hr, htop, hm, v₃, v₂, v₁]
  apply Stops.step (r := ((4 * k + 2, 2), v₄))
  · have h : 1 ≤ 4 * k + 3 := by omega
    have hs : 4 * k + 3 - 1 = 4 * k + 2 := by omega
    have ha : 4 * k + 3 + 1 = 4 * k + 4 := by omega
    simp [advance, destinations, offset_label_parity, h, hs, ha, he, v₄, v₃, v₂, v₁]
  exact htail

/-- One westward block in row two, with the eligible upward moves already visited. -/
theorem detour_block (k : ℕ) (v : Finset Square)
    (hu₆ : (4 * k + 6, 0) ∈ v)
    (hu₄ : (4 * k + 4, 1) ∈ v)
    (hu₅ : (4 * k + 5, 0) ∈ v)
    (hf₄ : (4 * k + 4, 2) ∉ v)
    (hf₅ : (4 * k + 5, 2) ∉ v)
    (hf₃ : (4 * k + 3, 2) ∉ v)
    (hf₂ : (4 * k + 2, 2) ∉ v)
    (htail : Stops ((4 * k + 2, 2), insert (4 * k + 2, 2)
      (insert (4 * k + 3, 2) (insert (4 * k + 5, 2) (insert (4 * k + 4, 2) v))))) :
    Stops ((4 * k + 6, 2), v) := by
  let v₄ := insert (4 * k + 4, 2) v
  let v₅ := insert (4 * k + 5, 2) v₄
  let v₃ := insert (4 * k + 3, 2) v₅
  let v₂ := insert (4 * k + 2, 2) v₃
  apply Stops.step (r := ((4 * k + 4, 2), v₄))
  · have h : 2 ≤ 4 * k + 6 := by omega
    have hl : 4 * k + 6 - 2 = 4 * k + 4 := by omega
    have hr : 4 * k + 6 + 2 = 4 * k + 8 := by omega
    simp [advance, destinations, offset_label_parity, h, hl, hr, hu₆, hf₄, v₄]
  apply Stops.step (r := ((4 * k + 5, 2), v₅))
  · have h : 1 ≤ 4 * k + 4 := by omega
    have hl : 4 * k + 4 - 1 = 4 * k + 3 := by omega
    have hr : 4 * k + 4 + 1 = 4 * k + 5 := by omega
    simp [advance, destinations, offset_label_parity, h, hl, hr, hu₄, hf₅, v₅, v₄]
  apply Stops.step (r := ((4 * k + 3, 2), v₃))
  · have h : 2 ≤ 4 * k + 5 := by omega
    have hl : 4 * k + 5 - 2 = 4 * k + 3 := by omega
    have hr : 4 * k + 5 + 2 = 4 * k + 7 := by omega
    simp [advance, destinations, offset_label_parity, h, hl, hr, hu₅, hf₃, v₃, v₅, v₄]
  apply Stops.step (r := ((4 * k + 2, 2), v₂))
  · have h : 1 ≤ 4 * k + 3 := by omega
    have hl : 4 * k + 3 - 1 = 4 * k + 2 := by omega
    have hr : 4 * k + 3 + 1 = 4 * k + 4 := by omega
    simp [advance, destinations, offset_label_parity, h, hl, hr, hf₂, v₂, v₃, v₅, v₄]
  exact htail

theorem detour_tail_zero (v : Finset Square)
    (h0_2 : (0, 2) ∈ v)
    (h2_0 : (2, 0) ∈ v)
    (h4_1 : (4, 1) ∈ v)
    (h4_2 : (4, 2) ∉ v)
    (h5_2 : (5, 2) ∈ v) :
    Stops ((2, 2), v) := by
  let v1 := insert (4, 2) v
  apply Stops.step (r := ((4, 2), v1))
  · simp [advance, destinations, label, v1, h2_0, h0_2, h4_2]
  apply Stops.final
  simp [advance, destinations, label, v1, h4_1, h5_2]

theorem detour_tail_positive (v : Finset Square)
    (h0_2 : (0, 2) ∈ v)
    (h0_3 : (0, 3) ∉ v)
    (h0_4 : (0, 4) ∉ v)
    (h0_5 : (0, 5) ∉ v)
    (h0_6 : (0, 6) ∉ v)
    (h1_0 : (1, 0) ∈ v)
    (h1_2 : (1, 2) ∉ v)
    (h1_3 : (1, 3) ∉ v)
    (h1_4 : (1, 4) ∉ v)
    (h1_5 : (1, 5) ∉ v)
    (h2_0 : (2, 0) ∈ v)
    (h2_1 : (2, 1) ∈ v)
    (h2_3 : (2, 3) ∉ v)
    (h2_4 : (2, 4) ∉ v)
    (h2_5 : (2, 5) ∉ v)
    (h3_2 : (3, 2) ∈ v)
    (h4_2 : (4, 2) ∈ v) :
    Stops ((2, 2), v) := by
  let v1 := insert (2, 4) v
  apply Stops.step (r := ((2, 4), v1))
  · simp [advance, destinations, label, v1, h2_0, h0_2, h4_2, h2_4]
  let v2 := insert (2, 3) v1
  apply Stops.step (r := ((2, 3), v2))
  · simp [advance, destinations, label, v2, v1, h2_3]
  let v3 := insert (0, 3) v2
  apply Stops.step (r := ((0, 3), v3))
  · simp [advance, destinations, label, v3, v2, v1, h2_1, h0_3]
  let v4 := insert (0, 4) v3
  apply Stops.step (r := ((0, 4), v4))
  · simp [advance, destinations, label, v4, v3, v2, v1, h0_4]
  let v5 := insert (0, 6) v4
  apply Stops.step (r := ((0, 6), v5))
  · simp [advance, destinations, label, v5, v4, v3, v2, v1, h0_2, h0_6]
  let v6 := insert (0, 5) v5
  apply Stops.step (r := ((0, 5), v6))
  · simp [advance, destinations, label, v6, v5, v4, v3, v2, v1, h0_5]
  let v7 := insert (2, 5) v6
  apply Stops.step (r := ((2, 5), v7))
  · simp [advance, destinations, label, v7, v6, v5, v4, v3, v2, v1, h2_5]
  let v8 := insert (1, 5) v7
  apply Stops.step (r := ((1, 5), v8))
  · simp [advance, destinations, label, v8, v7, v6, v5, v4, v3, v2, v1, h1_5]
  let v9 := insert (1, 3) v8
  apply Stops.step (r := ((1, 3), v9))
  · simp [advance, destinations, label, v9, v8, v7, v6, v5, v4, v3, v2, v1, h1_3]
  let v10 := insert (1, 2) v9
  apply Stops.step (r := ((1, 2), v10))
  · simp [advance, destinations, label, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, h1_2]
  let v11 := insert (1, 4) v10
  apply Stops.step (r := ((1, 4), v11))
  · simp [advance, destinations, label, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, h1_0, h3_2, h1_4]
  apply Stops.final
  simp [advance, destinations, label, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1]

end A324274
