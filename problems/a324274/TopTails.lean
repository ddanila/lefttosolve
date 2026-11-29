import RowOne

namespace A324274

open OMA.S_oeis_a324274

theorem offset_label_parity (k r y : ℕ) :
    label (4 * k + r, y) % 2 =
      ((if (r + y) % 4 = 1 ∨ (r + y) % 4 = 2 then 1 else 0) + y + 1) % 2 := by
  rw [label_parity]
  have h : (4 * k + r + y) % 4 = (r + y) % 4 := by omega
  rw [h]

theorem top_tail_first (k : ℕ) (v : Finset Square)
    (h7_0 : (4 * k + 7, 0) ∈ v)
    (h5_0 : (4 * k + 5, 0) ∉ v)
    (h4_0 : (4 * k + 4, 0) ∉ v)
    (h6_0 : (4 * k + 6, 0) ∉ v)
    (h2_0 : (4 * k + 2, 0) ∈ v) :
    Stops ((4 * k + 7, 0), v) := by
  have hl0 : 2 ≤ 4 * k + 7 := by omega
  have hs0 : 4 * k + 7 - 2 = 4 * k + 5 := by omega
  have hr0 : 4 * k + 7 + 2 = 4 * k + 9 := by omega
  let v1 := insert (4 * k + 5, 0) v
  apply Stops.step (r := ((4 * k + 5, 0), v1))
  · simp [advance, destinations, offset_label_parity, hl0, hs0, hr0, v1, h5_0]
  have hl1 : 1 ≤ 4 * k + 5 := by omega
  have hs1 : 4 * k + 5 - 1 = 4 * k + 4 := by omega
  have hr1 : 4 * k + 5 + 1 = 4 * k + 6 := by omega
  let v2 := insert (4 * k + 4, 0) v1
  apply Stops.step (r := ((4 * k + 4, 0), v2))
  · simp [advance, destinations, offset_label_parity, hl1, hs1, hr1, v2, v1, h4_0]
  have hl2 : 2 ≤ 4 * k + 4 := by omega
  have hs2 : 4 * k + 4 - 2 = 4 * k + 2 := by omega
  have hr2 : 4 * k + 4 + 2 = 4 * k + 6 := by omega
  let v3 := insert (4 * k + 6, 0) v2
  apply Stops.step (r := ((4 * k + 6, 0), v3))
  · simp [advance, destinations, offset_label_parity, hl2, hs2, hr2, v3, v2, v1, h6_0, h2_0]
  have hl3 : 1 ≤ 4 * k + 6 := by omega
  have hs3 : 4 * k + 6 - 1 = 4 * k + 5 := by omega
  have hr3 : 4 * k + 6 + 1 = 4 * k + 7 := by omega
  apply Stops.final
  simp [advance, destinations, offset_label_parity, h7_0, hl3, hs3, hr3, v3, v2, v1, h5_0]

theorem top_tail_second (k : ℕ) (v : Finset Square)
    (h5_0 : (4 * k + 5, 0) ∉ v)
    (h4_0 : (4 * k + 4, 0) ∈ v)
    (h5_1 : (4 * k + 5, 1) ∈ v) :
    Stops ((4 * k + 7, 0), v) := by
  have hl0 : 2 ≤ 4 * k + 7 := by omega
  have hs0 : 4 * k + 7 - 2 = 4 * k + 5 := by omega
  have hr0 : 4 * k + 7 + 2 = 4 * k + 9 := by omega
  let v1 := insert (4 * k + 5, 0) v
  apply Stops.step (r := ((4 * k + 5, 0), v1))
  · simp [advance, destinations, offset_label_parity, hl0, hs0, hr0, v1, h5_0]
  have hl1 : 1 ≤ 4 * k + 5 := by omega
  have hs1 : 4 * k + 5 - 1 = 4 * k + 4 := by omega
  have hr1 : 4 * k + 5 + 1 = 4 * k + 6 := by omega
  apply Stops.final
  simp [advance, destinations, offset_label_parity, hl1, hs1, hr1, v1, h4_0, h5_1]

private theorem top_tail_from_nine (k : ℕ) (v : Finset Square)
    (h8_0 : (4 * k + 8, 0) ∉ v)
    (h6_0 : (4 * k + 6, 0) ∉ v)
    (h7_0 : (4 * k + 7, 0) ∈ v) :
    Stops ((4 * k + 9, 0), v) := by
  have hl1 : 1 ≤ 4 * k + 9 := by omega
  have hs1 : 4 * k + 9 - 1 = 4 * k + 8 := by omega
  have hr1 : 4 * k + 9 + 1 = 4 * k + 10 := by omega
  let v2 := insert (4 * k + 8, 0) v
  apply Stops.step (r := ((4 * k + 8, 0), v2))
  · simp [advance, destinations, offset_label_parity, hl1, hs1, hr1, v2, h8_0]
  have hl2 : 2 ≤ 4 * k + 8 := by omega
  have hs2 : 4 * k + 8 - 2 = 4 * k + 6 := by omega
  have hr2 : 4 * k + 8 + 2 = 4 * k + 10 := by omega
  let v3 := insert (4 * k + 6, 0) v2
  apply Stops.step (r := ((4 * k + 6, 0), v3))
  · simp [advance, destinations, offset_label_parity, hl2, hs2, hr2, v3, v2, h6_0]
  have hl3 : 1 ≤ 4 * k + 6 := by omega
  have hs3 : 4 * k + 6 - 1 = 4 * k + 5 := by omega
  have hr3 : 4 * k + 6 + 1 = 4 * k + 7 := by omega
  apply Stops.final
  simp [advance, destinations, offset_label_parity, hl3, hs3, hr3, v3, v2, h7_0]

theorem top_tail_third (k : ℕ) (v : Finset Square)
    (h7_0 : (4 * k + 7, 0) ∈ v)
    (h5_0 : (4 * k + 5, 0) ∈ v)
    (h9_0 : (4 * k + 9, 0) ∉ v)
    (h8_0 : (4 * k + 8, 0) ∉ v)
    (h6_0 : (4 * k + 6, 0) ∉ v) :
    Stops ((4 * k + 7, 0), v) := by
  have hl0 : 2 ≤ 4 * k + 7 := by omega
  have hs0 : 4 * k + 7 - 2 = 4 * k + 5 := by omega
  have hr0 : 4 * k + 7 + 2 = 4 * k + 9 := by omega
  let v1 := insert (4 * k + 9, 0) v
  apply Stops.step (r := ((4 * k + 9, 0), v1))
  · simp [advance, destinations, offset_label_parity, hl0, hs0, hr0, v1, h5_0, h9_0]
  apply top_tail_from_nine k v1
  · simp [v1, h8_0]
  · simp [v1, h6_0]
  · simp [v1, h7_0]

theorem top_tail_fourth (k : ℕ) (v : Finset Square)
    (h9_0 : (4 * k + 9, 0) ∉ v)
    (h8_0 : (4 * k + 8, 0) ∉ v)
    (h6_0 : (4 * k + 6, 0) ∉ v)
    (h7_0 : (4 * k + 7, 0) ∈ v) :
    Stops ((4 * k + 11, 0), v) := by
  have hl0 : 2 ≤ 4 * k + 11 := by omega
  have hs0 : 4 * k + 11 - 2 = 4 * k + 9 := by omega
  have hr0 : 4 * k + 11 + 2 = 4 * k + 13 := by omega
  let v1 := insert (4 * k + 9, 0) v
  apply Stops.step (r := ((4 * k + 9, 0), v1))
  · simp [advance, destinations, offset_label_parity, hl0, hs0, hr0, v1, h9_0]
  apply top_tail_from_nine k v1
  · simp [v1, h8_0]
  · simp [v1, h6_0]
  · simp [v1, h7_0]

end A324274
