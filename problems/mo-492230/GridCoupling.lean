import OMAStatements.S_mo_492230

namespace MO492230

open OMA.S_mo_492230

/-- The bin used by the statement when a uniform coordinate is rounded. -/
noncomputable def binIndex {J : ℕ} (hJ : 0 < J) (x : ℝ) (hx : x ∈ Set.Ico 0 1) : Fin J :=
  ⟨⌊(J : ℝ) * x⌋₊, midpointRound_bin hJ hx⟩

/-- The statement's rounded internal cuts are the sorted original cuts
with the same midpoint map applied to each one. -/
theorem cuts_binIndex {m J : ℕ} (hJ : 0 < J) (x : Fin m → ℝ)
    (hx : ∀ i, x i ∈ Set.Ico 0 1) :
    cuts (fun i => binIndex hJ (x i) (hx i)) =
      0 :: ((List.ofFn x).mergeSort.map (midpointRound J)) ++ [1] := by
  rw [mergeSort_map_monotone _ (midpointRound_monotone _)]
  simp only [cuts, List.map_ofFn]
  rfl

/-- Every entry of the padded cut list changes by at most half a bin. -/
theorem abs_cut_sub_binned_le {m J : ℕ} (hJ : 0 < J) (x : Fin m → ℝ)
    (hx : ∀ i, x i ∈ Set.Ico 0 1) (k : ℕ) :
    |((0 :: (List.ofFn x).mergeSort ++ [1])[k]?).getD 0 -
      ((cuts (fun i => binIndex hJ (x i) (hx i)))[k]?).getD 0| ≤ 1 / (2 * J) := by
  rw [cuts_binIndex]
  let xs := (List.ofFn x).mergeSort
  change |((0 :: xs ++ [1])[k]?).getD 0 - ((0 :: xs.map (midpointRound J) ++ [1])[k]?).getD 0| ≤ _
  cases k with
  | zero => simp
  | succ k =>
    change |((xs ++ [1])[k]?).getD 0 - ((xs.map (midpointRound J) ++ [1])[k]?).getD 0| ≤ _
    by_cases hk : k < xs.length
    · have hkm : k < (xs.map (midpointRound J)).length := by simpa using hk
      rw [List.getElem?_append_left hk, List.getElem?_append_left hkm,
        List.getElem?_map, List.getElem?_eq_getElem hk]
      change |xs[k] - midpointRound J xs[k]| ≤ _
      apply abs_sub_midpointRound_le hJ
      have hm : xs[k] ∈ List.ofFn x :=
        (List.mem_mergeSort).mp (List.getElem_mem hk)
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
      rw [← hi]
      exact (hx i).1
    · have hkm : (xs.map (midpointRound J)).length ≤ k := by simpa using Nat.le_of_not_gt hk
      rw [List.getElem?_append_right (Nat.le_of_not_gt hk), List.getElem?_append_right hkm,
        List.length_map, sub_self, abs_zero]
      positivity

end MO492230
