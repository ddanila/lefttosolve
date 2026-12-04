import OMAStatements.S_mo_492230
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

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

private def paddedCut {m : ℕ} (xs : List ℝ) (i : Fin (m+2)) : ℝ :=
  ((0 :: xs ++ [1])[i.val]?).getD 0

private theorem paddedCut_first {m : ℕ} (xs : List ℝ) :
    paddedCut xs (0 : Fin (m+2)) = 0 := rfl

private theorem paddedCut_last {m : ℕ} (xs : List ℝ) (hlen : xs.length = m) :
    paddedCut xs (Fin.last (m+1)) = 1 := by
  change ((xs ++ [1])[m]?).getD 0 = 1
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  rfl

private theorem paddedCut_mono {m : ℕ} (xs : List ℝ) (hlen : xs.length = m)
    (hxs : xs.Pairwise (· ≤ ·)) (hmem : ∀ x ∈ xs, x ∈ Set.Icc (0 : ℝ) 1) :
    Monotone (paddedCut (m := m) xs) := by
  let ys : List ℝ := 0 :: xs ++ [1]
  have hlen' : ys.length = m+2 := by simp [ys, hlen]
  have hs : ys.Pairwise (· ≤ ·) := by
    change (0 :: (xs ++ [1])).Pairwise (· ≤ ·)
    rw [List.pairwise_cons, List.pairwise_append]
    refine ⟨?_, hxs, by simp, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact (hmem x hx).1
      · simpa using List.mem_singleton.mp hx ▸ (zero_le_one : (0 : ℝ) ≤ 1)
    · intro x hx y hy
      rw [List.mem_singleton.mp hy]
      exact (hmem x hx).2
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact le_rfl
  change (ys[i.val]?).getD 0 ≤ (ys[j.val]?).getD 0
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
  exact List.pairwise_iff_getElem.mp hs _ _ (by omega) (by omega) hij

private theorem real_mid_nonneg_le_one {J : ℕ} (hJ : 0 < J) (i : Fin J) :
    mid i ∈ Set.Icc (0 : ℝ) 1 := by
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  have hi : (i.val : ℝ) + 1 ≤ J := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  constructor
  · exact div_nonneg (by positivity) hj.le
  · unfold mid
    exact (div_le_iff₀ hj).mpr (by linarith)

noncomputable def idealRow {m : ℕ} (x : Fin m → ℝ) (θ : Fin (m+1) → ℝ) :
    EuclideanSpace ℂ (Fin (m+1)) :=
  polarRow (spacing (paddedCut (List.ofFn x).mergeSort)) (fun i => 2 * Real.pi * θ i)

theorem norm_idealRow {m : ℕ} (x : Fin m → ℝ) (θ : Fin (m+1) → ℝ)
    (hx : ∀ i, x i ∈ Set.Ico 0 1) : ‖idealRow x θ‖ = 1 := by
  let xs := (List.ofFn x).mergeSort
  let c : Fin (m+2) → ℝ := paddedCut xs
  have hl : xs.length = m := by simp [xs]
  have hm : Monotone c := paddedCut_mono xs hl (sorted_real_mergeSort _) (by
    intro x' hx'
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_mergeSort.mp hx')
    exact ⟨(hx i).1, (hx i).2.le⟩)
  apply norm_polarRow _ _
  · intro i
    exact sub_nonneg.mpr (hm (show i.val ≤ i.val+1 by omega))
  · change ∑ i, spacing c i = 1
    rw [sum_spacing]
    change paddedCut xs (Fin.last (m+1)) - paddedCut xs (0 : Fin (m+2)) = 1
    rw [paddedCut_first, paddedCut_last _ hl, sub_zero]

private theorem gridRow_polar {m J : ℕ} (a : Fin m → Fin J) (b : Fin (m+1) → Fin J) :
    WithLp.toLp 2 (gridRow a b) =
      polarRow (spacing (paddedCut (List.ofFn fun i => mid (a i)).mergeSort))
        (fun i => 2 * Real.pi * mid (b i)) := by
  apply PiLp.ext
  intro i
  change gridRow a b i = _
  unfold gridRow polarRow ray spacing paddedCut
  simp only [Fin.val_succ, Fin.val_castSucc]
  rw [mul_comm Complex.I]
  rfl

theorem norm_gridRow {m J : ℕ} (hJ : 0 < J) (a : Fin m → Fin J) (b : Fin (m+1) → Fin J) :
    ‖(WithLp.toLp 2 (gridRow a b) : EuclideanSpace ℂ (Fin (m+1)))‖ = 1 := by
  rw [gridRow_polar]
  let ys := (List.ofFn fun i => mid (a i)).mergeSort
  let c : Fin (m+2) → ℝ := paddedCut ys
  have hr : ys.length = m := by simp [ys]
  have hm : Monotone c := paddedCut_mono ys hr (sorted_real_mergeSort _) (by
    intro y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_mergeSort.mp hy)
    exact real_mid_nonneg_le_one hJ (a i))
  apply norm_polarRow _ _
  · intro i
    exact sub_nonneg.mpr (hm (show i.val ≤ i.val+1 by omega))
  · change ∑ i, spacing c i = 1
    rw [sum_spacing]
    change paddedCut ys (Fin.last (m+1)) - paddedCut ys (0 : Fin (m+2)) = 1
    rw [paddedCut_first, paddedCut_last _ hr, sub_zero]

/-- The uniform coordinates and their exact statement grid rows are coupled
with the advertised Euclidean error. -/
theorem gridRow_coupling {m J : ℕ} (hJ : 0 < J) (x : Fin m → ℝ)
    (θ : Fin (m+1) → ℝ) (hx : ∀ i, x i ∈ Set.Ico 0 1) (hθ : ∀ i, θ i ∈ Set.Ico 0 1) :
    let a := fun i => binIndex hJ (x i) (hx i)
    let b := fun i => binIndex hJ (θ i) (hθ i)
    ‖idealRow x θ - WithLp.toLp 2 (gridRow a b)‖ ≤
      Real.sqrt (((m+1 : ℕ) : ℝ) / J) + Real.pi / J := by
  dsimp only
  let a := fun i => binIndex hJ (x i) (hx i)
  let b := fun i => binIndex hJ (θ i) (hθ i)
  let xs := (List.ofFn x).mergeSort
  let ys := (List.ofFn fun i => mid (a i)).mergeSort
  have hl : xs.length = m := by simp [xs]
  have hr : ys.length = m := by simp [ys]
  have hxs : Monotone (paddedCut (m := m) xs) :=
    paddedCut_mono xs hl (sorted_real_mergeSort _) (by
      intro x' hx'
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_mergeSort.mp hx')
      exact ⟨(hx i).1, (hx i).2.le⟩)
  have hys : Monotone (paddedCut (m := m) ys) :=
    paddedCut_mono ys hr (sorted_real_mergeSort _) (by
      intro y' hy'
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_mergeSort.mp hy')
      exact real_mid_nonneg_le_one hJ (a i))
  change ‖idealRow x θ - WithLp.toLp 2 (gridRow a b)‖ ≤ _
  rw [gridRow_polar]
  exact norm_rounded_row_sub_le hJ _ _ _ _ hxs hys
    (paddedCut_first _) (paddedCut_last _ hr)
    (fun i => abs_cut_sub_binned_le hJ x hx i.val)
    (fun i => abs_angle_sub_midpointRound_le hJ (hθ i).1)

/-- Each rounded bin has the same mass under uniform Lebesgue measure. -/
theorem volume_bin {J : ℕ} (hJ : 0 < J) (j : Fin J) :
    MeasureTheory.volume {x : ℝ | x ∈ Set.Ico 0 1 ∧ ⌊(J : ℝ) * x⌋₊ = j.val} =
      ENNReal.ofReal (1 / (J : ℝ)) := by
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  have hj1 : (j.val : ℝ) + 1 ≤ J := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  have he : {x : ℝ | x ∈ Set.Ico 0 1 ∧ ⌊(J : ℝ) * x⌋₊ = j.val} =
      Set.Ico ((j.val : ℝ) / J) (((j.val : ℝ) + 1) / J) := by
    ext x
    constructor
    · rintro ⟨hx, hfloor⟩
      obtain ⟨hl, hu⟩ := (Nat.floor_eq_iff (mul_nonneg hj.le hx.1)).mp hfloor
      exact ⟨(div_le_iff₀ hj).mpr (by rwa [mul_comm]),
        (lt_div_iff₀ hj).mpr (by rwa [mul_comm])⟩
    · rintro ⟨hl, hu⟩
      have h0 := (div_nonneg (Nat.cast_nonneg j.val) hj.le).trans hl
      have h1 : x < 1 := hu.trans_le ((div_le_iff₀ hj).mpr (by simpa only [one_mul] using hj1))
      exact ⟨⟨h0, h1⟩, (Nat.floor_eq_iff (mul_nonneg hj.le h0)).mpr
        ⟨by rw [mul_comm]; exact (div_le_iff₀ hj).mp hl,
         by rw [mul_comm]; exact (lt_div_iff₀ hj).mp hu⟩⟩
  rw [he, Real.volume_Ico]
  congr 1
  ring

/-- Pointwise estimate before averaging over the uniform coordinates. -/
theorem ideal_score_grid_error {n m J K : ℕ} (hJ : 0 < J) (hK : 0 < K)
    (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e)
    (x : Fin n → Fin m → ℝ) (θ : Fin n → Fin (m+1) → ℝ)
    (hx : ∀ i j, x i j ∈ Set.Ico 0 1) (hθ : ∀ i j, θ i j ∈ Set.Ico 0 1) :
    let a := fun i j => binIndex hJ (x i j) (hx i j)
    let b := fun i j => binIndex hJ (θ i j) (hθ i j)
    let u := fun i => idealRow (x i) (θ i)
    let z := fun e : Edge n => inner ℂ (u e.val.2) (u e.val.1)
    (∀ e, z e ≠ 0) →
      |best w (gramPhase fun i j => u i j) -
        meshBest K w (gramPhase fun i => gridRow (a i) (b i))| ≤
        (∑ e, w e * (4 * (Real.sqrt (((m+1 : ℕ) : ℝ) / J) + Real.pi / J) / ‖z e‖)) +
          (∑ e, w e) * (2 * Real.pi / K) := by
  dsimp only
  intro hz
  let a := fun i j => binIndex hJ (x i j) (hx i j)
  let b := fun i j => binIndex hJ (θ i j) (hθ i j)
  let u := fun i => idealRow (x i) (θ i)
  let v : Fin n → EuclideanSpace ℂ (Fin (m+1)) :=
    fun i => WithLp.toLp 2 (gridRow (a i) (b i))
  let z := fun e : Edge n => inner ℂ (u e.val.2) (u e.val.1)
  let y := fun e : Edge n => inner ℂ (v e.val.2) (v e.val.1)
  let δ := Real.sqrt (((m+1 : ℕ) : ℝ) / J) + Real.pi / J
  have hφ (s : Fin n → EuclideanSpace ℂ (Fin (m+1))) :
      gramPhase (fun i j => s i j) = fun e => (inner ℂ (s e.val.2) (s e.val.1)).arg := by
    funext e
    unfold gramPhase
    rw [PiLp.inner_apply]
    rfl
  change |best w (gramPhase fun i j => u i j) -
    meshBest K w (gramPhase fun i j => v i j)| ≤ _
  rw [hφ u, hφ v]
  refine (abs_best_sub_meshBest_le hK w hw z y hz).trans (add_le_add ?_ le_rfl)
  apply Finset.sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_left _ (hw e)
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  have he : ‖z e - y e‖ ≤ 2 * δ :=
    norm_gram_sub_le _ _ _ _ ((norm_idealRow _ _ (hx _)).le)
      ((norm_gridRow hJ _ _).le) δ (gridRow_coupling hJ _ _ (hx _) (hθ _))
      (gridRow_coupling hJ _ _ (hx _) (hθ _))
  change 2 * ‖z e - y e‖ ≤ 4 * δ
  linarith only [he]

end MO492230
