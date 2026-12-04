import BasisBracket

namespace MO334168

theorem exists_direction_first (S : Finset Degree) :
    ∃ v : Degree, v.1 = 1 ∧ ∀ a ∈ S, a ≠ 0 → determinant v a ≠ 0 := by
  let n := S.sup fun a => a.2.natAbs
  refine ⟨(1, (n : ℤ) + 1), rfl, ?_⟩
  intro a ha hne heq
  have hb : a.2.natAbs ≤ n := Finset.le_sup (f := fun a => a.2.natAbs) ha
  have he : a.2 = ((n : ℤ) + 1) * a.1 := by
    simpa [determinant, sub_eq_zero] using heq
  by_cases hz : a.1 = 0
  · have hy : a.2 = 0 := by simp [he, hz]
    exact hne (Prod.ext hz hy)
  · have habs : a.2.natAbs = (n + 1) * a.1.natAbs := by
      have hcast : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by norm_num
      rw [he, Int.natAbs_mul, hcast, Int.natAbs_natCast]
    have hn : n + 1 ≤ (n + 1) * a.1.natAbs :=
      Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hz)
    omega

theorem exists_direction (S : Finset Degree) :
    ∃ v : Degree, v ≠ 0 ∧ ∀ a ∈ S, a ≠ 0 → determinant v a ≠ 0 := by
  obtain ⟨v, hv, h⟩ := exists_direction_first S
  exact ⟨v, fun hzero => by simp [hzero] at hv, h⟩

theorem exists_positive_shift (S : Finset Degree) :
    ∃ w : Degree, w ≠ 0 ∧
      ∀ a ∈ S, a ≠ 0 → determinant w a ≠ 0 ∧ 0 < (w + a).1 := by
  obtain ⟨v, hv, h⟩ := exists_direction_first S
  let n := S.sup fun a => a.1.natAbs
  let k : ℤ := (n : ℤ) + 1
  let w : Degree := (k * v.1, k * v.2)
  have hk : 0 < k := by dsimp [k]; omega
  have hw : w.1 = k := by simp [w, hv]
  refine ⟨w, ?_, ?_⟩
  · intro hzero
    have hz : w.1 = 0 := congrArg Prod.fst hzero
    omega
  · intro a ha hne
    have hd : determinant w a = k * determinant v a := by
      simp only [w, determinant]
      ring
    constructor
    · rw [hd]
      exact mul_ne_zero (ne_of_gt hk) (h a ha hne)
    · have hbound : a.1.natAbs ≤ n := Finset.le_sup (f := fun a => a.1.natAbs) ha
      change 0 < w.1 + a.1
      rw [hw]
      dsimp [k]
      omega

theorem all_basis_mem (I : LieIdeal K ZeroConstant) {a : Degree}
    (ha : a ≠ 0) (hmem : lieBasis a ha ∈ I) (b : Degree) (hb : b ≠ 0) :
    lieBasis b hb ∈ I := by
  obtain ⟨v, hv, h⟩ := exists_direction {a, b}
  have hva := h a (by simp) ha
  have hvb := h b (by simp) hb
  have hav : determinant a v ≠ 0 := by
    rw [determinant_swap v a]
    exact neg_ne_zero.mpr hva
  exact basis_mem_of_nonparallel I hv hb hvb
    (basis_mem_of_nonparallel I ha hv hav hmem)

noncomputable def extendedBasis (a : Degree) : ZeroConstant :=
  if h : a ≠ 0 then lieBasis a h else 0

theorem support_ne_zero (x : ZeroConstant) {a : Degree} (ha : a ∈ x.val.support) : a ≠ 0 := by
  rintro rfl
  have hx : x.val 0 = 0 := x.property
  exact (Finsupp.mem_support_iff.mp ha) hx

theorem basis_expansion (x : ZeroConstant) :
    ∑ a ∈ x.val.support, x.val a • extendedBasis a = x := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  have h : ∀ a ∈ x.val.support, ((x.val a • extendedBasis a : ZeroConstant) : Torus) =
      Finsupp.single a (x.val a) := by
    intro a ha
    rw [extendedBasis, dif_pos (support_ne_zero x ha), single_eq_smul_basis]
    rfl
  rw [Finset.sum_congr rfl h]
  exact Finsupp.sum_single x.val

theorem ideal_eq_top_of_basis (I : LieIdeal K ZeroConstant) {a : Degree}
    (ha : a ≠ 0) (hmem : lieBasis a ha ∈ I) : I = ⊤ := by
  apply top_unique
  intro x _
  rw [← basis_expansion x]
  apply I.sum_mem
  intro b hb
  have h := support_ne_zero x hb
  rw [extendedBasis, dif_pos h]
  exact I.smul_mem _ (all_basis_mem I ha hmem b h)

theorem exists_separating_direction (S : Finset Degree) :
    ∃ v : Degree, v ≠ 0 ∧
      (∀ a ∈ S, a ≠ 0 → determinant v a ≠ 0) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a ≠ -b → |determinant v a| ≠ |determinant v b| := by
  let pairs := S ×ˢ S
  let sums := pairs.image fun p => p.1 + p.2
  let diffs := pairs.image fun p => p.1 - p.2
  obtain ⟨v, hv, h⟩ := exists_direction (S ∪ sums ∪ diffs)
  refine ⟨v, hv, fun a ha => h a (by simp [ha]), ?_⟩
  intro a ha b hb hab hneg heq
  have smem : a + b ∈ sums := Finset.mem_image.mpr
    ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  have dmem : a - b ∈ diffs := Finset.mem_image.mpr
    ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  have hsum : a + b ≠ 0 := fun hzero => hneg (eq_neg_of_add_eq_zero_left hzero)
  have hdiff : a - b ≠ 0 := fun hzero => hab (sub_eq_zero.mp hzero)
  have hs := h (a + b) (by simp [smem]) hsum
  have hd := h (a - b) (by simp [dmem]) hdiff
  rw [determinant_add_right] at hs
  have hsub : determinant v (a - b) = determinant v a - determinant v b := by
    simp [determinant]
    ring
  rw [hsub] at hd
  by_cases ha' : 0 ≤ determinant v a
  · rw [abs_of_nonneg ha'] at heq
    by_cases hb' : 0 ≤ determinant v b
    · rw [abs_of_nonneg hb'] at heq
      omega
    · rw [abs_of_neg (not_le.mp hb')] at heq
      omega
  · rw [abs_of_neg (not_le.mp ha')] at heq
    by_cases hb' : 0 ≤ determinant v b
    · rw [abs_of_nonneg hb'] at heq
      omega
    · rw [abs_of_neg (not_le.mp hb')] at heq
      omega

end MO334168
