import Mathlib

namespace Erdos99Local.Blocks
open Finset
noncomputable section

variable {m : ℕ} [NeZero (2*m)] {C : Type*}

/-- A color of minimum linear span occupies an entire interval. -/
theorem interval (color : (Fin (2*m)) → C)
    (nc : ∀ i j k l, i < j → j < k → k < l →
      color i = color k → color j = color l → color i = color j) :
    ∃ a b : (Fin (2*m)), a ≤ b ∧ ∀ i, color i = color a ↔ a ≤ i ∧ i ≤ b := by
  classical
  let S := fun i => univ.filter (fun j => color j = color i)
  have mem (i j) : j ∈ S i ↔ color j = color i := by simp [S]
  have ne (i) : (S i).Nonempty := ⟨i,(mem i i).mpr rfl⟩
  let lo := fun i => (S i).min' (ne i)
  let hi := fun i => (S i).max' (ne i)
  have low (i) : color (lo i) = color i := (mem _ _).mp (min'_mem _ _)
  have high (i) : color (hi i) = color i := (mem _ _).mp (max'_mem _ _)
  have bounds (i j) (h : color j = color i) : lo i ≤ j ∧ j ≤ hi i :=
    ⟨min'_le _ _ ((mem i j).mpr h),le_max' _ _ ((mem i j).mpr h)⟩
  obtain ⟨i,_,best⟩ := exists_min_image univ
    (fun j => (hi j).val - (lo j).val) univ_nonempty
  have ab := (bounds i i rfl).1.trans (bounds i i rfl).2
  refine ⟨lo i,hi i,ab,fun j => ?_⟩
  rw [low]
  refine ⟨bounds i j,fun h => ?_⟩
  by_contra bad
  have lj : lo i < j := h.1.lt_of_ne (fun e => bad (e ▸ low i))
  have jh : j < hi i := h.2.lt_of_ne (fun e => bad (e.symm ▸ high i))
  have inner (k) (hk : color k = color j) : lo i < k ∧ k < hi i := by
    have ne₁ : k ≠ lo i := fun e => bad (hk.symm.trans ((congrArg color e).trans (low i)))
    have ne₂ : k ≠ hi i := fun e => bad (hk.symm.trans ((congrArg color e).trans (high i)))
    have eq := (low i).trans (high i).symm
    constructor
    · by_contra! hle
      exact bad (hk.symm.trans ((nc k _ _ _ (hle.lt_of_ne ne₁) lj jh hk eq).trans (low i)))
    · by_contra! hle
      exact bad ((nc _ _ _ _ lj jh (hle.lt_of_ne ne₂.symm) eq hk.symm).symm.trans (low i))
  have l := (inner _ (low j)).1
  have r := (inner _ (high j)).2
  have := best j (mem_univ _)
  omega

/-- A balanced coloring of cyclically ordered half-turn vectors cannot
have two components unless some pair of colors interlaces. The signs
record the determinant of two weighted diameter vectors. -/
theorem one_color [DecidableEq C] (color : (Fin (2*m)) → C) (D : (Fin (2*m)) → (Fin (2*m)) → ℝ)
    (nc : ∀ i j k l, i < j → j < k → k < l →
      color i = color k → color j = color l → color i = color j)
    (not_single : ∀ i, ∃ j, color j = color i ∧ i ≠ j)
    (zero : ∀ i, D i i = 0)
    (pos : ∀ i j, i < j → j.val < i.val + m → 0 < D i j)
    (neg : ∀ i j, i < j → i.val + m < j.val → D i j < 0)
    (rev : ∀ i j, D i j = -D j i)
    (balance : ∀ a i, ∑ j, (if color j = color a then D i j else 0) = 0)
    (total : ∀ i, ∑ j, D i j = 0) :
    ∀ i j, color i = color j := by
  classical
  obtain ⟨a,b,ab,h⟩ := interval color nc
  have long : a.val + m ≤ b.val := by
    by_contra! short
    have hn (i) (hi : color i = color a) (ne : a ≠ i) : 0 < D a i := by
      obtain ⟨lo,up⟩ := (h i).mp hi
      exact pos a i (lo.lt_of_ne ne) (by omega)
    apply (balance a a).not_gt
    apply sum_pos'
    · intro i _
      split
      next hi =>
        by_cases e : a = i
        · rw [e,zero]
        exact (hn i hi e).le
      · exact le_rfl
    · obtain ⟨j,hj,ne⟩ := not_single a
      exact ⟨j,mem_univ _,by rw [if_pos hj]; exact hn j hj ne⟩
  have all (i) : color i = color a := by
    by_contra bad
    have below (j) (hj : color j ≠ color a) : D a j < 0 := by
      have outside := mt (h j).mpr hj
      by_cases lt : j < a
      · rw [rev]
        exact neg_neg_of_pos (pos j a lt (by omega))
      exact neg a j (by omega) (by omega)
    have sum : ∑ j, (D a j - (if color j = color a then D a j else 0)) = 0 := by
      rw [sum_sub_distrib,total,balance,sub_self]
    apply sum.not_lt
    apply sum_neg'
    · intro j _
      split
      · simp
      next hj => simpa using (below j hj).le
    · exact ⟨i,mem_univ _,by rw [if_neg bad,sub_zero]; exact below i bad⟩
  exact fun i j => (all i).trans (all j).symm

theorem balanced_vectors [DecidableEq C] (color : (Fin (2*m)) → C) (v : (Fin (2*m)) → ℂ)
    (nc : ∀ i j k l, i < j → j < k → k < l →
      color i = color k → color j = color l → color i = color j)
    (nz : ∀ i, v i ≠ 0)
    (pos : ∀ i j, i < j → j.val < i.val + m → 0 < (v i).re * (v j).im - (v i).im * (v j).re)
    (neg : ∀ i j, i < j → i.val + m < j.val → (v i).re * (v j).im - (v i).im * (v j).re < 0)
    (balance : ∀ a, ∑ j, (if color j = color a then v j else 0) = 0)
    (total : ∑ i, v i = 0) : ∀ i j, color i = color j := by
  let D := fun i j => (v i).re * (v j).im - (v i).im * (v j).re
  have linear (i) (u : (Fin (2*m)) → ℂ) (hu : ∑ j, u j = 0) :
      ∑ j, ((v i).re * (u j).im - (v i).im * (u j).re) = 0 := by
    rw [sum_sub_distrib,← mul_sum,← mul_sum,← Complex.im_sum,← Complex.re_sum,hu]
    simp
  refine one_color color D nc ?_ (fun i => by unfold D; ring) pos neg
    (fun i j => by unfold D; ring) ?_ (fun i => linear i v total)
  · intro i
    by_contra! h
    have eq := balance i
    rw [sum_eq_single_of_mem i (mem_univ _)] at eq
    · exact nz i (by simpa using eq)
    · intro j _ ne
      rw [if_neg (fun same => ne (h j same).symm)]
  · intro a i
    convert linear i _ (balance a) using 1
    apply sum_congr rfl
    intro j _
    unfold D
    split <;> simp

#print axioms balanced_vectors
end
end Erdos99Local.Blocks
