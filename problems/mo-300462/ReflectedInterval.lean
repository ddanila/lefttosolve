import ReflectedDual
import IntervalClassification

namespace MO300462

section

variable (K : Type*) [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M]
variable [Module (OppositeAlgebra K) M] [IsScalarTower K (OppositeAlgebra K) M]

theorem interval_basis_arrow_pow (last : ℕ) (b : Module.Basis (Fin (last+1)) K M)
    (step : ∀ i : Fin (last+1),
      arrowEnd K (b i) = if h : i.val+1 < last+1 then b ⟨i.val+1, h⟩ else 0)
    (n : ℕ) (i : Fin (last+1)) :
    (arrowEnd K ^ n : Module.End K M) (b i) =
      if h : i.val+n < last+1 then b ⟨i.val+n, h⟩ else 0 := by
  induction n with
  | zero => simp [i.isLt]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    by_cases h : i.val+n < last+1
    · rw [dif_pos h, step]
      rfl
    · have h' : ¬ i.val+(n+1) < last+1 := by omega
      rw [dif_neg h, dif_neg h', map_zero]

theorem interval_basis_chain (last : ℕ) (start : Vertex) (b : Module.Basis (Fin (last+1)) K M)
    (grade : ∀ (i : Fin (last+1)) (j : Vertex),
      vertexEnd K j (b i) = if j.val = start.val+i.val then b i else 0)
    (step : ∀ i : Fin (last+1),
      arrowEnd K (b i) = if h : i.val+1 < last+1 then b ⟨i.val+1, h⟩ else 0) :
    ∃ v : M, vertexEnd K start v = v ∧
      (arrowEnd K ^ last : Module.End K M) v ≠ 0 ∧
      (arrowEnd K : Module.End K M) ^ (last+1) = 0 ∧
      Submodule.span K {x | ∃ n ≤ last, (arrowEnd K ^ n : Module.End K M) v = x} = ⊤ := by
  refine ⟨b 0, ?_, ?_, ?_, ?_⟩
  · rw [grade]; simp
  · rw [interval_basis_arrow_pow K last b step last 0]
    rw [dif_pos (by simp)]
    exact b.ne_zero _
  · apply b.ext
    intro i
    rw [interval_basis_arrow_pow K last b step, dif_neg (by omega), LinearMap.zero_apply]
  · apply eq_top_iff.mpr
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    refine ⟨i.val, Nat.le_of_lt_succ i.isLt, ?_⟩
    rw [interval_basis_arrow_pow K last b step]
    simp [i.isLt]

theorem reflected_interval_basis (last : ℕ) (start finish : Vertex)
    (hf : finish.val = start.val + last) (b : Module.Basis (Fin (last+1)) K M)
    (grade : ∀ (i : Fin (last+1)) (j : Vertex),
      vertexEnd K j (b i) = if j.val = start.val+i.val then b i else 0)
    (step : ∀ i : Fin (last+1),
      arrowEnd K (b i) = if h : i.val+1 < last+1 then b ⟨i.val+1, h⟩ else 0) :
    ∃ v : Module.Dual K M, vertexEnd K finish.rev v = v ∧
      (arrowEnd K ^ last : Module.End K (Module.Dual K M)) v ≠ 0 ∧
      (arrowEnd K : Module.End K (Module.Dual K M)) ^ (last+1) = 0 ∧
      Submodule.span K
        {x | ∃ n ≤ last, (arrowEnd K ^ n : Module.End K (Module.Dual K M)) v = x} = ⊤ := by
  let v := b.dualBasis (Fin.last last)
  have hp (n : ℕ) (hn : n ≤ last) :
      (arrowEnd K ^ n : Module.End K (Module.Dual K M)) v =
        b.dualBasis ⟨last-n, by omega⟩ := by
    apply b.ext
    intro i
    rw [reflectedDual_arrow_pow, interval_basis_arrow_pow K last b step n i]
    by_cases hi : i.val+n < last+1
    · rw [dif_pos hi]
      simp only [v, Module.Basis.dualBasis_apply_self]
      have hiff : (⟨i.val+n, hi⟩ : Fin (last+1)) = Fin.last last ↔
          i = (⟨last-n, by omega⟩ : Fin (last+1)) := by
        rw [← Fin.val_inj, ← Fin.val_inj]
        change i.val+n = last ↔ i.val = last-n
        omega
      simp only [hiff]
    · rw [dif_neg hi, map_zero, Module.Basis.dualBasis_apply_self, if_neg]
      intro he
      have hh := congrArg Fin.val he
      change i.val = last-n at hh
      omega
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · apply b.ext
    intro i
    rw [reflectedDual_vertex, Fin.rev_rev, grade]
    by_cases hi : i = Fin.last last
    · subst i
      rw [if_pos (show finish.val = start.val + (Fin.last last).val from hf)]
    · have hh : finish.val ≠ start.val+i.val := by
        intro he
        apply hi
        apply Fin.ext
        change i.val = last
        omega
      rw [if_neg hh, map_zero]
      simp [v, hi]
  · rw [hp last le_rfl]
    exact b.dualBasis.ne_zero _
  · apply b.dualBasis.ext
    intro i
    apply b.ext
    intro j
    rw [reflectedDual_arrow_pow, interval_basis_arrow_pow K last b step, dif_neg (by omega),
      map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  · apply eq_top_iff.mpr
    rw [← b.dualBasis.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    have hi : i.val ≤ last := Nat.le_of_lt_succ i.isLt
    refine ⟨last-i.val, by omega, ?_⟩
    rw [hp _ (by omega)]
    congr 1
    apply Fin.ext
    change last - (last-i.val) = i.val
    omega

end

end MO300462
