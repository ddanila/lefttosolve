import OMAStatements.S_mo_370559

namespace MO370559
noncomputable section

open OMA.S_mo_370559

def twoLoops : FiniteQuiver Unit Bool where
  source _ := ()
  target _ := ()

def loopRelations (i : Bool) : Finsupp (List Bool) ℤ :=
  Finsupp.single [false] 1 + Finsupp.single [true] (if i then 1 else -1)

theorem signedLoopRelations : IsPlusMinusOneRelations loopRelations := by
  intro i p
  by_cases h₀ : p = [false]
  · subst p
    simp [loopRelations]
  by_cases h₁ : p = [true]
  · subst p
    cases i <;> simp [loopRelations]
  simp [loopRelations, Ne.symm h₀, Ne.symm h₁]

variable (k : Type) [Field k]

abbrev Presented := QuiverAlgebra k twoLoops loopRelations

def presentationMap : FreeAlgebra k (Unit ⊕ Bool) →ₐ[k] Presented k :=
  (Ideal.Quotient.mkₐ k (relIdeal k twoLoops loopRelations).asIdeal).comp
    (Ideal.Quotient.mkₐ k (quiverRelIdeal k twoLoops).asIdeal)

theorem presentationMap_surjective : Function.Surjective (presentationMap k) := by
  exact (Ideal.Quotient.mk_surjective).comp (Ideal.Quotient.mk_surjective)

def loop (a : Bool) : Presented k := presentationMap k (FreeAlgebra.ι k (Sum.inr a))

theorem presentationMap_vertex : presentationMap k (FreeAlgebra.ι k (Sum.inl ())) = 1 := by
  have h : FreeAlgebra.ι k (Sum.inl ()) - 1 ∈ (quiverRelIdeal k twoLoops).asIdeal := by
    apply TwoSidedIdeal.subset_span
    simp
  have hz := congrArg (Ideal.Quotient.mk (relIdeal k twoLoops loopRelations).asIdeal)
    (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  simpa [presentationMap, map_sub, sub_eq_zero] using hz

theorem presentationMap_relation (i : Bool) :
    presentationMap k (pathCombination k (loopRelations i)) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply TwoSidedIdeal.subset_span
  exact ⟨_, TwoSidedIdeal.subset_span ⟨i, rfl⟩, rfl⟩

theorem pathCombination_loopRelations (i : Bool) :
    pathCombination (V := Unit) k (loopRelations i) =
      FreeAlgebra.ι k (Sum.inr false) +
        ((if i then 1 else -1 : ℤ) : k) • FreeAlgebra.ι k (Sum.inr true) := by
  unfold pathCombination loopRelations
  rw [Finsupp.sum_add_index' (fun _ => by simp)
    (fun _ a b => by rw [Int.cast_add, add_smul])]
  simp [Finsupp.sum_single_index]

theorem loop_sub : loop k false - loop k true = 0 := by
  have h := presentationMap_relation k false
  rw [pathCombination_loopRelations] at h
  simpa [loop, sub_eq_add_neg] using h

theorem loop_add : loop k false + loop k true = 0 := by
  have h := presentationMap_relation k true
  rw [pathCombination_loopRelations] at h
  simpa [loop] using h

theorem loop_central (a : Presented k) : loop k false * a = a * loop k false := by
  obtain ⟨x, rfl⟩ := presentationMap_surjective k a
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes]
    exact (Algebra.commutes c _).symm
  | grade1 g =>
    cases g with
    | inl v =>
      cases v
      rw [presentationMap_vertex, mul_one, one_mul]
    | inr b =>
      change loop k false * loop k b = loop k b * loop k false
      cases b
      · rfl
      · rw [← sub_eq_zero.mp (loop_sub k)]
  | mul x y hx hy =>
    rw [map_mul, ← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]
  | add x y hx hy =>
    rw [map_add, mul_add, add_mul, hx, hy]

variable {k} {D : Type} [Ring D] [Algebra k D]

private def freeEval (x : D) : FreeAlgebra k (Unit ⊕ Bool) →ₐ[k] D :=
  FreeAlgebra.lift k (Sum.elim (fun _ => 1) (fun _ => x))

private def pathEval (x : D) : PathAlgebra k twoLoops →ₐ[k] D :=
  Ideal.Quotient.liftₐ _ (freeEval x) (by
    intro a ha
    apply (TwoSidedIdeal.mem_ker _).mp
    apply (TwoSidedIdeal.span_le.mpr ?_) ha
    intro y hy
    apply (TwoSidedIdeal.mem_ker _).mpr
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range, Set.mem_ofPred_eq] at hy
    rcases hy with ((rfl | ⟨v, rfl⟩) | ⟨v, w, hvw, rfl⟩) | ⟨b, rfl⟩
    · simp [freeEval]
    · simp [freeEval]
    · exact (hvw (Subsingleton.elim _ _)).elim
    · simp [freeEval])

private theorem pathEval_mk (x : D) (a : FreeAlgebra k (Unit ⊕ Bool)) :
    pathEval x (Ideal.Quotient.mk (quiverRelIdeal k twoLoops).asIdeal a) = freeEval x a := by
  rfl

/-- Evaluate both arrows at the same element, provided their sum vanishes. -/
def presentationEval (x : D) (hx : x + x = 0) : Presented k →ₐ[k] D :=
  Ideal.Quotient.liftₐ _ (pathEval x) (by
    intro a ha
    apply (TwoSidedIdeal.mem_ker _).mp
    apply (TwoSidedIdeal.span_le.mpr ?_) ha
    rintro _ ⟨y, hy, rfl⟩
    apply (TwoSidedIdeal.mem_ker (pathEval x)).mpr
    rw [pathEval_mk]
    apply (TwoSidedIdeal.mem_ker _).mp
    apply (TwoSidedIdeal.span_le.mpr ?_) hy
    rintro _ ⟨i, rfl⟩
    apply (TwoSidedIdeal.mem_ker (freeEval x)).mpr
    change freeEval x (pathCombination (V := Unit) k (loopRelations i)) = 0
    rw [pathCombination_loopRelations]
    cases i <;> simp [freeEval, hx])

theorem presentationEval_loop (x : D) (hx : x + x = 0) (b : Bool) :
    presentationEval x hx (loop k b) = x := by
  change freeEval x (FreeAlgebra.ι k (Sum.inr b)) = x
  simp [freeEval]

theorem loops_zero_mod3 (b : Bool) : loop (ZMod 3) b = 0 := by
  have he := sub_eq_zero.mp (loop_sub (ZMod 3))
  have hz : (2 : ZMod 3) • loop (ZMod 3) false = 0 := by
    rw [show (2 : ZMod 3) = 1 + 1 by norm_num, add_smul, one_smul]
    exact (congrArg (fun x => loop (ZMod 3) false + x) he).trans (loop_add (ZMod 3))
  have hn : (2 : ZMod 3) ≠ 0 := by decide
  have hf := (smul_eq_zero.mp hz).resolve_left hn
  cases b
  · exact hf
  · exact he.symm.trans hf

def polynomialEval : Presented (ZMod 2) →ₐ[ZMod 2] Polynomial (ZMod 2) :=
  presentationEval Polynomial.X (by
    rw [← two_mul, show (2 : Polynomial (ZMod 2)) = 0 by exact_mod_cast (CharP.cast_eq_zero (Polynomial (ZMod 2)) 2)]
    exact zero_mul _)

theorem mod3_algebraMap_surjective :
    Function.Surjective (algebraMap (ZMod 3) (Presented (ZMod 3))) := by
  intro a
  obtain ⟨x, rfl⟩ := presentationMap_surjective (ZMod 3) a
  induction x using FreeAlgebra.induction with
  | grade0 c => exact ⟨c, (AlgHom.commutes _ c).symm⟩
  | grade1 g =>
    cases g with
    | inl v =>
      cases v
      exact ⟨1, (map_one _).trans (presentationMap_vertex _).symm⟩
    | inr b => exact ⟨0, (map_zero _).trans (loops_zero_mod3 b).symm⟩
  | mul x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a * b, by rw [map_mul, ha, hb, map_mul]⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩

def mod3_equiv : ZMod 3 ≃ₐ[ZMod 3] Presented (ZMod 3) :=
  AlgEquiv.ofBijective (Algebra.ofId _ _) ⟨
    Function.LeftInverse.injective (fun c =>
      (presentationEval (0 : ZMod 3) (by simp)).commutes c),
    mod3_algebraMap_surjective⟩

theorem mod3_hereditary : IsLeftHereditary (Presented (ZMod 3)) := by
  intro M
  let e := ModuleCat.restrictScalarsEquivalenceOfRingEquiv mod3_equiv.toRingEquiv
  have hp : Projective M := (e.map_projective_iff M).mp (by infer_instance)
  exact hasProjectiveDimensionLT_of_ge M 1 2 (by decide)

end
end MO370559
