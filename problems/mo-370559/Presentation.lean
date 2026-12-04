import OMAStatements.S_mo_370559

namespace MO370559
noncomputable section

open OMA.S_mo_370559

universe u

abbrev Vertex := ULift.{u} Unit
abbrev Arrow := ULift.{u} Bool
abbrev Field2 := ULift.{u} (ZMod 2)
abbrev Field3 := ULift.{u} (ZMod 3)

abbrev onlyVertex : Vertex.{u} := ULift.up ()
abbrev leftLoop : Arrow.{u} := ULift.up false
abbrev rightLoop : Arrow.{u} := ULift.up true

def twoLoops : FiniteQuiver Vertex.{u} Arrow.{u} where
  source _ := onlyVertex.{u}
  target _ := onlyVertex.{u}

def loopRelations (i : Arrow.{u}) : Finsupp (List Arrow.{u}) ℤ :=
  Finsupp.single [leftLoop.{u}] 1 + Finsupp.single [rightLoop.{u}] (if i.down then 1 else -1)

theorem signedLoopRelations : IsPlusMinusOneRelations loopRelations.{u} := by
  intro i p
  by_cases h₀ : p = [leftLoop.{u}]
  · subst p
    simp [loopRelations]
  by_cases h₁ : p = [rightLoop.{u}]
  · subst p
    rcases i with ⟨i⟩
    cases i <;> simp [loopRelations]
  simp [loopRelations, Ne.symm h₀, Ne.symm h₁]

variable (k : Type u) [Field k]

abbrev Presented := QuiverAlgebra k twoLoops loopRelations

def presentationMap : FreeAlgebra k (Vertex.{u} ⊕ Arrow.{u}) →ₐ[k] Presented k :=
  (Ideal.Quotient.mkₐ k (relIdeal k twoLoops loopRelations).asIdeal).comp
    (Ideal.Quotient.mkₐ k (quiverRelIdeal k twoLoops).asIdeal)

theorem presentationMap_surjective : Function.Surjective (presentationMap k) := by
  exact (Ideal.Quotient.mk_surjective).comp (Ideal.Quotient.mk_surjective)

def loop (a : Arrow.{u}) : Presented k := presentationMap k (FreeAlgebra.ι k (Sum.inr a))

theorem presentationMap_vertex : presentationMap k (FreeAlgebra.ι k (Sum.inl onlyVertex.{u})) = 1 := by
  have h : FreeAlgebra.ι k (Sum.inl onlyVertex.{u}) - 1 ∈ (quiverRelIdeal k twoLoops).asIdeal := by
    apply TwoSidedIdeal.subset_span
    simp
  have hz := congrArg (Ideal.Quotient.mk (relIdeal k twoLoops loopRelations).asIdeal)
    (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  simpa [presentationMap, map_sub, sub_eq_zero] using hz

theorem presentationMap_relation (i : Arrow.{u}) :
    presentationMap k (pathCombination k (loopRelations i)) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply TwoSidedIdeal.subset_span
  exact ⟨_, TwoSidedIdeal.subset_span ⟨i, rfl⟩, rfl⟩

theorem pathCombination_loopRelations (i : Arrow.{u}) :
    pathCombination (V := Vertex.{u}) k (loopRelations i) =
      FreeAlgebra.ι k (Sum.inr leftLoop.{u}) +
        ((if i.down then 1 else -1 : ℤ) : k) • FreeAlgebra.ι k (Sum.inr rightLoop.{u}) := by
  unfold pathCombination loopRelations
  rw [Finsupp.sum_add_index' (fun _ => by simp)
    (fun _ a b => by rw [Int.cast_add, add_smul])]
  simp [Finsupp.sum_single_index]

theorem loop_sub : loop k leftLoop.{u} - loop k rightLoop.{u} = 0 := by
  have h := presentationMap_relation k leftLoop.{u}
  rw [pathCombination_loopRelations] at h
  simpa [loop, sub_eq_add_neg] using h

theorem loop_add : loop k leftLoop.{u} + loop k rightLoop.{u} = 0 := by
  have h := presentationMap_relation k rightLoop.{u}
  rw [pathCombination_loopRelations] at h
  simpa [loop] using h

theorem loop_central (a : Presented k) : loop k leftLoop.{u} * a = a * loop k leftLoop.{u} := by
  obtain ⟨x, rfl⟩ := presentationMap_surjective k a
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes]
    exact (Algebra.commutes c _).symm
  | grade1 g =>
    cases g with
    | inl v =>
      rcases v with ⟨⟨⟩⟩
      rw [presentationMap_vertex, mul_one, one_mul]
    | inr b =>
      change loop k leftLoop.{u} * loop k b = loop k b * loop k leftLoop.{u}
      rcases b with ⟨b⟩
      cases b
      · rfl
      · rw [← sub_eq_zero.mp (loop_sub k)]
  | mul x y hx hy =>
    rw [map_mul, ← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]
  | add x y hx hy =>
    rw [map_add, mul_add, add_mul, hx, hy]

variable {k} {D : Type u} [Ring D] [Algebra k D]

private def freeEval (x : D) : FreeAlgebra k (Vertex.{u} ⊕ Arrow.{u}) →ₐ[k] D :=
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

private theorem pathEval_mk (x : D) (a : FreeAlgebra k (Vertex.{u} ⊕ Arrow.{u})) :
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
    change freeEval x (pathCombination (V := Vertex.{u}) k (loopRelations i)) = 0
    rw [pathCombination_loopRelations]
    rcases i with ⟨i⟩
    cases i <;> simp [freeEval, hx])

theorem presentationEval_loop (x : D) (hx : x + x = 0) (b : Arrow.{u}) :
    presentationEval x hx (loop k b) = x := by
  change freeEval x (FreeAlgebra.ι k (Sum.inr b)) = x
  simp [freeEval]

theorem loops_zero_mod3 (b : Arrow.{u}) : loop Field3.{u} b = 0 := by
  have he := sub_eq_zero.mp (loop_sub Field3.{u})
  have hz : (2 : Field3.{u}) • loop Field3.{u} leftLoop.{u} = 0 := by
    rw [show (2 : Field3.{u}) = 1 + 1 by rfl, add_smul, one_smul]
    exact (congrArg (fun x => loop Field3.{u} leftLoop.{u} + x) he).trans (loop_add Field3.{u})
  have hn : (2 : Field3.{u}) ≠ 0 := fun h => (by decide : (2 : ZMod 3) ≠ 0) (congrArg ULift.down h)
  have hf : loop Field3.{u} leftLoop.{u} = 0 := by
    have hh := congrArg (fun z : Presented Field3.{u} => (2 : Field3.{u})⁻¹ • z) hz
    rwa [smul_smul, inv_mul_cancel₀ hn, one_smul, smul_zero] at hh
  rcases b with ⟨b⟩
  cases b
  · exact hf
  · exact he.symm.trans hf

def polynomialEval : Presented Field2.{u} →ₐ[Field2.{u}] Polynomial Field2.{u} :=
  presentationEval Polynomial.X (by
    rw [← two_mul, show (2 : Polynomial Field2.{u}) = 0 by exact_mod_cast (CharP.cast_eq_zero (Polynomial Field2.{u}) 2)]
    exact zero_mul _)

theorem mod3_algebraMap_surjective :
    Function.Surjective (algebraMap Field3.{u} (Presented Field3.{u})) := by
  intro a
  obtain ⟨x, rfl⟩ := presentationMap_surjective Field3.{u} a
  induction x using FreeAlgebra.induction with
  | grade0 c => exact ⟨c, (AlgHom.commutes _ c).symm⟩
  | grade1 g =>
    cases g with
    | inl v =>
      rcases v with ⟨⟨⟩⟩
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

def mod3_equiv : Field3.{u} ≃ₐ[Field3.{u}] Presented Field3.{u} :=
  AlgEquiv.ofBijective (Algebra.ofId _ _) ⟨
    Function.LeftInverse.injective (fun c =>
      (presentationEval (0 : Field3.{u}) (by simp)).commutes c),
    mod3_algebraMap_surjective⟩

theorem mod3_hereditary : IsLeftHereditary (Presented Field3.{u}) := by
  intro M
  let e := ModuleCat.restrictScalarsEquivalenceOfRingEquiv mod3_equiv.toRingEquiv
  have hp : Projective M := (e.map_projective_iff M).mp (by infer_instance)
  exact hasProjectiveDimensionLT_of_ge M 1 2 (by decide)

set_option maxHeartbeats 1500000 in
/-- The catalogue claim is false at the standard localization universes. -/
theorem registered_disproof : ¬ (type_of% @OMA.S_mo_370559.main.{u,u+1,u+1,u+1,u+1}) := by
  intro h
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (Presented Field3.{u}))
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (Presented Field2.{u}))
  have h3 := (h Vertex.{u} Arrow.{u} twoLoops Arrow.{u} loopRelations
    Field3.{u} Field2.{u} signedLoopRelations).mp
  have hfin : Module.Finite Field3.{u} (Presented Field3.{u}) :=
    Module.Finite.of_surjective (Algebra.linearMap _ _) mod3_algebraMap_surjective
  obtain ⟨B, _, _, hB, _, _, _, ⟨e⟩⟩ := h3
    ⟨Presented Field3.{u}, inferInstance, inferInstance, hfin, inferInstance,
      inferInstance, mod3_hereditary, ⟨CategoryTheory.Equivalence.refl⟩⟩
  have : Finite B := Module.finite_of_finite Field2.{u}
  let φ : Presented Field2.{u} →+* RatFunc Field2.{u} :=
    (algebraMap (Polynomial Field2.{u}) (RatFunc Field2.{u})).comp polynomialEval.{u}.toRingHom
  have he : φ (loop Field2.{u} leftLoop.{u}) =
      algebraMap (Polynomial Field2.{u}) (RatFunc Field2.{u}) Polynomial.X := by
    change algebraMap (Polynomial Field2.{u}) (RatFunc Field2.{u}) (polynomialEval.{u} (loop Field2.{u} leftLoop.{u})) = _
    rw [polynomialEval, presentationEval_loop]
  exact no_equivalence_of_field_image φ (loop Field2.{u} leftLoop.{u}) (loop_central _)
    (by simpa only [he] using fraction_X_powers_injective Field2.{u}) ⟨e.symm⟩

end
end MO370559
