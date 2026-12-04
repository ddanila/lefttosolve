import SimpleResolution

namespace MO300462

open CategoryTheory CategoryTheory.Limits

universe u

variable (K : Type u) [Field K]

set_option maxHeartbeats 800000 in
private theorem mapped_ext_one_zero
    (F : ModuleCat.{u} (OppositeAlgebra K) ⥤ ModuleCat.{u} (CounterexampleAlgebra K))
    [F.IsEquivalence] [F.Additive] [F.PreservesProjectiveObjects] [F.PreservesHomology]
    (X Y : ModuleCat.{u} (OppositeAlgebra K)) [Simple X]
    (i j : Vertex)
    (hi : ∀ x : X, MulOpposite.op (vertexUnit K i) • x = x ∧
      MulOpposite.op (arrowSum K) • x = 0)
    (hj : ∀ y : Y, MulOpposite.op (vertexUnit K j) • y = y)
    (hle : j.val ≤ i.val) :
    IsZero (((Ext K (ModuleCat.{u} (CounterexampleAlgebra K)) 1).obj
      (.op (F.obj X))).obj (F.obj Y)) := by
  obtain hX | ⟨k, hk, P, hP⟩ := simple_resolution_start K X i hi
  · let : Projective (F.obj X) := Functor.PreservesProjectiveObjects.projective_obj hX
    exact isZero_Ext_succ_of_projective (F.obj X) (F.obj Y) 0
  · let Q := F.mapProjectiveResolution P
    refine IsZero.of_iso ?_ (Q.isoExt 1 (F.obj Y))
    rw [← HomologicalComplex.exactAt_iff_isZero_homology, HomologicalComplex.exactAt_iff]
    refine ShortComplex.exact_of_isZero_X₂ _ ?_
    rw [IsZero.iff_id_eq_zero]
    ext (f : F.obj (P.complex.X 1) ⟶ F.obj Y)
    change f = 0
    have hz : ∀ g : P.complex.X 1 ⟶ Y, g = 0 := by
      rw [hP]
      intro g
      apply ModuleCat.hom_injective
      exact vertexProjective_hom_eq_zero K (fun he => by
        have := congrArg Fin.val he
        omega) hj g.hom
    rw [← F.map_preimage f, hz (F.preimage f), F.map_zero]

open OMA.S_mo_300462

set_option maxHeartbeats 800000 in
theorem counterexample_acyclic_ext_quiver :
    IsAcyclicExtQuiver (k := K) (A := CounterexampleAlgebra K) := by
  classical
  intro n hn S hS hExt
  let E := ModuleCat.restrictScalarsEquivalenceOfRingEquiv (reflectionEquiv K).symm.toRingEquiv
  let F := E.inverse
  let T (a : Fin n) := E.functor.obj (S a)
  have simpleT (a : Fin n) : Simple (T a) := by
    let : Simple (S a) := hS a
    exact simple_obj E.functor (S a)
  have supports (a : Fin n) : ∃ i : Vertex, ∀ x : T a,
      MulOpposite.op (vertexUnit K i) • x = x ∧ MulOpposite.op (arrowSum K) • x = 0 := by
    let : Simple (T a) := simpleT a
    let : Module K (T a) := Module.compHom (T a) (algebraMap K (OppositeAlgebra K))
    let : IsScalarTower K (OppositeAlgebra K) (T a) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    exact simple_right_vertex_support K (T a)
  choose rank hrank using supports
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun a => (rank a).val) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let b : Fin n := ⟨(a.val + 1) % n, Nat.mod_lt _ hn⟩
  apply hExt a
  let : Simple (T a) := simpleT a
  have hz := mapped_ext_one_zero K F (T a) (T b) (rank a) (rank b)
    (hrank a) (fun x => (hrank b x).1) (ha b (Finset.mem_univ _))
  let aIso : S a ≅ F.obj (T a) := E.unitIso.app (S a)
  let bIso : S b ≅ F.obj (T b) := E.unitIso.app (S b)
  let extFunctor := Ext K (ModuleCat.{u} (CounterexampleAlgebra K)) 1
  exact hz.of_iso (((extFunctor.mapIso aIso.op.symm).app (S b)) ≪≫
    ((extFunctor.obj (.op (F.obj (T a)))).mapIso bIso))

end MO300462
