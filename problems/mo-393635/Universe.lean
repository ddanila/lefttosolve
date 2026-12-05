import MO393635.Simplex

open CategoryTheory
open scoped BigOperators

namespace AlgebraicSimplex

universe v

noncomputable def lowerRing (m : ℕ) : CoordinateRing.{v} m ≃+* CoordinateRing.{0} m :=
  MvPolynomial.mapEquiv (Fin m) (ULift.ringEquiv.trans ULift.ringEquiv.symm)

@[simp] theorem lowerRing_barycentric (m : ℕ) (i : Fin (m + 1)) :
    lowerRing.{v} m (barycentric m i) = barycentric m i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [lowerRing, barycentric, map_sum]
  · simp [lowerRing, barycentric]

@[simp] theorem lowerRing_fiberCoordinate {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (i : Fin (n + 1)) :
    lowerRing.{v} m (fiberCoordinate f i) = fiberCoordinate f i := by
  simp only [fiberCoordinate, map_sum, apply_ite (lowerRing.{v} m), map_zero, lowerRing_barycentric]

theorem lowerRing_pullback {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (x : CoordinateRing.{v} n) :
    lowerRing m (pullback f x) = pullback f (lowerRing n x) := by
  have he : (lowerRing.{v} m).toRingHom.comp (pullback f) =
      (pullback f).comp (lowerRing.{v} n).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [pullback, lowerRing]
    · intro j
      change lowerRing.{v} m (pullback f (barycentric n j.succ)) =
        pullback f (lowerRing.{v} n (barycentric n j.succ))
      simp
  exact DFunLike.congr_fun he x

noncomputable def lowerBoundaryTuple (m n : ℕ) :
    BoundaryTuple.{v} m n ≃ BoundaryTuple.{0} m n where
  toFun a := ⟨fun i => lowerRing m (a.val i),
    by rw [← map_sum, a.property.1, map_one], by
      obtain ⟨i, hi⟩ := a.property.2
      exact ⟨i, by simp [hi]⟩⟩
  invFun a := ⟨fun i => (lowerRing m).symm (a.val i),
    by rw [← map_sum, a.property.1, map_one], by
      obtain ⟨i, hi⟩ := a.property.2
      exact ⟨i, by simp [hi]⟩⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    exact (lowerRing m).symm_apply_apply (a.val i)
  right_inv a := by
    apply Subtype.ext
    funext i
    exact (lowerRing m).apply_symm_apply (a.val i)

noncomputable def boundaryTupleULiftIso (n : ℕ) :
    tupleSimplicialSet.{v} n ≅ SSet.uliftFunctor.{v, 0}.obj (tupleSimplicialSet.{0} n) :=
  NatIso.ofComponents (fun m => ((lowerBoundaryTuple.{v} m.unop.len n).trans Equiv.ulift.symm).toIso)
    (by
      intro l m f
      ext : 2
      funext a
      apply ULift.ext
      apply Subtype.ext
      funext i
      exact lowerRing_pullback f.unop.toOrderHom (a.val i))

/-- Degreewise universe lifting changes only the type of the stored simplex. -/
def liftedElementsEquiv (S : SSet.{0}) :
    S.Elements ≌ (SSet.uliftFunctor.{v, 0}.obj S).Elements where
  functor :=
    { obj a := ⟨a.fst, ULift.up a.snd⟩
      map {a b} f := ⟨f.val, congrArg ULift.up f.property⟩ }
  inverse :=
    { obj a := ⟨a.fst, a.snd.down⟩
      map {a b} f := ⟨f.val, congrArg ULift.down f.property⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

local instance simplexIndexCategory (S : SSet.{v}) :
    Category (CostructuredArrow SSet.stdSimplex S) :=
  CategoryTheory.instCategoryCostructuredArrow_1 SSet.stdSimplex S

def liftedSimplexIndexEquiv (S : SSet.{0}) :
    CostructuredArrow SSet.stdSimplex.{0} S ≌
      CostructuredArrow SSet.stdSimplex.{v} (SSet.uliftFunctor.{v, 0}.obj S) :=
  (CategoryOfElements.costructuredArrowULiftYonedaEquivalence.{0} S).symm.trans
    ((liftedElementsEquiv.{v} S).op.trans
      (CategoryOfElements.costructuredArrowULiftYonedaEquivalence.{v}
        (SSet.uliftFunctor.{v, 0}.obj S)))

def liftedSimplexIndexProjIso (S : SSet.{0}) :
    (liftedSimplexIndexEquiv.{v} S).functor ⋙ CostructuredArrow.proj _ _ ≅
      CostructuredArrow.proj SSet.stdSimplex S :=
  Iso.refl _

noncomputable def liftedTopologicalSimplexIso :
    SimplexCategory.toTop.{0} ⋙ TopCat.uliftFunctor.{v, 0} ≅ SimplexCategory.toTop.{v} :=
  NatIso.ofComponents (fun _ =>
    TopCat.isoOfHomeo (Homeomorph.ulift.trans (Homeomorph.ulift.trans Homeomorph.ulift.symm)))
    (by intro l m f; rfl)

open CategoryTheory.Limits

noncomputable def liftedRealizationIso (S : SSet.{0}) :
    SSet.toTop.{v}.obj (SSet.uliftFunctor.{v, 0}.obj S) ≅
      TopCat.uliftFunctor.{v, 0}.obj (SSet.toTop.{0}.obj S) := by
  let T := SSet.uliftFunctor.{v, 0}.obj S
  let e := liftedSimplexIndexEquiv.{v} S
  let c₀ := (Functor.LeftExtension.mk SSet.toTop.{0} SSet.toTopSimplex.inv).coconeAt S
  let c₁ := (Functor.LeftExtension.mk SSet.toTop.{v} SSet.toTopSimplex.inv).coconeAt T
  have h₀ : IsColimit c₀ := Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension
    SSet.toTop.{0} SSet.toTopSimplex.inv S
  have h₁ : IsColimit c₁ := Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension
    SSet.toTop.{v} SSet.toTopSimplex.inv T
  let c := TopCat.uliftFunctor.{v, 0}.mapCocone c₀
  let d := c₁.whisker e.functor
  have α : (CostructuredArrow.proj SSet.stdSimplex S ⋙ SimplexCategory.toTop.{0}) ⋙
      TopCat.uliftFunctor.{v, 0} ≅
        e.functor ⋙ (CostructuredArrow.proj SSet.stdSimplex T ⋙ SimplexCategory.toTop.{v}) :=
    Functor.isoWhiskerLeft (CostructuredArrow.proj SSet.stdSimplex S) liftedTopologicalSimplexIso
  have hc : IsColimit c := isColimitOfPreserves TopCat.uliftFunctor.{v, 0} h₀
  have hd : IsColimit d := h₁.whiskerEquivalence e
  exact ((IsColimit.precomposeHomEquiv α d).symm hd).coconePointUniqueUpToIso hc

end AlgebraicSimplex
