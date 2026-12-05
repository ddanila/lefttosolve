import «problems».«mo-314570».TransportShift

namespace MO314570

open CategoryTheory CategoryTheory.Limits Abelian
open scoped ZeroObject

universe u

variable (R : Type u) [Ring R]
variable [HasDerivedCategory (ModuleCat.{u} R)]

local notation "Dᵣ" => DerivedCategory (ModuleCat R)

noncomputable abbrev regularStalk (n : ℤ) : Dᵣ :=
  (DerivedCategory.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)

/-- Positive Ext from the regular module vanishes by projectivity,
and negative Ext between stalks vanishes by orthogonality. -/
theorem regularStalk_hom_eq_zero {n m : ℤ} (h : n ≠ m)
    (f : regularStalk R n ⟶ regularStalk R m) : f = 0 := by
  let P := ModuleCat.of R R
  rcases lt_or_gt_of_ne h with h | h
  · exact stalkHom_eq_zero_of_lt P P h f
  · let e := stalkHomAddEquivExt P P n m ((n - m - 1).toNat + 1) (by omega)
    apply e.injective
    rw [map_zero]
    exact Ext.eq_zero_of_projective (e f)

/-- The shift by `j` places the regular module in cohomological degree `-j`. -/
noncomputable def regularStalkShiftIso (j : ℤ) :
    (regularStalk R 0)⟦j⟧ ≅ regularStalk R (-j) :=
  ((DerivedCategory.singleFunctors (ModuleCat.{u} R)).shiftIso j (-j) 0 (by omega)).app
    (ModuleCat.of R R)

theorem regularStalk_shift_hom_eq_zero (j : ℤ) (hj : j ≠ 0)
    (f : regularStalk R 0 ⟶ (regularStalk R 0)⟦j⟧) : f = 0 := by
  let e := regularStalkShiftIso R j
  apply (cancel_mono e.hom).mp
  rw [Limits.zero_comp]
  exact regularStalk_hom_eq_zero R (by omega) (f ≫ e.hom)

/-- A nonzero cohomology class gives a map from the regular stalk in
that degree. Lift the regular module's map to the cycles first. -/
theorem regularStalk_detects_cohomology (K : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ)
    (hK : ¬IsZero (K.homology n)) :
    ∃ f : regularStalk R n ⟶ DerivedCategory.Q.obj K, f ≠ 0 := by
  let C := ModuleCat.{u} R
  let P := ModuleCat.of R R
  let c := ComplexShape.up ℤ
  let L := (HomologicalComplex.single C c n).obj P
  have hn : ∃ x : K.homology n, x ≠ 0 := by
    by_contra! h
    apply hK
    apply (IsZero.iff_id_eq_zero _).mpr
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact h
  obtain ⟨x, hx⟩ := hn
  let f : P ⟶ K.homology n := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x)
  have hf : f ≠ 0 := by
    intro hz
    apply hx
    have hh := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hz) (1 : R)
    change LinearMap.toSpanSingleton R (K.homology n) x 1 = (0 : R →ₗ[R] K.homology n) 1 at hh
    simpa using hh
  let a : P ⟶ K.cycles n := Projective.factorThru f (K.homologyπ n)
  have ha : a ≫ K.homologyπ n = f := Projective.factorThru_comp _ _
  let g : L ⟶ K := HomologicalComplex.mkHomFromSingle (a ≫ K.iCycles n)
    (fun m _ => by rw [Category.assoc, K.iCycles_d, Limits.comp_zero])
  let eC : L.cycles n ≅ P := HomologicalComplex.singleObjCyclesSelfIso c n P
  let eH : L.homology n ≅ P := HomologicalComplex.singleObjHomologySelfIso c n P
  let eX : L.X n ≅ P := HomologicalComplex.singleObjXSelf c n P
  have hiC : eC.inv ≫ L.iCycles n = eX.inv :=
    HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles c n P
  have hg : g.f n = eX.hom ≫ a ≫ K.iCycles n :=
    HomologicalComplex.mkHomFromSingle_f _ _
  have hc : eC.inv ≫ HomologicalComplex.cyclesMap g n = a := by
    apply (cancel_mono (K.iCycles n)).mp
    rw [Category.assoc, HomologicalComplex.cyclesMap_i, hg, ← Category.assoc, hiC,
      Iso.inv_hom_id_assoc]
  have hπ : eC.inv ≫ L.homologyπ n = eH.inv :=
    HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ c n P
  have hnatπ : L.homologyπ n ≫ HomologicalComplex.homologyMap g n =
      HomologicalComplex.cyclesMap g n ≫ K.homologyπ n :=
    HomologicalComplex.homologyπ_naturality g n
  have hh : eH.inv ≫ HomologicalComplex.homologyMap g n = f := by
    rw [← hπ, Category.assoc, hnatπ, ← Category.assoc, hc, ha]
  refine ⟨DerivedCategory.Q.map g, fun hz => hf ?_⟩
  let H := DerivedCategory.homologyFunctor C n
  let eL : H.obj (DerivedCategory.Q.obj L) ≅ L.homology n :=
    (DerivedCategory.homologyFunctorFactors C n).app L
  let eK : H.obj (DerivedCategory.Q.obj K) ≅ K.homology n :=
    (DerivedCategory.homologyFunctorFactors C n).app K
  have hnat : H.map (DerivedCategory.Q.map g) ≫ eK.hom =
      eL.hom ≫ HomologicalComplex.homologyMap g n :=
    DerivedCategory.homologyFunctorFactors_hom_naturality g n
  have hzero : HomologicalComplex.homologyMap g n = 0 := by
    apply (cancel_epi eL.hom).mp
    have hm : H.map (DerivedCategory.Q.map g) = 0 :=
      (congrArg (fun t : DerivedCategory.Q.obj L ⟶ DerivedCategory.Q.obj K => H.map t) hz).trans
        (H.map_zero _ _)
    rw [Limits.comp_zero, ← hnat, hm, Limits.zero_comp]
  rw [← hh, hzero, Limits.comp_zero]

/-- The descended homology functors jointly detect zero objects. -/
theorem moduleDerived_isZero_of_homology (X : Dᵣ)
    (hX : ∀ n : ℤ, IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj X)) :
    IsZero X := by
  let C := ModuleCat.{u} R
  let Q : CochainComplex C ℤ ⥤ Dᵣ := DerivedCategory.Q
  let K := Q.objPreimage X
  let e := Q.objObjPreimageIso X
  let Z : CochainComplex C ℤ := 0
  have hz : IsZero Z := isZero_zero _
  have hq : QuasiIso (0 : Z ⟶ K) := by
    apply (quasiIso_iff _).mpr
    intro n
    let H := DerivedCategory.homologyFunctor C n
    let eK : H.obj (Q.obj K) ≅ K.homology n := (DerivedCategory.homologyFunctorFactors C n).app K
    have hk : IsZero (K.homology n) := (hX n).of_iso (eK.symm ≪≫ H.mapIso e)
    have hZ : Z.ExactAt n := (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
      ((HomologicalComplex.homologyFunctor C (.up ℤ) n).map_isZero hz)
    exact (quasiIsoAt_iff_exactAt _ _ hZ).mpr
      ((HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr hk)
  have hi : IsIso (Q.map (0 : Z ⟶ K)) := (DerivedCategory.isIso_Q_map_iff_quasiIso C _).mpr hq
  exact (Q.map_isZero hz).of_iso (e.symm ≪≫ (asIso (Q.map (0 : Z ⟶ K))).symm)

/-- An indecomposable module stays indecomposable as a stalk. A
decomposition of the stalk splits its only nonzero cohomology. -/
theorem moduleStalk_indecomposable (M : ModuleCat.{u} R) (hM : Indecomposable M) (n : ℤ) :
    Indecomposable ((DerivedCategory.singleFunctor (ModuleCat.{u} R) n).obj M) := by
  let C := ModuleCat.{u} R
  let c := ComplexShape.up ℤ
  let L := (HomologicalComplex.single C c n).obj M
  let Q : CochainComplex C ℤ ⥤ Dᵣ := DerivedCategory.Q
  let H (j : ℤ) := DerivedCategory.homologyFunctor C j
  let eL (j : ℤ) : (H j).obj (Q.obj L) ≅ L.homology j :=
    (DerivedCategory.homologyFunctorFactors C j).app L
  let eM := eL n ≪≫ HomologicalComplex.singleObjHomologySelfIso c n M
  change Indecomposable (Q.obj L)
  refine ⟨fun hz => hM.1 (((H n).map_isZero hz).of_iso eM.symm), ?_⟩
  intro A B e
  let h (j : ℤ) : (H j).obj (Q.obj L) ≅ (H j).obj A ⊞ (H j).obj B := by
    letI : (H j).Additive := inferInstanceAs (DerivedCategory.homologyFunctor C j).Additive
    letI := preservesBinaryBiproducts_of_preservesBiproducts (H j)
    exact (H j).mapIso e ≪≫ (H j).mapBiprod A B
  have hOff (j : ℤ) (hj : j ≠ n) : IsZero ((H j).obj A) ∧ IsZero ((H j).obj B) := by
    have hz : IsZero (L.homology j) :=
      (HomologicalComplex.exactAt_single_obj c n M j hj).isZero_homology
    exact (biprod_isZero_iff _ _).mp (hz.of_iso ((h j).symm ≪≫ eL j))
  rcases hM.2 _ _ (eM.symm ≪≫ h n) with hA | hB
  · apply Or.inl
    apply moduleDerived_isZero_of_homology R
    intro j
    by_cases hj : j = n
    · subst j; exact hA
    · exact (hOff j hj).1
  · apply Or.inr
    apply moduleDerived_isZero_of_homology R
    intro j
    by_cases hj : j = n
    · subst j; exact hB
    · exact (hOff j hj).2

/-- Every nonzero object in the unbounded derived category receives a
nonzero map from some regular stalk. -/
theorem regularStalk_detects (X : Dᵣ) (hX : ¬IsZero X) :
    ∃ (n : ℤ) (f : regularStalk R n ⟶ X), f ≠ 0 := by
  let C := ModuleCat.{u} R
  let Q : CochainComplex C ℤ ⥤ Dᵣ := DerivedCategory.Q
  let K := Q.objPreimage X
  let e := Q.objObjPreimageIso X
  have hn : ∃ n, ¬IsZero (K.homology n) := by
    by_contra! h
    apply hX
    apply moduleDerived_isZero_of_homology R
    intro n
    let H := DerivedCategory.homologyFunctor C n
    exact (h n).of_iso ((H.mapIso e).symm ≪≫ (DerivedCategory.homologyFunctorFactors C n).app K)
  obtain ⟨n, hn⟩ := hn
  obtain ⟨f, hf⟩ := regularStalk_detects_cohomology R K n hn
  exact ⟨n, f ≫ e.hom, fun hz => hf ((cancel_mono e.hom).mp
    (hz.trans (Limits.zero_comp (f := e.hom)).symm))⟩

section TransportedGenerator

variable (k : Type u) [Field k]
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k × OneArrow k))]

local notation "Dₐ" => DerivedCategory (ModuleCat (OneArrow k × OneArrow k))

/-- The regular module, viewed in the witness through an ordinary equivalence. -/
noncomputable def regularImage (E : Dᵣ ≌ Dₐ) : Dₐ :=
  E.functor.obj (regularStalk R 0)

noncomputable def regularImageShiftIso (E : Dᵣ ≌ Dₐ) (n : ℤ) :
    E.functor.obj ((regularStalk R 0)⟦n⟧) ≅
      (transportedShiftBy k E n).functor.obj (regularImage R k E) :=
  E.functor.mapIso ((shiftFunctor Dᵣ n).mapIso (E.unitIso.app (regularStalk R 0)))

/-- The image of the regular module is orthogonal to its nonzero transported shifts. -/
theorem regularImage_shift_hom_eq_zero (E : Dᵣ ≌ Dₐ) (n : ℤ) (hn : n ≠ 0)
    (f : regularImage R k E ⟶ (transportedShiftBy k E n).functor.obj (regularImage R k E)) :
    f = 0 := by
  let F := E.functor
  let e := regularImageShiftIso R k E n
  let g : F.obj (regularStalk R 0) ⟶ F.obj ((regularStalk R 0)⟦n⟧) := f ≫ e.inv
  have hg : g = 0 := by
    have hh := regularStalk_shift_hom_eq_zero R n hn (F.preimage g)
    exact (F.map_preimage g).symm.trans (hh ▸ F.map_zero _ _)
  apply (cancel_mono e.inv).mp
  rw [Limits.zero_comp]
  exact hg

/-- Some transported shift of the regular image maps nontrivially to
each nonzero object in the witness. -/
theorem regularImage_shift_detects (E : Dᵣ ≌ Dₐ) (X : Dₐ) (hX : ¬IsZero X) :
    ∃ (n : ℤ) (f : (transportedShiftBy k E n).functor.obj (regularImage R k E) ⟶ X), f ≠ 0 := by
  have h : ¬IsZero (E.inverse.obj X) := fun hz =>
    hX ((E.functor.map_isZero hz).of_iso (E.counitIso.app X).symm)
  obtain ⟨j, f, hf⟩ := regularStalk_detects R (E.inverse.obj X) h
  let e := regularImageShiftIso R k E (-j)
  have e' : (regularStalk R 0)⟦(-j : ℤ)⟧ ≅ regularStalk R j := by
    simpa only [neg_neg] using regularStalkShiftIso R (-j)
  let d := e.symm ≪≫ E.functor.mapIso e'
  refine ⟨-j, d.hom ≫ E.functor.map f ≫ (E.counitIso.app X).hom, fun h₀ => hf ?_⟩
  apply E.functor.zero_of_map_zero _
  apply (cancel_mono (E.counitIso.app X).hom).mp
  rw [Limits.zero_comp]
  apply (cancel_epi d.hom).mp
  rw [Limits.comp_zero]
  exact h₀

/-- The nonzero morphisms from some summand detect every nonzero
morphism out of a finite biproduct, even after an ordinary equivalence. -/
theorem exists_nonzero_from_shifted_summand {I : Type} [Fintype I] (L : I → Dₐ)
    {T X : Dₐ} (e : T ≅ ⨁ L) (S : Dₐ ≌ Dₐ)
    (f : S.functor.obj T ⟶ X) (hf : f ≠ 0) :
    ∃ i, S.functor.map (biproduct.ι L i ≫ e.inv) ≫ f ≠ 0 := by
  classical
  by_contra! h
  let F := S.functor
  let eX := S.counitIso.app X
  let g : T ⟶ S.inverse.obj X := F.preimage (f ≫ eX.inv)
  have hg : F.map g = f ≫ eX.inv := F.map_preimage _
  have hz : e.inv ≫ g = 0 := by
    apply biproduct.hom_ext'
    intro i
    rw [Limits.comp_zero, ← Category.assoc]
    apply F.zero_of_map_zero _
    rw [F.map_comp, hg, ← Category.assoc, h i, zero_comp]
  have hg₀ : g = 0 := by
    apply (cancel_epi e.inv).mp
    rw [Limits.comp_zero]
    exact hz
  apply hf
  apply (cancel_mono eX.inv).mp
  rw [Limits.zero_comp, ← hg, hg₀, F.map_zero]

/-- A finite standard-stalk decomposition of the regular image has
exactly two consecutive positions on each line. -/
theorem regularImage_support_of_decomposition
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]
    {I : Type} [Fintype I] (p : I → Bool × ℤ)
    (E : Dᵣ ≌ Dₐ)
    (e : regularImage R k E ≅ ⨁ (fun i => witnessLineObject k (p i).1 (p i).2)) :
    (∀ b z n, Nonempty ((transportedShiftBy k E n).functor.obj (witnessLineObject k b z) ≅
      witnessLineObject k b (z + 3 * n))) ∧
    ∃ a : Bool → ℤ, ∀ b, {z : ℤ | ∃ i, p i = (b, z)} = {a b, a b + 1} := by
  classical
  let T := regularImage R k E
  let L (i : I) := witnessLineObject k (p i).1 (p i).2
  obtain ⟨d, hd, ht⟩ := transportedShift_one_or_three k E
  have H (b : Bool) (z n : ℤ) : Nonempty
      ((transportedShiftBy k E n).functor.obj (witnessLineObject k b z) ≅
        witnessLineObject k b (z + d b * n)) := by
    simpa only [mul_comm] using transportedShiftBy_translation k E b (d b) (ht b) z n
  have hPair (b : Bool) : d b = 3 ∧ ∃ a : ℤ, {z : ℤ | ∃ i, p i = (b, z)} = {a, a + 1} := by
    refine generator_forces_three {z : ℤ | ∃ i, p i = (b, z)} (d b) (hd b) ?_ ?_
    · rintro a ⟨i, hi⟩ c ⟨j, hj⟩ n hn hac
      let S := transportedShiftBy k E n
      let F := S.functor
      obtain ⟨g, hg⟩ := (witnessLineObject_nonzeroHom_iff k b b a (c + d b * n)).mpr ⟨rfl, hac⟩
      obtain ⟨s⟩ := H b c n
      have ei : L i ≅ witnessLineObject k b a := eqToIso (congrArg (fun x : Bool × ℤ =>
        witnessLineObject k x.1 x.2) hi)
      have ej : L j ≅ witnessLineObject k b c := eqToIso (congrArg (fun x : Bool × ℤ =>
        witnessLineObject k x.1 x.2) hj)
      let s' := F.mapIso ej ≪≫ s
      let g' : L i ⟶ F.obj (L j) := ei.hom ≫ g ≫ s'.inv
      have hg' : g' ≠ 0 := by
        intro hz
        apply hg
        apply (cancel_mono s'.inv).mp
        rw [Limits.zero_comp]
        apply (cancel_epi ei.hom).mp
        rw [Limits.comp_zero]
        exact hz
      let l : T ⟶ L i := e.hom ≫ biproduct.π L i
      let r : L j ⟶ T := biproduct.ι L j ≫ e.inv
      have hl : Epi l := inferInstanceAs (Epi (e.hom ≫ biproduct.π L i))
      have hr : Mono r := inferInstanceAs (Mono (biproduct.ι L j ≫ e.inv))
      have hr' : Mono (F.map r) := inferInstance
      have hz := regularImage_shift_hom_eq_zero R k E n hn (l ≫ g' ≫ F.map r)
      apply hg'
      apply (cancel_mono (F.map r)).mp
      rw [Limits.zero_comp]
      apply (cancel_epi l).mp
      rw [Limits.comp_zero]
      exact hz
    · intro y
      obtain ⟨n, f, hf⟩ := regularImage_shift_detects R k E _ (witnessLineObject_indecomposable k b y).1
      let S := transportedShiftBy k E n
      obtain ⟨i, hi⟩ := exists_nonzero_from_shifted_summand k L e S f hf
      obtain ⟨s⟩ := H (p i).1 (p i).2 n
      have hg : s.inv ≫ S.functor.map (biproduct.ι L i ≫ e.inv) ≫ f ≠ 0 := by
        intro hz
        apply hi
        apply (cancel_epi s.inv).mp
        rw [Limits.comp_zero]
        exact hz
      have hp := (witnessLineObject_nonzeroHom_iff k (p i).1 b ((p i).2 + d (p i).1 * n) y).mp ⟨_, hg⟩
      exact ⟨(p i).2, ⟨i, Prod.ext hp.1 rfl⟩, n, by simpa only [LineHom, hp.1] using hp.2⟩
  refine ⟨fun b z n => by simpa only [(hPair b).1] using H b z n, ?_⟩
  choose a ha using fun b => (hPair b).2
  exact ⟨a, ha⟩

/-- A basic-module decomposition yields a finite decomposition of the
regular image with distinct standard line labels. -/
theorem regularImage_decomposition_of_basic
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]
    {I : Type} [Fintype I] (S : I → ModuleCat.{u} R)
    (hS : ∀ i, Indecomposable (S i))
    (hDistinct : ∀ i j, i ≠ j → IsEmpty (S i ≅ S j))
    (e : ModuleCat.of R R ≅ ∐ S) (E : Dᵣ ≌ Dₐ) :
    ∃ p : I → Bool × ℤ, Function.Injective p ∧
      Nonempty (regularImage R k E ≅ ⨁ (fun i => witnessLineObject k (p i).1 (p i).2)) := by
  classical
  let G := DerivedCategory.singleFunctor (ModuleCat.{u} R) 0 ⋙ E.functor
  have := preservesBinaryBiproducts_of_preservesBinaryProducts E.functor
  have : E.functor.Additive := Functor.additive_of_preservesBinaryBiproducts E.functor
  have : G.Additive := inferInstanceAs
    (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0 ⋙ E.functor).Additive
  have h (i : I) := witnessIndecomposable_isLineObject k (G.obj (S i))
    (equivalence_preservesIndecomposable E _ (moduleStalk_indecomposable R (S i) (hS i) 0))
  choose b z h using h
  let p (i : I) := (b i, z i)
  let W (a : Bool × ℤ) := witnessLineObject k a.1 a.2
  let t (i : I) : G.obj (S i) ≅ W (p i) := (h i).some
  refine ⟨p, ?_, ⟨G.mapIso (e ≪≫ (biproduct.isoCoproduct S).symm) ≪≫
    G.mapBiproduct S ≪≫ biproduct.mapIso t⟩⟩
  intro i j hij
  by_contra hn
  let e' := G.preimageIso (t i ≪≫ eqToIso (congrArg W hij) ≪≫ (t j).symm)
  exact (hDistinct i j hn).false e'

/-- The regular image has exactly two adjacent summands in each block. -/
theorem regularImage_four_summands
    [HasDerivedCategory (ModuleCat.{u} (OneArrow k))]
    {I : Type} [Fintype I] (S : I → ModuleCat.{u} R)
    (hS : ∀ i, Indecomposable (S i))
    (hDistinct : ∀ i j, i ≠ j → IsEmpty (S i ≅ S j))
    (e : ModuleCat.of R R ≅ ∐ S) (E : Dᵣ ≌ Dₐ) :
    ∃ a : Bool → ℤ, Nonempty (regularImage R k E ≅ ⨁
      (fun q : Bool × Bool => witnessLineObject k q.1
        (if q.2 then a q.1 + 1 else a q.1))) := by
  classical
  obtain ⟨p, hp, ⟨t⟩⟩ := regularImage_decomposition_of_basic R k S hS hDistinct e E
  obtain ⟨_, a, ha⟩ := regularImage_support_of_decomposition R k p E t
  let pos (q : Bool × Bool) : ℤ := if q.2 then a q.1 + 1 else a q.1
  have hit (q : Bool × Bool) : ∃ i, p i = (q.1, pos q) := by
    change pos q ∈ {z : ℤ | ∃ i, p i = (q.1, z)}
    rw [ha]
    cases h : q.2 <;> simp [pos, h]
  choose f hf using hit
  have hfBij : Function.Bijective f := by
    constructor
    · intro q r h
      have labels := (hf q).symm.trans ((congrArg p h).trans (hf r))
      have h₁ : q.1 = r.1 := congrArg (fun x : Bool × ℤ => x.1) labels
      have h₂ : pos q = pos r := congrArg Prod.snd labels
      apply Prod.ext h₁
      cases hq : q.2 <;> cases hr : r.2 <;> simp_all [pos]
    · intro i
      have h : (p i).2 ∈ {z : ℤ | ∃ j, p j = ((p i).1, z)} := ⟨i, Prod.eta _⟩
      rw [ha] at h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h
      · exact ⟨((p i).1, false), hp ((hf _).trans (Prod.ext rfl h.symm))⟩
      · exact ⟨((p i).1, true), hp ((hf _).trans (Prod.ext rfl h.symm))⟩
  let W (b : Bool × ℤ) := witnessLineObject k b.1 b.2
  let r := Equiv.ofBijective f hfBij
  exact ⟨a, ⟨t ≪≫ (biproduct.whiskerEquiv r
    (fun q => eqToIso (congrArg W (hf q)))).symm⟩⟩

end TransportedGenerator

end MO314570
