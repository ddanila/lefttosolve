import Mathlib

namespace MO314570

open CategoryTheory CategoryTheory.Limits

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Lift the two terms of a projective presentation of one cohomology
object to cycles and to the preceding term of the cochain complex. -/
theorem liftCohomologyPresentation (K : CochainComplex C ℤ) (n : ℤ)
    {P₀ P₁ : C} [Projective P₀] [Projective P₁]
    (i : P₁ ⟶ P₀) (p : P₀ ⟶ K.homology n) (h : i ≫ p = 0) :
    ∃ (a : P₀ ⟶ K.cycles n) (b : P₁ ⟶ K.X (n - 1)),
      a ≫ K.homologyπ n = p ∧ b ≫ K.toCycles (n - 1) n = i ≫ a := by
  let a := Projective.factorThru p (K.homologyπ n)
  have ha : a ≫ K.homologyπ n = p := Projective.factorThru_comp _ _
  let S := ShortComplex.mk (K.toCycles (n - 1) n) (K.homologyπ n)
    (K.toCycles_comp_homologyπ (n - 1) n)
  have hp : (ComplexShape.up ℤ).prev n = n - 1 := by simp
  have he : S.Exact :=
    S.exact_of_g_is_cokernel (K.homologyIsCokernel (n - 1) n hp)
  let d := kernel.lift S.g S.f S.zero
  have : Epi d := S.exact_iff_epi_kernel_lift.mp he
  have hi : (i ≫ a) ≫ S.g = 0 := by
    change (i ≫ a) ≫ K.homologyπ n = 0
    rw [Category.assoc, ha, h]
  let b := Projective.factorThru (kernel.lift S.g (i ≫ a) hi) d
  refine ⟨a, b, ha, ?_⟩
  change b ≫ S.f = i ≫ a
  calc
    b ≫ S.f = (b ≫ d) ≫ kernel.ι S.g := by
      rw [Category.assoc, show d ≫ kernel.ι S.g = S.f from kernel.lift_ι _ _ _]
    _ = i ≫ a := by
      rw [show b ≫ d = kernel.lift S.g (i ≫ a) hi from Projective.factorThru_comp _ _]
      exact kernel.lift_ι _ _ _

/-- The projective presentation of one cohomology object maps to the
original cochain complex. -/
theorem doublePresentationToComplex (K : CochainComplex C ℤ) (n : ℤ)
    {P₀ P₁ : C} [Projective P₀] [Projective P₁]
    (i : P₁ ⟶ P₀) (p : P₀ ⟶ K.homology n) (h : i ≫ p = 0)
    (hn : (ComplexShape.up ℤ).Rel (n - 1) n) :
    ∃ F : HomologicalComplex.double i hn ⟶ K,
      ∃ a : P₀ ⟶ K.cycles n,
        a ≫ K.homologyπ n = p ∧
        ∀ hne : n - 1 ≠ n,
          F.f n = (HomologicalComplex.doubleXIso₁ i hn hne).hom ≫ a ≫ K.iCycles n := by
  obtain ⟨a, b, ha, hb⟩ := liftCohomologyPresentation K n i p h
  have hne : n - 1 ≠ n := by omega
  have comm : b ≫ K.d (n - 1) n = i ≫ a ≫ K.iCycles n := by
    rw [← K.toCycles_i (n - 1) n, ← Category.assoc, hb, Category.assoc]
  let F := HomologicalComplex.mkHomFromDouble hn hne b (a ≫ K.iCycles n) comm
    (fun j _ => by rw [Category.assoc, K.iCycles_d, comp_zero])
  exact ⟨F, a, ha, fun _ => HomologicalComplex.mkHomFromDouble_f₁ _ _ _ _ _ _⟩

/-- The comparison from a two-term presentation induces the given
cokernel isomorphism in its final degree. -/
theorem doublePresentation_homologyMap_isIso (K : CochainComplex C ℤ) (n : ℤ)
    {P₀ P₁ : C} (i : P₁ ⟶ P₀) (p : P₀ ⟶ K.homology n) (h : i ≫ p = 0)
    (hp : IsColimit (CokernelCofork.ofπ p h)) (hn : (ComplexShape.up ℤ).Rel (n - 1) n)
    (hne : n - 1 ≠ n) (F : HomologicalComplex.double i hn ⟶ K)
    (a : P₀ ⟶ K.cycles n) (ha : a ≫ K.homologyπ n = p)
    (hF : F.f n = (HomologicalComplex.doubleXIso₁ i hn hne).hom ≫ a ≫ K.iCycles n) :
    IsIso (HomologicalComplex.homologyMap F n) := by
  let D := HomologicalComplex.double i hn
  let e₀ : D.X (n - 1) ≅ P₁ := HomologicalComplex.doubleXIso₀ i hn
  let e₁ : D.X n ≅ P₀ := HomologicalComplex.doubleXIso₁ i hn hne
  have hn' : (ComplexShape.up ℤ).next n = n + 1 := by simp
  have hz : D.d n (n + 1) = 0 :=
    HomologicalComplex.double_d_eq_zero₀ i hn n (n + 1) hne.symm
  let c := D.iCyclesIso n (n + 1) hn' hz
  let e : P₀ ≅ D.cycles n := e₁.symm ≪≫ c.symm
  have hi : e.hom ≫ D.iCycles n = e₁.inv := by
    change (e₁.inv ≫ c.inv) ≫ D.iCycles n = e₁.inv
    rw [Category.assoc, ← D.iCyclesIso_hom n (n + 1) hn' hz, c.inv_hom_id, Category.comp_id]
  have hd : e₀.inv ≫ D.toCycles (n - 1) n = i ≫ e.hom := by
    apply (cancel_mono (D.iCycles n)).mp
    rw [Category.assoc, D.toCycles_i, Category.assoc, hi]
    change e₀.inv ≫ (HomologicalComplex.double i hn).d (n - 1) n = _
    rw [HomologicalComplex.double_d i hn hne]
    change e₀.inv ≫ e₀.hom ≫ i ≫ e₁.inv = i ≫ e₁.inv
    simp
  have hprev : (ComplexShape.up ℤ).prev n = n - 1 := by simp
  have hcol := CokernelCofork.isColimitOfIsColimitOfIff
    (D.homologyIsCokernel (n - 1) n hprev) i e (fun {W} (m : D.cycles n ⟶ W) => by
      have hh : e₀.inv ≫ (D.toCycles (n - 1) n ≫ m) = i ≫ e.hom ≫ m := by
        rw [← Category.assoc, hd, Category.assoc]
      constructor
      · intro hzero
        rw [← hh, hzero, comp_zero]
      · intro hzero
        apply (cancel_epi e₀.inv).mp
        rw [hh, hzero, comp_zero])
  have hc : e.hom ≫ HomologicalComplex.cyclesMap F n = a := by
    apply (cancel_mono (K.iCycles n)).mp
    rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc, hi, hF]
    change e₁.inv ≫ e₁.hom ≫ a ≫ K.iCycles n = a ≫ K.iCycles n
    simp
  have hcomp : (e.hom ≫ D.homologyπ n) ≫ HomologicalComplex.homologyMap F n = p := by
    rw [Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc, hc, ha]
  let J := hcol.coconePointUniqueUpToIso hp
  have hJ : (e.hom ≫ D.homologyπ n) ≫ J.hom = p :=
    hcol.comp_coconePointUniqueUpToIso_hom hp WalkingParallelPair.one
  have hEq : HomologicalComplex.homologyMap F n = J.hom :=
    (cancel_epi (e.hom ≫ D.homologyπ n)).mp (hcomp.trans hJ.symm)
  rw [hEq]
  infer_instance

/-- A two-term presentation with monic differential is exact in every
degree except possibly the degree of its cokernel. -/
theorem doublePresentation_exactAt_off (n : ℤ) {P₀ P₁ : C} (i : P₁ ⟶ P₀) [Mono i]
    (hn : (ComplexShape.up ℤ).Rel (n - 1) n) (m : ℤ) (hm : m ≠ n) :
    (HomologicalComplex.double i hn).ExactAt m := by
  let D := HomologicalComplex.double i hn
  by_cases h : m = n - 1
  · subst m
    have hne : n - 1 ≠ n := by omega
    let S := D.sc' (n - 1 - 1) (n - 1) n
    apply (D.exactAt_iff' (n - 1 - 1) (n - 1) n (by simp) (by simp)).mpr
    have hf : S.f = 0 := HomologicalComplex.double_d_eq_zero₀ i hn _ _ (by omega)
    apply (S.exact_iff_mono hf).mpr
    change Mono ((HomologicalComplex.double i hn).d (n - 1) n)
    rw [HomologicalComplex.double_d i hn hne]
    infer_instance
  · exact HomologicalComplex.ExactAt.of_isZero
      (HomologicalComplex.isZero_double_X i hn m h hm)

/-- The projective presentation projects to the stalk of its cokernel
by a quasi-isomorphism. -/
theorem doublePresentation_toStalk (n : ℤ) {P₀ P₁ A : C}
    (i : P₁ ⟶ P₀) [Mono i] (p : P₀ ⟶ A) (h : i ≫ p = 0)
    (hp : IsColimit (CokernelCofork.ofπ p h))
    (hn : (ComplexShape.up ℤ).Rel (n - 1) n) :
    ∃ G : HomologicalComplex.double i hn ⟶
        (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj A,
      QuasiIso G := by
  let c := ComplexShape.up ℤ
  let D := HomologicalComplex.double i hn
  let U := (HomologicalComplex.single C c n).obj A
  have hne : n - 1 ≠ n := by omega
  let e₁ : D.X n ≅ P₀ := HomologicalComplex.doubleXIso₁ i hn hne
  let eC := HomologicalComplex.singleObjCyclesSelfIso c n A
  let eH := HomologicalComplex.singleObjHomologySelfIso c n A
  let φ : D.X n ⟶ A := e₁.hom ≫ p
  have hφ (j : ℤ) (hj : c.Rel j n) : D.d j n ≫ φ = 0 := by
    have hj' : j = n - 1 := by
      change j + 1 = n at hj
      omega
    subst j
    change (HomologicalComplex.double i hn).d (n - 1) n ≫ φ = 0
    rw [HomologicalComplex.double_d i hn hne]
    simpa [φ, e₁] using h
  let G := HomologicalComplex.mkHomToSingle φ hφ
  refine ⟨G, (quasiIso_iff G).mpr ?_⟩
  intro m
  by_cases hm : m = n
  · subst m
    apply (quasiIsoAt_iff_isIso_homologyMap G n).mpr
    have hcomp : i ≫ p ≫ eH.inv = 0 := by rw [← Category.assoc, h, Limits.zero_comp]
    have hcol : IsColimit (CokernelCofork.ofπ (p ≫ eH.inv) hcomp) :=
      IsCokernel.cokernelIso i _ hp eH.symm rfl
    have ha : (p ≫ eC.inv) ≫ U.homologyπ n = p ≫ eH.inv := by
      rw [Category.assoc, ← HomologicalComplex.singleObjHomologySelfIso_hom_singleObjHomologySelfIso_inv]
      change p ≫ eC.inv ≫ eC.hom ≫ eH.inv = _
      simp
    apply doublePresentation_homologyMap_isIso U n i (p ≫ eH.inv) hcomp hcol hn hne G
      (p ≫ eC.inv) ha
    change G.f n = e₁.hom ≫ (p ≫ eC.inv) ≫ U.iCycles n
    rw [HomologicalComplex.mkHomToSingle_f]
    simp only [φ, Category.assoc]
    change e₁.hom ≫ p ≫ (HomologicalComplex.singleObjXSelf c n A).inv =
      e₁.hom ≫ p ≫ (HomologicalComplex.singleObjCyclesSelfIso c n A).inv ≫
        ((HomologicalComplex.single C c n).obj A).iCycles n
    rw [HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles]
  · exact (quasiIsoAt_iff_exactAt G m
      (doublePresentation_exactAt_off n i hn m hm)).mpr
      (HomologicalComplex.exactAt_single_obj c n A m hm)

/-- The projective presentations supply a comparison for every degree
of an unbounded complex, with no bound on its nonzero cohomology. -/
theorem degreewiseCohomologyComparison (K : CochainComplex C ℤ)
    (hres : ∀ A : C, ∃ (P₀ P₁ : C) (i : P₁ ⟶ P₀) (p : P₀ ⟶ A) (h : i ≫ p = 0),
      Projective P₀ ∧ Projective P₁ ∧ (ShortComplex.mk i p h).ShortExact) :
    ∃ (D : ℤ → CochainComplex C ℤ)
      (G : ∀ n : ℤ, D n ⟶ (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj (K.homology n))
      (F : ∀ n : ℤ, D n ⟶ K),
      (∀ n, QuasiIso (G n)) ∧ (∀ n, QuasiIsoAt (F n) n) ∧
        ∀ n m, m ≠ n → (D n).ExactAt m := by
  classical
  have H (n : ℤ) : ∃ (D : CochainComplex C ℤ)
      (G : D ⟶ (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj (K.homology n))
      (F : D ⟶ K),
      QuasiIso G ∧ QuasiIsoAt F n ∧ ∀ m, m ≠ n → D.ExactAt m := by
    obtain ⟨P₀, P₁, i, p, h, hP₀, hP₁, hs⟩ := hres (K.homology n)
    have : Projective P₀ := hP₀
    have : Projective P₁ := hP₁
    have : Mono i := hs.mono_f
    have hn : (ComplexShape.up ℤ).Rel (n - 1) n := by simp
    have hne : n - 1 ≠ n := by omega
    have hp : IsColimit (CokernelCofork.ofπ p h) := hs.gIsCokernel
    obtain ⟨G, hG⟩ := doublePresentation_toStalk n i p h hp hn
    obtain ⟨F, a, ha, hF⟩ := doublePresentationToComplex K n i p h hn
    exact ⟨_, G, F, hG, (quasiIsoAt_iff_isIso_homologyMap F n).mpr
      (doublePresentation_homologyMap_isIso K n i p h hp hn hne F a ha (hF hne)),
        fun m hm => doublePresentation_exactAt_off n i hn m hm⟩
  choose D G F hG hF hExact using H
  exact ⟨D, G, F, hG, hF, hExact⟩

section Families

variable {I : Type*}

/-- Regard a family of cochain complexes as a complex of discrete diagrams. -/
noncomputable def diagramComplex (D : I → CochainComplex C ℤ) :
    CochainComplex (Discrete I ⥤ C) ℤ where
  X n := Discrete.functor (fun j => (D j).X n)
  d n m := Discrete.natTrans (fun j => (D j.as).d n m)
  shape n m h := by ext j; exact (D j.as).shape n m h
  d_comp_d' n m l _ _ := by ext j; exact (D j.as).d_comp_d n m l

/-- Package a degreewise family of chain maps as a map of diagram complexes. -/
noncomputable def diagramComplexMap {D E : I → CochainComplex C ℤ}
    (F : ∀ j, D j ⟶ E j) : diagramComplex D ⟶ diagramComplex E where
  f n := Discrete.natTrans (fun j => (F j.as).f n)
  comm' n m h := by ext j; exact (F j.as).comm' n m h

theorem diagramComplexMap_quasiIso {D E : I → CochainComplex C ℤ}
    (F : ∀ j, D j ⟶ E j) (hF : ∀ j, QuasiIso (F j)) :
    QuasiIso (diagramComplexMap F) := by
  apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
  intro j
  exact hF j.as

/-- Exact coproducts preserve a family of quasi-isomorphisms. -/
theorem coproductComplexMap_quasiIso [HasColimitsOfShape (Discrete I) C]
    [PreservesFiniteLimits (colim : (Discrete I ⥤ C) ⥤ C)]
    {D E : I → CochainComplex C ℤ} (F : ∀ j, D j ⟶ E j)
    (hF : ∀ j, QuasiIso (F j)) :
    QuasiIso ((colim.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (diagramComplexMap F)) := by
  let := diagramComplexMap_quasiIso F hF
  infer_instance

/-- At a degree where the complementary summands are exact, the
endomorphism retaining just one summand acts invertibly on homology. -/
theorem coproductComplexMap_quasiIsoAt_retaining [DecidableEq I]
    [HasColimitsOfShape (Discrete I) C]
    [PreservesFiniteLimits (colim : (Discrete I ⥤ C) ⥤ C)]
    (D : I → CochainComplex C ℤ) (i : I) (n : ℤ)
    (hD : ∀ j, j ≠ i → (D j).ExactAt n) :
    QuasiIsoAt ((colim.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (diagramComplexMap (D := D) (E := D)
        (fun j => if j = i then 𝟙 (D j) else 0))) n := by
  let F : ∀ j, D j ⟶ D j := fun j => if j = i then 𝟙 (D j) else 0
  have : QuasiIsoAt (diagramComplexMap F) n := by
    apply (HomologicalComplex.quasiIsoAt_iff_evaluation _ n).mpr
    intro j
    change QuasiIsoAt (F j.as) n
    by_cases hj : j.as = i
    · simpa [F, hj] using (inferInstance : QuasiIsoAt (𝟙 (D j.as)) n)
    · exact (quasiIsoAt_iff_exactAt (F j.as) n (hD j.as hj)).mpr (hD j.as hj)
  exact HomologicalComplex.quasiIsoAt_map_of_preservesHomology _ _ n

variable [HasColimitsOfShape (Discrete I) C]

/-- The coproduct of the terms of a family, with the induced differential. -/
noncomputable def coproductComplex (D : I → CochainComplex C ℤ) :
    CochainComplex C ℤ :=
  (colim.mapHomologicalComplex (ComplexShape.up ℤ)).obj (diagramComplex D)

/-- The inclusion of one summand into the coproduct complex. -/
noncomputable def coproductComplexι (D : I → CochainComplex C ℤ) (i : I) :
    D i ⟶ coproductComplex D where
  f n := colimit.ι ((diagramComplex D).X n) (Discrete.mk i)
  comm' n m _ := by
    change colimit.ι ((diagramComplex D).X n) (Discrete.mk i) ≫
        colim.map ((diagramComplex D).d n m) =
      (D i).d n m ≫ colimit.ι ((diagramComplex D).X m) (Discrete.mk i)
    rw [colimit.ι_map]
    rfl

/-- Descend a family of chain maps out of the coproduct complex. -/
noncomputable def coproductComplexDesc (D : I → CochainComplex C ℤ)
    {K : CochainComplex C ℤ} (F : ∀ i, D i ⟶ K) :
    coproductComplex D ⟶ K where
  f n := colimit.desc ((diagramComplex D).X n) (Cofan.mk (K.X n) (fun i => (F i).f n))
  comm' n m h := by
    apply colimit.hom_ext
    intro j
    let s (l : ℤ) : Cocone ((diagramComplex D).X l) :=
      Cofan.mk (K.X l) (fun i => (F i).f l)
    change colimit.ι ((diagramComplex D).X n) j ≫ colimit.desc _ (s n) ≫ K.d n m =
      colimit.ι ((diagramComplex D).X n) j ≫ colim.map ((diagramComplex D).d n m) ≫
        colimit.desc _ (s m)
    rw [colimit.ι_desc_assoc, colimit.ι_map_assoc, colimit.ι_desc]
    exact (F j.as).comm' n m h

@[simp]
theorem coproductComplexι_desc (D : I → CochainComplex C ℤ)
    {K : CochainComplex C ℤ} (F : ∀ i, D i ⟶ K) (i : I) :
    coproductComplexι D i ≫ coproductComplexDesc D F = F i := by
  ext n
  exact colimit.ι_desc _ (Discrete.mk i)

/-- If all other summands are exact at a degree, inclusion of the
distinguished summand gives an isomorphism there on homology. -/
theorem coproductComplexι_quasiIsoAt [PreservesFiniteLimits (colim : (Discrete I ⥤ C) ⥤ C)]
    (D : I → CochainComplex C ℤ) (i : I) (n : ℤ)
    (hD : ∀ j, j ≠ i → (D j).ExactAt n) :
    QuasiIsoAt (coproductComplexι D i) n := by
  classical
  let ι := coproductComplexι D i
  let P (j : I) : D j ⟶ D i := if h : j = i then eqToHom (congrArg D h) else 0
  let π := coproductComplexDesc D P
  have hιπ : ι ≫ π = 𝟙 (D i) := by
    rw [coproductComplexι_desc]
    simp [P]
  let F (j : I) : D j ⟶ D j := if j = i then 𝟙 (D j) else 0
  let e : coproductComplex D ⟶ coproductComplex D :=
    (colim.mapHomologicalComplex (ComplexShape.up ℤ)).map (diagramComplexMap F)
  have he : π ≫ ι = e := by
    ext m
    apply colimit.hom_ext
    intro j
    let s : Cocone ((diagramComplex D).X m) := Cofan.mk ((D i).X m) (fun k => (P k).f m)
    change colimit.ι ((diagramComplex D).X m) j ≫ colimit.desc _ s ≫ ι.f m =
      colimit.ι ((diagramComplex D).X m) j ≫ colim.map ((diagramComplexMap F).f m)
    rw [colimit.ι_desc_assoc, colimit.ι_map]
    change (P j.as).f m ≫ ι.f m =
      (F j.as).f m ≫ colimit.ι ((diagramComplex D).X m) j
    obtain ⟨j⟩ := j
    by_cases hj : j = i
    · subst j
      simp [P, F, ι, coproductComplexι]; rfl
    · simp [P, F, hj];
        exact (Limits.zero_comp (f := (coproductComplexι D j).f m)).symm
  have hq : QuasiIsoAt e n := coproductComplexMap_quasiIsoAt_retaining D i n hD
  have hiso := (quasiIsoAt_iff_isIso_homologyMap e n).mp hq
  have hmono : Mono (HomologicalComplex.homologyMap ι n) := by
    apply mono_of_mono_fac (h := 𝟙 ((D i).homology n))
    rw [← HomologicalComplex.homologyMap_comp, hιπ]
    simp
  have hepi : Epi (HomologicalComplex.homologyMap ι n) := by
    apply epi_of_epi_fac (f := HomologicalComplex.homologyMap π n)
      (h := HomologicalComplex.homologyMap e n)
    rw [← HomologicalComplex.homologyMap_comp, he]
  exact (quasiIsoAt_iff_isIso_homologyMap ι n).mpr (isIso_of_mono_of_epi _)

end Families

/-- An unbounded cochain complex has a quasi-isomorphism zigzag to the
coproduct of its cohomology stalks when objects have length-one projective
resolutions and coproducts are exact. -/
theorem cohomologyStalkZigzag [HasColimitsOfShape (Discrete ℤ) C]
    [PreservesFiniteLimits (colim : (Discrete ℤ ⥤ C) ⥤ C)]
    (K : CochainComplex C ℤ)
    (hres : ∀ A : C, ∃ (P₀ P₁ : C) (i : P₁ ⟶ P₀) (p : P₀ ⟶ A) (h : i ≫ p = 0),
      Projective P₀ ∧ Projective P₁ ∧ (ShortComplex.mk i p h).ShortExact) :
    ∃ (L : CochainComplex C ℤ) (F : L ⟶ K)
      (G : L ⟶ coproductComplex
        (fun n => (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj (K.homology n))),
      QuasiIso F ∧ QuasiIso G := by
  obtain ⟨D, G, F, hG, hF, hExact⟩ := degreewiseCohomologyComparison K hres
  refine ⟨coproductComplex D, coproductComplexDesc D F, _, ?_,
    coproductComplexMap_quasiIso G hG⟩
  apply (quasiIso_iff _).mpr
  intro n
  have := coproductComplexι_quasiIsoAt D n n (fun j hj => hExact j n (Ne.symm hj))
  apply (quasiIsoAt_iff_comp_left (coproductComplexι D n) _ n).mp
  simpa only [coproductComplexι_desc] using hF n

/-- Put a graded family of objects in a cochain complex with zero differential. -/
def zeroDifferentialComplex (A : ℤ → C) : CochainComplex C ℤ where
  X := A
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

/-- The terms of a zero-differential complex are its cohomology. -/
noncomputable def zeroDifferentialHomologyIso (A : ℤ → C) (n : ℤ) :
    (zeroDifferentialComplex A).homology n ≅ A n := by
  let K := zeroDifferentialComplex A
  have h₁ : IsIso (K.iCycles n) := K.isIso_iCycles n _ rfl rfl
  have h₂ : IsIso (K.homologyπ n) := K.isIso_homologyπ ((ComplexShape.up ℤ).prev n) n rfl rfl
  let e : K.homology n ≅ K.X n := (asIso (K.homologyπ n)).symm ≪≫ asIso (K.iCycles n)
  exact e

/-- An isomorphism in each degree gives an isomorphism of graded complexes. -/
noncomputable def zeroDifferentialCongr {A B : ℤ → C} (e : ∀ n, A n ≅ B n) :
    zeroDifferentialComplex A ≅ zeroDifferentialComplex B :=
  HomologicalComplex.Hom.isoOfComponents e (fun n m _ => by
    change (e n).hom ≫ (0 : B n ⟶ B m) = (0 : A n ⟶ A m) ≫ (e m).hom
    rw [Limits.comp_zero, Limits.zero_comp])

/-- Binary biproducts of graded complexes are taken degreewise. -/
noncomputable def zeroDifferentialBiprodIso (A B : ℤ → C) :
    zeroDifferentialComplex (fun n => A n ⊞ B n) ≅
      zeroDifferentialComplex A ⊞ zeroDifferentialComplex B := by
  let T := zeroDifferentialComplex (fun n => A n ⊞ B n)
  let a := zeroDifferentialComplex A
  let b := zeroDifferentialComplex B
  let p : T ⟶ a := { f := fun _ => biprod.fst, comm' := by intros; simp [T, a, zeroDifferentialComplex] }
  let q : T ⟶ b := { f := fun _ => biprod.snd, comm' := by intros; simp [T, b, zeroDifferentialComplex] }
  let i : a ⟶ T := { f := fun _ => biprod.inl, comm' := by intros; simp [T, a, zeroDifferentialComplex] }
  let j : b ⟶ T := { f := fun _ => biprod.inr, comm' := by intros; simp [T, b, zeroDifferentialComplex] }
  have hip : i ≫ p = 𝟙 a := by ext n; exact biprod.inl_fst
  have hiq : i ≫ q = 0 := by ext n; exact biprod.inl_snd
  have hjp : j ≫ p = 0 := by ext n; exact biprod.inr_fst
  have hjq : j ≫ q = 𝟙 b := by ext n; exact biprod.inr_snd
  refine ⟨biprod.lift p q, biprod.desc i j, ?_, ?_⟩
  · rw [biprod.lift_desc]
    ext n
    exact biprod.total
  · apply biprod.hom_ext <;> apply biprod.hom_ext'
    · simp [hip, a]
    · simp [hjp]
    · simp [hiq]
    · simp [hjq, b]

/-- A direct summand in a single degree splits off as a stalk. -/
noncomputable def zeroDifferentialSplitStalk (A : ℤ → C) (n : ℤ) {S T : C}
    (e : A n ≅ S ⊞ T) :
    zeroDifferentialComplex A ≅
      (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj S ⊞
        zeroDifferentialComplex (fun m => if m = n then T else A m) := by
  let c := ComplexShape.up ℤ
  let L := (HomologicalComplex.single C c n).obj S
  let B (m : ℤ) := if m = n then T else A m
  have E (m : ℤ) : A m ≅ L.X m ⊞ B m := by
    by_cases hm : m = n
    · subst m
      have hB : T = B n := (if_pos rfl).symm
      exact e ≪≫ biprod.mapIso (HomologicalComplex.singleObjXSelf c n S).symm (eqToIso hB)
    · have hB : A m = B m := (if_neg hm).symm
      exact eqToIso hB ≪≫ isoZeroBiprod (HomologicalComplex.isZero_single_obj_X c n S m hm)
  let eL : zeroDifferentialComplex (fun m => L.X m) ≅ L :=
    HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
      intro i j _
      change 𝟙 (L.X i) ≫ L.d i j = (0 : L.X i ⟶ L.X j) ≫ 𝟙 (L.X j)
      rw [Category.id_comp, Category.comp_id, HomologicalComplex.single_obj_d])
  exact zeroDifferentialCongr E ≪≫ zeroDifferentialBiprodIso _ B ≪≫ biprod.mapIso eL (Iso.refl _)

/-- At each degree only one stalk contributes to the coproduct. -/
noncomputable def coproductStalkIso [HasColimitsOfShape (Discrete ℤ) C]
    (A : ℤ → C) :
    coproductComplex (fun n => (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj (A n))
      ≅ zeroDifferentialComplex A := by
  classical
  let c := ComplexShape.up ℤ
  let D (j : ℤ) := (HomologicalComplex.single C c j).obj (A j)
  let e (n : ℤ) : ((diagramComplex D).X n).obj (Discrete.mk n) ≅ A n :=
    HomologicalComplex.singleObjXSelf c n (A n)
  let s (n : ℤ) (j : ℤ) : ((diagramComplex D).X n).obj (Discrete.mk j) ⟶ A n :=
    if h : n = j then (HomologicalComplex.singleObjXIsoOfEq c j (A j) n h).hom ≫
      eqToHom (congrArg A h.symm) else 0
  have hs (n : ℤ) : s n n = (e n).hom := by
    simp only [s, dif_pos rfl, eqToHom_refl]
    exact Category.comp_id _
  let T (n : ℤ) : Cocone ((diagramComplex D).X n) := Cofan.mk (A n) (s n)
  let E (n : ℤ) : colimit ((diagramComplex D).X n) ≅ A n :=
    { hom := colimit.desc _ (T n)
      inv := (e n).inv ≫ colimit.ι ((diagramComplex D).X n) (Discrete.mk n)
      hom_inv_id := by
        apply colimit.hom_ext
        intro j
        rw [colimit.ι_desc_assoc]
        change s n j.as ≫ (e n).inv ≫ colimit.ι ((diagramComplex D).X n) (Discrete.mk n) =
          colimit.ι ((diagramComplex D).X n) j ≫ 𝟙 _
        obtain ⟨j⟩ := j
        by_cases h : n = j
        · subst j
          rw [hs n, Iso.hom_inv_id_assoc, Category.comp_id]
        · exact (HomologicalComplex.isZero_single_obj_X c j (A j) n h).eq_of_src _ _
      inv_hom_id := by
        rw [Category.assoc]
        change (e n).inv ≫ colimit.ι ((diagramComplex D).X n) (Discrete.mk n) ≫
          colimit.desc _ (T n) = 𝟙 _
        rw [colimit.ι_desc]
        change (e n).inv ≫ s n n = 𝟙 _
        rw [hs n, Iso.inv_hom_id] }
  let E' (n : ℤ) : (coproductComplex D).X n ≅ A n := E n
  refine HomologicalComplex.Hom.isoOfComponents E' fun n m _ => ?_
  have hd : (coproductComplex D).d n m = 0 := by
    change colim.map ((diagramComplex D).d n m) = _
    have hz : (diagramComplex D).d n m = 0 := by
      ext j
      exact HomologicalComplex.single_obj_d c j.as (A j.as) n m
    rw [hz, Functor.map_zero]
    rfl
  change (E' n).hom ≫ 0 = (coproductComplex D).d n m ≫ (E' m).hom
  rw [hd, Limits.comp_zero, Limits.zero_comp]

/-- Localizing the two legs of the zigzag gives a splitting in the
unbounded derived category. -/
noncomputable def derivedCohomologyStalkIso [HasDerivedCategory C]
    [HasColimitsOfShape (Discrete ℤ) C]
    [PreservesFiniteLimits (colim : (Discrete ℤ ⥤ C) ⥤ C)]
    (K : CochainComplex C ℤ)
    (hres : ∀ A : C, ∃ (P₀ P₁ : C) (i : P₁ ⟶ P₀) (p : P₀ ⟶ A) (h : i ≫ p = 0),
      Projective P₀ ∧ Projective P₁ ∧ (ShortComplex.mk i p h).ShortExact) :
    DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj (coproductComplex
      (fun n => (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj (K.homology n))) := by
  let L := (cohomologyStalkZigzag K hres).choose
  let F : L ⟶ K := (cohomologyStalkZigzag K hres).choose_spec.choose
  let G := (cohomologyStalkZigzag K hres).choose_spec.choose_spec.choose
  have h := (cohomologyStalkZigzag K hres).choose_spec.choose_spec.choose_spec
  have : IsIso (DerivedCategory.Q.map F) := (DerivedCategory.isIso_Q_map_iff_quasiIso C F).mpr h.1
  have : IsIso (DerivedCategory.Q.map G) := (DerivedCategory.isIso_Q_map_iff_quasiIso C G).mpr h.2
  exact (asIso (DerivedCategory.Q.map F)).symm ≪≫ asIso (DerivedCategory.Q.map G)

/-- The underlying graded cohomology objects determine the isomorphism
class of a complex under the projective resolution and exact coproduct
hypotheses. -/
noncomputable def derivedCohomologyIso [HasDerivedCategory C]
    [HasColimitsOfShape (Discrete ℤ) C]
    [PreservesFiniteLimits (colim : (Discrete ℤ ⥤ C) ⥤ C)]
    (K : CochainComplex C ℤ)
    (hres : ∀ A : C, ∃ (P₀ P₁ : C) (i : P₁ ⟶ P₀) (p : P₀ ⟶ A) (h : i ≫ p = 0),
      Projective P₀ ∧ Projective P₁ ∧ (ShortComplex.mk i p h).ShortExact) :
    DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj (zeroDifferentialComplex (fun n => K.homology n)) :=
  derivedCohomologyStalkIso K hres ≪≫ DerivedCategory.Q.mapIso (coproductStalkIso (fun n => K.homology n))

/-- Split off a standard stalk from a nonzero object in the derived category. -/
theorem derived_exists_stalk_summand [HasDerivedCategory C]
    [HasColimitsOfShape (Discrete ℤ) C]
    [PreservesFiniteLimits (colim : (Discrete ℤ ⥤ C) ⥤ C)]
    (hres : ∀ A : C, ∃ (P₀ P₁ : C) (i : P₁ ⟶ P₀) (p : P₀ ⟶ A) (h : i ≫ p = 0),
      Projective P₀ ∧ Projective P₁ ∧ (ShortComplex.mk i p h).ShortExact)
    {I : Type*} (S : I → C)
    (hdecomp : ∀ A : C, ¬IsZero A → ∃ i T, Nonempty (A ≅ S i ⊞ T))
    (X : DerivedCategory C) (hX : ¬IsZero X) :
    ∃ (n : ℤ) (i : I) (M : DerivedCategory C), Nonempty (X ≅ DerivedCategory.Q.obj
      ((HomologicalComplex.single C (ComplexShape.up ℤ) n).obj (S i)) ⊞ M) := by
  classical
  let Q : CochainComplex C ℤ ⥤ DerivedCategory C := DerivedCategory.Q
  let K := Q.objPreimage X
  let A (n : ℤ) := K.homology n
  let e : X ≅ Q.obj (zeroDifferentialComplex A) :=
    (Q.objObjPreimageIso X).symm ≪≫ derivedCohomologyIso K hres
  have hn : ∃ n, ¬IsZero (A n) := by
    by_contra! h
    have hz : IsZero (zeroDifferentialComplex A) := by
      apply (IsZero.iff_id_eq_zero _).mpr
      ext n
      exact (IsZero.iff_id_eq_zero _).mp (h n)
    exact hX ((Q.map_isZero hz).of_iso e)
  obtain ⟨n, hn⟩ := hn
  obtain ⟨i, T, ⟨t⟩⟩ := hdecomp _ hn
  let L := (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj (S i)
  let M := zeroDifferentialComplex (fun m => if m = n then T else A m)
  let b := Q.mapBinaryBicone (BinaryBiproduct.bicone L M)
  have hb : (Q.map (biprod.fst : L ⊞ M ⟶ L) ≫ Q.map biprod.inl) +
      (Q.map (biprod.snd : L ⊞ M ⟶ M) ≫ Q.map biprod.inr) = 𝟙 (Q.obj (L ⊞ M)) := by
    rw [← Q.map_comp, ← Q.map_comp, ← Q.map_add, biprod.total, Q.map_id]
  let e' : X ≅ Q.obj L ⊞ Q.obj M :=
    e ≪≫ Q.mapIso (zeroDifferentialSplitStalk A n t) ≪≫
      biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal b hb)
  exact ⟨n, i, Q.obj M, ⟨e'⟩⟩

/-- If every nonzero module has a nonzero standard summand, each
indecomposable of the derived category is a stalk of a standard object. -/
theorem derivedIndecomposable_isStalk [HasDerivedCategory C]
    [HasColimitsOfShape (Discrete ℤ) C]
    [PreservesFiniteLimits (colim : (Discrete ℤ ⥤ C) ⥤ C)]
    (hres : ∀ A : C, ∃ (P₀ P₁ : C) (i : P₁ ⟶ P₀) (p : P₀ ⟶ A) (h : i ≫ p = 0),
      Projective P₀ ∧ Projective P₁ ∧ (ShortComplex.mk i p h).ShortExact)
    {I : Type*} (S : I → C) (hS : ∀ i, ¬IsZero (S i))
    (hdecomp : ∀ A : C, ¬IsZero A → ∃ i T, Nonempty (A ≅ S i ⊞ T))
    (X : DerivedCategory C) (hX : Indecomposable X) :
    ∃ (n : ℤ) (i : I), Nonempty (X ≅ DerivedCategory.Q.obj
      ((HomologicalComplex.single C (ComplexShape.up ℤ) n).obj (S i))) := by
  obtain ⟨n, i, M, ⟨e'⟩⟩ := derived_exists_stalk_summand hres S hdecomp X hX.1
  let L := (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj (S i)
  have hL : ¬IsZero (DerivedCategory.Q.obj L) := by
    intro hz
    let H := DerivedCategory.homologyFunctor C n
    have eH : H.obj (DerivedCategory.Q.obj L) ≅ S i :=
      (DerivedCategory.homologyFunctorFactors C n).app L ≪≫
        HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n (S i)
    exact hS i ((H.map_isZero hz).of_iso eH.symm)
  rcases hX.2 _ _ e' with h | h
  · exact (hL h).elim
  · exact ⟨n, i, ⟨e' ≪≫ (isoBiprodZero h).symm⟩⟩

end MO314570
