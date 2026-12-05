import OMAStatements.S_mo_141190
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.FinitelyPresentedGroup

/-! A normal subgroup of a direct product that leaves a nontrivial element of a
centerless simple factor alive comes entirely from the other factor. -/

namespace OMA.MO141190

theorem le_ker_snd_of_omits_simple_factor
    {G Q : Type*} [Group G] [Group Q] [IsSimpleGroup Q]
    (hcenter : Subgroup.center Q = ⊥)
    (N : Subgroup (G × Q)) [hN : N.Normal]
    (q₀ : Q) (homit : ((1 : G), q₀) ∉ N) :
    N ≤ (MonoidHom.snd G Q).ker := by
  let K := N.comap (MonoidHom.inr G Q)
  have hK : K = ⊥ := by
    rcases (inferInstance : K.Normal).eq_bot_or_eq_top with h | h
    · exact h
    · exfalso
      apply homit
      show q₀ ∈ K
      rw [h]
      exact Subgroup.mem_top q₀
  rintro ⟨g, q⟩ hx
  change q = 1
  have hq : q ∈ Subgroup.center Q := Subgroup.mem_center_iff.mpr fun t => by
    have hc := N.mul_mem (hN.conj_mem (g, q) hx ((1 : G), t)) (N.inv_mem hx)
    have ht : t * q * t⁻¹ * q⁻¹ ∈ K := by
      change ((1 : G), t * q * t⁻¹ * q⁻¹) ∈ N
      simpa using hc
    rw [hK, Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at ht
    exact ht
  rwa [hcenter, Subgroup.mem_bot] at hq


/-- Extending back from the kernel is testable in a single coordinate.
The lift `r` is chosen independently of the subgroup `J`. -/
theorem mem_sup_iff_mem_mul_inv_of_same_image
    {F Q : Type*} [Group F] [Group Q] (f : F →* Q)
    (J R : Subgroup F) [R.Normal] (hJ : J ≤ f.ker) (hR : R ⊓ f.ker ≤ J)
    {x r : F} (hr : r ∈ R) (heq : f x = f r) :
    x ∈ J ⊔ R ↔ x * r⁻¹ ∈ J := by
  constructor
  · intro hx
    obtain ⟨j, hj, t, ht, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
    have hj₁ : f j = 1 := hJ hj
    have htr : t * r⁻¹ ∈ f.ker := by
      change f (t * r⁻¹) = 1
      rw [map_mul, hj₁, one_mul] at heq
      simp [heq]
    have hjr : t * r⁻¹ ∈ J := hR ⟨R.mul_mem ht (R.inv_mem hr), htr⟩
    simpa [mul_assoc] using J.mul_mem hj hjr
  · intro hx
    have h := (J ⊔ R).mul_mem (Subgroup.mem_sup_left hx) (Subgroup.mem_sup_right hr)
    simpa using h

/-- Intersecting with the kernel and adjoining `R` recovers the original
subgroup when `R` surjects onto the quotient. -/
theorem inf_ker_sup_eq_of_surjective_on_subgroup
    {F Q : Type*} [Group F] [Group Q] (f : F →* Q)
    (P R : Subgroup F) (hRP : R ≤ P)
    (hR : Function.Surjective (fun r : R => f r)) :
    (P ⊓ f.ker) ⊔ R = P := by
  refine le_antisymm (sup_le inf_le_left hRP) ?_
  intro x hx
  obtain ⟨r, hr⟩ := hR (f x)
  have hk : x * (r : F)⁻¹ ∈ f.ker := by
    change f (x * (r : F)⁻¹) = 1
    simp [hr]
  have hp : x * (r : F)⁻¹ ∈ P := P.mul_mem hx (P.inv_mem (hRP r.property))
  have h := ((P ⊓ f.ker) ⊔ R).mul_mem
    (Subgroup.mem_sup_left ⟨hp, hk⟩) (Subgroup.mem_sup_right r.property)
  simpa using h



/-- Within the lower bound of the band, a single omitted lift detects the
upper bound when the quotient is centerless and simple. -/
theorem le_ker_iff_omits_lift
    {F Q : Type*} [Group F] [Group Q] [IsSimpleGroup Q]
    (hcenter : Subgroup.center Q = ⊥) (f : F →* Q)
    (R J : Subgroup F) [R.Normal] [J.Normal]
    (hR : Function.Surjective (fun r : R => f r))
    (hRJ : R ⊓ f.ker ≤ J) {z : F} (hz : z ∈ R) (hfz : f z ≠ 1) :
    J ≤ f.ker ↔ z ∉ J := by
  refine ⟨fun h hzJ => hfz (h hzJ), ?_⟩
  intro homit
  let g : F →* (F ⧸ R) × Q := (QuotientGroup.mk' R).prod f
  have hg : Function.Surjective g := by
    rintro ⟨a, b⟩
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective R a
    obtain ⟨r, hr⟩ := hR ((f x)⁻¹ * b)
    have hrq : QuotientGroup.mk' R (r : F) = 1 :=
      (QuotientGroup.eq_one_iff (r : F)).2 r.property
    refine ⟨x * r, Prod.ext ?_ ?_⟩
    · change QuotientGroup.mk' R (x * r) = a
      rw [map_mul, hrq, mul_one, hx]
    · change f (x * r) = b
      simp [hr]
  let : (J.map g).Normal := Subgroup.Normal.map inferInstance g hg
  have hzq : ((1 : F ⧸ R), f z) ∉ J.map g := by
    intro ht
    obtain ⟨y, hy, hy'⟩ := Subgroup.mem_map.mp ht
    have hyR : y ∈ R := (QuotientGroup.eq_one_iff y).mp (congrArg Prod.fst hy')
    have hfy : f y = f z := congrArg Prod.snd hy'
    have hzy : z * y⁻¹ ∈ R ⊓ f.ker := by
      refine ⟨R.mul_mem hz (R.inv_mem hyR), ?_⟩
      change f (z * y⁻¹) = 1
      simp [hfy]
    apply homit
    simpa using J.mul_mem (hRJ hzy) hy
  intro x hx
  exact le_ker_snd_of_omits_simple_factor hcenter (J.map g) (f z) hzq
    (Subgroup.mem_map_of_mem g hx)



/-- The kernel intersection distinguishes all normal subgroups surjecting
onto the same centerless simple quotient. -/
theorem eq_of_inf_ker_eq_of_surjective_on_subgroups
    {F Q : Type*} [Group F] [Group Q] [IsSimpleGroup Q]
    (hcenter : Subgroup.center Q = ⊥) (f : F →* Q)
    (N M : Subgroup F) [N.Normal] [M.Normal]
    (hN : Function.Surjective (fun n : N => f n))
    (hM : Function.Surjective (fun m : M => f m))
    (heq : N ⊓ f.ker = M ⊓ f.ker) : N = M := by
  have side (P R : Subgroup F) [P.Normal] [R.Normal]
      (hP : Function.Surjective (fun p : P => f p))
      (hR : Function.Surjective (fun r : R => f r))
      (hPR : P ⊓ f.ker ≤ R) : P ≤ R := by
    intro x hx
    by_cases hfx : f x = 1
    · exact hPR ⟨hx, hfx⟩
    · by_contra hxR
      have hRker := (le_ker_iff_omits_lift hcenter f P R hP hPR hx hfx).mpr hxR
      obtain ⟨y, hy⟩ := hR (f x)
      exact hfx (hy.symm.trans (hRker y.property))
  exact le_antisymm (side N M hN hM (by rw [heq]; exact inf_le_left))
    (side M N hM hN (by rw [← heq]; exact inf_le_left))

open Set

/-- A multiplication table for the finite quotient, plus conjugation by the
chosen generators, gives a finite list normally generating the intersection. -/
theorem normalClosure_singleton_inf_ker_finitelyNormallyGenerated
    {F Q I : Type*} [Group F] [Group Q] [Finite Q] [Finite I]
    (generators : I → F) (hgen : Subgroup.closure (range generators) = ⊤)
    (f : F →* Q) (r : F)
    (hR : Function.Surjective (fun t : Subgroup.normalClosure ({r} : Set F) => f t)) :
    (Subgroup.normalClosure ({r} : Set F) ⊓ f.ker).IsFinitelyNormallyGenerated := by
  classical
  let R := Subgroup.normalClosure ({r} : Set F)
  let lift (q : Q) : F := (hR q).choose
  have lift_mem (q : Q) : lift q ∈ R := (hR q).choose.property
  have lift_eq (q : Q) : f (lift q) = q := (hR q).choose_spec
  let mulRel (p : Q × Q) := lift p.1 * lift p.2 * (lift (p.1 * p.2))⁻¹
  let conjRel (p : I × Q) :=
    generators p.1 * lift p.2 * (generators p.1)⁻¹ *
      (lift (f (generators p.1) * p.2 * (f (generators p.1))⁻¹))⁻¹
  let rRel := r * (lift (f r))⁻¹
  let T := range mulRel ∪ range conjRel ∪ {rRel}
  let H := Subgroup.normalClosure T
  have ht : T.Finite := ((finite_range _).union (finite_range _)).union (finite_singleton _)
  have hr : r ∈ R := Subgroup.subset_normalClosure (by simp)
  have hH : H ≤ R ⊓ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro x ((⟨⟨a, b⟩, rfl⟩ | ⟨⟨i, q⟩, rfl⟩) | rfl)
    · exact ⟨R.mul_mem (R.mul_mem (lift_mem a) (lift_mem b)) (R.inv_mem (lift_mem _)),
        by change f (mulRel (a, b)) = 1; simp [mulRel, lift_eq]⟩
    · exact ⟨R.mul_mem (Subgroup.Normal.conj_mem inferInstance _ (lift_mem q) (generators i))
          (R.inv_mem (lift_mem _)),
        by change f (conjRel (i, q)) = 1; simp [conjRel, lift_eq]⟩
    · exact ⟨R.mul_mem hr (R.inv_mem (lift_mem _)),
        by change f rRel = 1; simp [rRel, lift_eq]⟩
  let π := QuotientGroup.mk' H
  have quotient_mul (a b : Q) : π (lift a) * π (lift b) = π (lift (a * b)) := by
    have hm : mulRel (a, b) ∈ H := Subgroup.subset_normalClosure (Or.inl (Or.inl ⟨(a, b), rfl⟩))
    have hie : π (mulRel (a, b)) = 1 := (QuotientGroup.eq_one_iff _).2 hm
    simpa [mulRel, mul_inv_eq_one] using hie
  let u : Q →* F ⧸ H :=
    { toFun := fun q => π (lift q)
      map_one' := by
        have h := quotient_mul 1 1
        rw [one_mul] at h
        exact mul_left_cancel (h.trans (mul_one _).symm)
      map_mul' := fun a b => (quotient_mul a b).symm }
  have quotient_conj (i : I) (q : Q) :
      π (generators i) * u q * (π (generators i))⁻¹ =
        u (f (generators i) * q * (f (generators i))⁻¹) := by
    have hm : conjRel (i, q) ∈ H := Subgroup.subset_normalClosure (Or.inl (Or.inr ⟨(i, q), rfl⟩))
    have hie : π (conjRel (i, q)) = 1 := (QuotientGroup.eq_one_iff _).2 hm
    simpa [conjRel, u, mul_inv_eq_one] using hie
  let L := u.range.comap π
  have hL : L.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    apply Subgroup.mem_normalizer_iff.mpr
    intro t
    change (π t ∈ u.range) ↔ (π (generators i * t * (generators i)⁻¹) ∈ u.range)
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨_, by rw [← quotient_conj, hq, map_mul, map_mul, map_inv]⟩
    · rintro ⟨q, hq⟩
      let a := f (generators i)
      refine ⟨a⁻¹ * q * a, ?_⟩
      apply mul_left_cancel (a := π (generators i))
      apply mul_right_cancel (b := (π (generators i))⁻¹)
      rw [quotient_conj]
      change u (a * (a⁻¹ * q * a) * a⁻¹) = _
      have ha : a * (a⁻¹ * q * a) * a⁻¹ = q := by group
      rw [ha, hq, map_mul, map_mul, map_inv]
  have hrL : r ∈ L := by
    have hz : rRel ∈ H := Subgroup.subset_normalClosure (Or.inr rfl)
    have hπ : π rRel = 1 := (QuotientGroup.eq_one_iff _).2 hz
    exact ⟨f r, (show π r = π (lift (f r)) by simpa [rRel, mul_inv_eq_one] using hπ).symm⟩
  have hRL : R ≤ L := by
    let : L.Normal := hL
    exact Subgroup.normalClosure_le_normal (singleton_subset_iff.mpr hrL)
  refine ⟨T, ht, le_antisymm hH ?_⟩
  intro x hx
  obtain ⟨q, hq⟩ := hRL hx.1
  have heq : π (lift q) = π x := hq
  have hmem : lift q * x⁻¹ ∈ H := by
    apply (QuotientGroup.eq_one_iff _).mp
    change π (lift q * x⁻¹) = 1
    simp [heq]
  have hfx : f x = 1 := hx.2
  have hfmem : f (lift q * x⁻¹) = 1 := (hH hmem).2
  have hq₁ : q = 1 := by simpa [lift_eq, hfx] using hfmem
  apply (QuotientGroup.eq_one_iff _).mp
  change π x = 1
  rw [← hq, hq₁, map_one]

open OMA.S_mo_141190
open Set Topology

local instance : TopologicalSpace Prop := ⊥

private theorem continuous_mem_coordinate {k : ℕ} (x : FreeGroup (Fin k)) :
    Continuous (fun N : MarkedGroups k => x ∈ N.1) :=
  continuous_iInf_dom (i := x) continuous_induced_dom

theorem isClopen_above_normalClosure {k : ℕ} {S : Set (FreeGroup (Fin k))}
    (hS : S.Finite) :
    IsClopen {J : MarkedGroups k | Subgroup.normalClosure S ≤ J.1} := by
  let : DiscreteTopology Prop := ⟨rfl⟩
  have heq : {J : MarkedGroups k | Subgroup.normalClosure S ≤ J.1} =
      ⋂ w ∈ S, {J : MarkedGroups k | w ∈ J.1} := by
    ext J
    let : J.1.Normal := J.2
    simpa only [Set.mem_ofPred_eq, Set.mem_iInter, Set.subset_def, SetLike.mem_coe] using
      (Subgroup.normalClosure_subset_iff.symm :
        Subgroup.normalClosure S ≤ J.1 ↔ S ⊆ J.1)
  rw [heq]
  apply hS.isClopen_biInter
  intro w _
  simpa [Set.preimage] using
    (isClopen_discrete ({True} : Set Prop)).preimage (continuous_mem_coordinate w)

theorem isClopen_kernelBand
    {k : ℕ} {Q : Type*} [Group Q] [IsSimpleGroup Q]
    (hcenter : Subgroup.center Q = ⊥) (f : FreeGroup (Fin k) →* Q)
    (R : Subgroup (FreeGroup (Fin k))) [R.Normal]
    (hR : Function.Surjective (fun r : R => f r))
    (hfinite : (R ⊓ f.ker).IsFinitelyNormallyGenerated)
    {z : FreeGroup (Fin k)} (hz : z ∈ R) (hfz : f z ≠ 1) :
    IsClopen {J : MarkedGroups k | R ⊓ f.ker ≤ J.1 ∧ J.1 ≤ f.ker} := by
  let : DiscreteTopology Prop := ⟨rfl⟩
  have heq :
      {J : MarkedGroups k | R ⊓ f.ker ≤ J.1 ∧ J.1 ≤ f.ker} =
        {J : MarkedGroups k | R ⊓ f.ker ≤ J.1} ∩ {J : MarkedGroups k | z ∉ J.1} := by
    ext J
    let : J.1.Normal := J.2
    exact and_congr_right fun hRJ => le_ker_iff_omits_lift hcenter f R J.1 hR hRJ hz hfz
  rw [heq]
  apply IsClopen.inter
  · obtain ⟨S, hS, hgen⟩ := hfinite
    rw [← hgen]
    exact isClopen_above_normalClosure hS
  · have hc : IsClopen {J : MarkedGroups k | z ∈ J.1} := by
      simpa [Set.preimage] using
        (isClopen_discrete ({True} : Set Prop)).preimage (continuous_mem_coordinate z)
    exact hc.compl

def kernelIntersection {k : ℕ} {Q : Type*} [Group Q]
    (f : FreeGroup (Fin k) →* Q) (P : MarkedGroups k) : MarkedGroups k := by
  letI : P.1.Normal := P.2
  exact ⟨P.1 ⊓ f.ker, inferInstance⟩

theorem continuous_kernelIntersection {k : ℕ} {Q : Type*} [Group Q]
    (f : FreeGroup (Fin k) →* Q) : Continuous (kernelIntersection f) := by
  apply continuous_iInf_rng.mpr
  intro x
  apply continuous_induced_rng.mpr
  change Continuous (fun P : MarkedGroups k => x ∈ P.1 ⊓ f.ker)
  by_cases hx : x ∈ f.ker
  · simpa only [Subgroup.mem_inf, hx, and_true] using continuous_mem_coordinate x
  · simpa only [Subgroup.mem_inf, hx, and_false] using
      (continuous_const : Continuous (fun _ : MarkedGroups k => False))

theorem injOn_kernelIntersection_of_surjective {k : ℕ} {Q : Type*}
    [Group Q] [IsSimpleGroup Q] (hcenter : Subgroup.center Q = ⊥)
    (f : FreeGroup (Fin k) →* Q) :
    InjOn (kernelIntersection f) {P | Function.Surjective (fun t : P.1 => f t)} := by
  intro P hP N hN hEq
  let : P.1.Normal := P.2
  let : N.1.Normal := N.2
  apply Subtype.ext
  exact eq_of_inf_ker_eq_of_surjective_on_subgroups hcenter f P.1 N.1 hP hN
    (congrArg Subtype.val hEq)

/-- For a fixed quotient, intersecting with its kernel embeds the cylinder of
markings containing `R` into the space of markings. The inverse adjoins `R`. -/
noncomputable def cylinderAboveHomeomorphKernelBand
    {k : ℕ} {Q : Type*} [Group Q] (f : FreeGroup (Fin k) →* Q)
    (R : Subgroup (FreeGroup (Fin k))) [R.Normal]
    (hR : Function.Surjective (fun r : R => f r)) :
    {P : MarkedGroups k | R ≤ P.1} ≃ₜ
      {J : MarkedGroups k | R ⊓ f.ker ≤ J.1 ∧ J.1 ≤ f.ker} where
  toFun P := ⟨kernelIntersection f P.1, inf_le_inf_right _ P.2, inf_le_right⟩
  invFun J := by
    letI : J.1.1.Normal := J.1.2
    exact ⟨⟨J.1.1 ⊔ R, inferInstance⟩, show R ≤ J.1.1 ⊔ R from le_sup_right⟩
  left_inv P := by
    apply Subtype.ext
    apply Subtype.ext
    exact inf_ker_sup_eq_of_surjective_on_subgroup f P.1.1 R P.2 hR
  right_inv J := by
    apply Subtype.ext
    apply Subtype.ext
    ext x
    change (x ∈ J.1.1 ⊔ R ∧ x ∈ f.ker) ↔ x ∈ J.1.1
    constructor
    · rintro ⟨hx, hxK⟩
      have hx₁ : f x = f 1 := by simpa using hxK
      simpa using
        (mem_sup_iff_mem_mul_inv_of_same_image f J.1.1 R J.2.2 J.2.1
          (R.one_mem : (1 : FreeGroup (Fin k)) ∈ R) hx₁).mp hx
    · exact fun hx => ⟨Subgroup.mem_sup_left hx, J.2.2 hx⟩
  continuous_toFun :=
    ((continuous_kernelIntersection f).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_iInf_rng.mpr
    intro x
    apply continuous_induced_rng.mpr
    change Continuous (fun J : {J : MarkedGroups k | R ⊓ f.ker ≤ J.1 ∧ J.1 ≤ f.ker} =>
      x ∈ J.1.1 ⊔ R)
    obtain ⟨r, hr⟩ := hR (f x)
    have hcoord (J : {J : MarkedGroups k | R ⊓ f.ker ≤ J.1 ∧ J.1 ≤ f.ker}) :
        x ∈ J.1.1 ⊔ R ↔ x * (r : FreeGroup (Fin k))⁻¹ ∈ J.1.1 :=
      mem_sup_iff_mem_mul_inv_of_same_image f J.1.1 R J.2.2 J.2.1 r.property hr.symm
    simpa only [hcoord, Function.comp_def] using
      (continuous_mem_coordinate (x * (r : FreeGroup (Fin k))⁻¹)).comp continuous_subtype_val


/-- A finite simple quotient detecting a relator places its cylinder in any
neighborhood described by words that the quotient also detects. -/
theorem exists_clopen_copy_of_relator_cylinder
    {k : ℕ} {Q : Type*} [Group Q] [Finite Q] [IsSimpleGroup Q]
    (hcenter : Subgroup.center Q = ⊥) (f : FreeGroup (Fin k) →* Q)
    (hf : Function.Surjective f) (r : FreeGroup (Fin k)) (hr : f r ≠ 1)
    (W : Set (FreeGroup (Fin k))) (hW : ∀ w ∈ W, f w ≠ 1) :
    ∃ D : Set (MarkedGroups k), IsClopen D ∧
      D = kernelIntersection f '' {P : MarkedGroups k | r ∈ P.1} ∧
      Nonempty ({P : MarkedGroups k | r ∈ P.1} ≃ₜ D) ∧
      ∀ J ∈ D, ∀ w ∈ W, w ∉ J.1 := by
  let R := Subgroup.normalClosure ({r} : Set (FreeGroup (Fin k)))
  have hrR : r ∈ R := Subgroup.subset_normalClosure (by simp)
  have htop : R.map f = ⊤ := by
    rcases (Subgroup.Normal.map (inferInstance : R.Normal) f hf).eq_bot_or_eq_top with h | h
    · exfalso
      apply hr
      have hfr : f r ∈ R.map f := Subgroup.mem_map_of_mem f hrR
      rwa [h, Subgroup.mem_bot] at hfr
    · exact h
  have hR : Function.Surjective (fun t : R => f t) := by
    intro q
    have hq : q ∈ R.map f := by rw [htop]; exact Subgroup.mem_top q
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hq
    exact ⟨⟨x, hx⟩, rfl⟩
  let D : Set (MarkedGroups k) := {J | R ⊓ f.ker ≤ J.1 ∧ J.1 ≤ f.ker}
  have hfinite := normalClosure_singleton_inf_ker_finitelyNormallyGenerated
    FreeGroup.of (FreeGroup.closure_range_of (Fin k)) f r hR
  have hrel : {P : MarkedGroups k | r ∈ P.1} = {P : MarkedGroups k | R ≤ P.1} := by
    ext P
    let : P.1.Normal := P.2
    change r ∈ P.1 ↔ R ≤ P.1
    exact singleton_subset_iff.symm.trans Subgroup.normalClosure_subset_iff
  let e := cylinderAboveHomeomorphKernelBand f R hR
  refine ⟨D, isClopen_kernelBand hcenter f R hR hfinite hrR hr, ?_, ?_, ?_⟩
  · rw [hrel]
    ext J
    constructor
    · intro hJ
      let P := e.symm ⟨J, hJ⟩
      exact ⟨P.1, P.2, congrArg Subtype.val (e.apply_symm_apply ⟨J, hJ⟩)⟩
    · rintro ⟨P, hP, rfl⟩
      exact (e ⟨P, hP⟩).2
  · rw [hrel]
    exact ⟨e⟩
  · intro J hJ w hw hwJ
    exact hW w hw (hJ.2 hwJ)


/-- Relators from finitely many membership coordinates suffice to detect a
compact set of markings away from the free marking. -/
theorem exists_finite_relators_cover
    {k : ℕ} (A : Set (MarkedGroups k)) (hA : IsCompact A)
    (hfree : ∀ P ∈ A, P.1 ≠ ⊥) :
    ∃ W : Finset (FreeGroup (Fin k)),
      (∀ w ∈ W, w ≠ 1) ∧ ∀ P ∈ A, ∃ w ∈ W, w ∈ P.1 := by
  classical
  let : DiscreteTopology Prop := ⟨rfl⟩
  let U (w : {w : FreeGroup (Fin k) // w ≠ 1}) : Set (MarkedGroups k) :=
    {P | w.1 ∈ P.1}
  have hU (w : {w : FreeGroup (Fin k) // w ≠ 1}) : IsOpen (U w) := by
    have hc := (isClopen_discrete ({True} : Set Prop)).preimage (continuous_mem_coordinate w.1)
    simpa [U, Set.preimage] using hc.isOpen
  have hcover : A ⊆ ⋃ w, U w := by
    intro P hP
    obtain ⟨w, hw, hne⟩ : ∃ w, w ∈ P.1 ∧ w ≠ 1 := by
      by_contra! h
      exact hfree P hP ((Subgroup.eq_bot_iff_forall P.1).mpr h)
    exact mem_iUnion.mpr ⟨⟨w, hne⟩, hw⟩
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover U hU hcover
  refine ⟨s.image Subtype.val, ?_, ?_⟩
  · intro w hw
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hw
    exact w.2
  · intro P hP
    obtain ⟨w, hw, hwP⟩ := mem_iUnion₂.mp (hs hP)
    exact ⟨w.1, Finset.mem_image_of_mem _ hw, hwP⟩

end OMA.MO141190
