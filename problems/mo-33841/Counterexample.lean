import OMAReductions.R_mo_33841_R1_H1_R1
import Mathlib

/-!
A second-countable, T1 counterexample for the later split in #335074.
The gluing idea comes from @manolosake's parent refutation in #163783.
Here both copies are identified along a bounded ball via a quotient.
Contraction descends from a homotopy on the disjoint union.
-/

open scoped Manifold ContDiff
open Topology Set TopologicalSpace Metric

namespace DoubledExterior

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Copies := Bool × V

/-- Identify the copies of the open unit ball, retaining two boundary spheres. -/
def relation : Setoid Copies where
  r x y := x.2 = y.2 ∧ (x.1 = y.1 ∨ ‖x.2‖ < 1)
  iseqv := by
    refine ⟨fun _ => ⟨rfl, Or.inl rfl⟩, ?_, ?_⟩
    · rintro a b ⟨e, h⟩
      exact ⟨e.symm, h.imp Eq.symm (fun p => e ▸ p)⟩
    · rintro a b c ⟨e, h⟩ ⟨d, k⟩
      refine ⟨e.trans d, ?_⟩
      rcases h with h | h
      · exact k.imp (h.trans ·) (fun p => e.symm ▸ p)
      · exact .inr h

abbrev Space := Quotient relation
def q : Copies → Space := Quotient.mk relation

theorem eq_iff {a b : Copies} :
    q a = q b ↔ a.2 = b.2 ∧ (a.1 = b.1 ∨ ‖a.2‖ < 1) :=
  ⟨Quotient.exact, fun h => @Quotient.sound _ relation a b h⟩

theorem quotient : IsQuotientMap q := isQuotientMap_quotient_mk'

theorem saturation (u : Set Copies) :
    q ⁻¹' (q '' u) = u ∪ Prod.snd ⁻¹' (Prod.snd '' u ∩ ball (0 : V) 1) := by
  ext x
  constructor
  · rintro ⟨y, hy, hx⟩
    obtain ⟨eq, h | h⟩ := eq_iff.mp hx
    · exact .inl (Prod.ext h eq ▸ hy)
    · exact .inr ⟨⟨y, hy, eq⟩, by simpa [mem_ball, eq] using h⟩
  · rintro (hu | ⟨⟨y, hy, he⟩, h⟩)
    · exact ⟨x, hu, rfl⟩
    · exact ⟨y, hy, eq_iff.mpr ⟨he, .inr (by simpa [mem_ball, he] using h)⟩⟩

theorem openProjection : IsOpenQuotientMap q := by
  refine ⟨quotient.surjective, quotient.continuous, ?_⟩
  intro u hu
  rw [← quotient.isCoinducing.isOpen_preimage, saturation]
  exact hu.union (((isOpenMap_snd u hu).inter isOpen_ball).preimage continuous_snd)

theorem countableBasis : SecondCountableTopology Space :=
  quotient.secondCountableTopology openProjection.isOpenMap

/-- A fibre is either a singleton or the pair over a common interior point. -/
theorem singletonsClosed : T1Space Space := by
  constructor
  intro z
  obtain ⟨x, rfl⟩ := quotient.surjective z
  rw [← quotient.isCoinducing.isClosed_preimage]
  apply Set.Finite.isClosed
  refine (Set.finite_singleton (false, x.2) |>.insert (true, x.2)).subset ?_
  rintro ⟨b, y⟩ h
  have he : y = x.2 := (eq_iff.mp h).1
  cases b <;> simp [he]

def forget : Space → V := Quotient.lift Prod.snd (fun _ _ h => h.1)

theorem contForget : Continuous forget :=
  quotient.continuous_iff.mpr continuous_snd

def includeCopy (b : Bool) (x : V) : Space := q (b,x)

theorem contCopy (b : Bool) : Continuous (includeCopy b) :=
  quotient.continuous.comp (continuous_const.prodMk continuous_id)

theorem openCopy (b : Bool) : IsOpen (range (includeCopy b)) := by
  have eq : range (includeCopy b) = q '' (({b} : Set Bool) ×ˢ (univ : Set V)) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(b,y), ⟨rfl, trivial⟩, rfl⟩
    · rintro ⟨⟨c,y⟩, ⟨hc, _⟩, rfl⟩
      change c = b at hc
      subst c
      exact ⟨y, rfl⟩
  rw [eq]
  exact openProjection.isOpenMap _ ((isOpen_discrete _).prod isOpen_univ)

noncomputable def localChart (b : Bool) : OpenPartialHomeomorph Space V where
  toFun := forget
  invFun := includeCopy b
  source := range (includeCopy b)
  target := univ
  map_source' := fun _ _ => trivial
  map_target' := fun x _ => mem_range_self x
  left_inv' := by rintro _ ⟨x, rfl⟩; rfl
  right_inv' := fun _ _ => rfl
  open_source := openCopy b
  open_target := isOpen_univ
  continuousOn_toFun := contForget.continuousOn
  continuousOn_invFun := (contCopy b).continuousOn

noncomputable instance : ChartedSpace V Space where
  atlas := range localChart
  chartAt z := localChart z.out.1
  mem_chart_source z := ⟨z.out.2, Quotient.out_eq z⟩
  chart_mem_atlas _ := mem_range_self _

instance : IsManifold (𝓡 3) ∞ Space := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨_, rfl⟩ ⟨_, rfl⟩
  exact contDiffOn_id

theorem noncompact : ¬ CompactSpace Space := by
  intro h
  apply not_compactSpace_iff.mpr (inferInstance : NoncompactSpace V)
  exact Function.Surjective.compactSpace (f := forget)
    contForget (fun x => ⟨includeCopy false x, rfl⟩)

noncomputable def scale (t : unitInterval) (x : Copies) : Copies :=
  (x.1, (1 - (t : ℝ)) • x.2)

theorem scale_ok (t : unitInterval) (x y : Copies) (h : relation.r x y) :
    q (scale t x) = q (scale t y) := by
  obtain ⟨e, h⟩ := h
  apply eq_iff.mpr
  refine ⟨congrArg (fun v : V => (1 - (t : ℝ)) • v) e, ?_⟩
  rcases h with h | h
  · exact .inl h
  · right
    change ‖(1 - (t : ℝ)) • x.2‖ < 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (unitInterval.one_minus_nonneg t)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ t.2.1)) h

noncomputable def shrink (w : unitInterval × Space) : Space :=
  Quotient.lift (fun x => q (scale w.1 x)) (scale_ok w.1) w.2

theorem contShrink : Continuous shrink := by
  have ht : IsOpenQuotientMap (id : unitInterval → unitInterval) := .id
  apply (ht.prodMap openProjection).isQuotientMap.continuous_iff.mpr
  change Continuous (fun w : unitInterval × Copies => q (scale w.1 w.2))
  refine quotient.continuous.comp ?_
  unfold scale
  fun_prop

theorem contractible : ContractibleSpace Space := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨includeCopy false 0, ⟨⟨⟨shrink, contShrink⟩, ?_, ?_⟩⟩⟩
  · intro z
    obtain ⟨x, rfl⟩ := quotient.surjective z
    change q (scale 0 x) = q x
    simp [scale]
  · intro z
    obtain ⟨x, rfl⟩ := quotient.surjective z
    change q (scale 1 x) = q (false, 0)
    simp [eq_iff, scale]

theorem notHausdorff : ¬ T2Space Space := by
  intro h
  have eq : EqOn (includeCopy false) (includeCopy true) (ball (0 : V) 1) := by
    intro x hx
    exact eq_iff.mpr ⟨rfl, .inr (by simpa [mem_ball] using hx)⟩
  obtain ⟨x, hx⟩ := exists_norm_eq V (show (0 : ℝ) ≤ 1 by norm_num)
  have hc : x ∈ closure (ball (0 : V) 1) := by
    rw [closure_ball _ one_ne_zero]
    simp [mem_closedBall, hx]
  have e := eq.closure (contCopy false) (contCopy true) hc
  have := (eq_iff.mp e).2
  simp [hx] at this

end DoubledExterior

namespace ProductTest

/-- All the extra assumptions in the newer reduction follow already. -/
theorem extra : OMA.R_mo_33841_R1_H1_R1.H1 := by
  intro N _ con noncompact
  have hinf : Infinite N := by
    refine ⟨fun h => noncompact ?_⟩
    infer_instance
  exact ⟨inferInstance, inferInstance, hinf⟩

/-- The factor inherits both separation and countability from the product. -/
theorem factorProperties {N : Type} [TopologicalSpace N]
    (e : ℝ × N ≃ₜ EuclideanSpace ℝ (Fin 4)) :
    T2Space N ∧ SecondCountableTopology N := by
  have h : IsEmbedding (fun n : N => e (0, n)) :=
    e.isEmbedding.comp (isEmbedding_prodMkRight (0 : ℝ))
  exact ⟨h.t2Space, h.secondCountableTopology⟩

/-- Recover both missing assumptions in the original problem by composing
the inverse of its product diffeomorphism with the given homeomorphism. -/
theorem originalFactorProperties
    {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (m : Nonempty (M ≃ₜ EuclideanSpace ℝ (Fin 4)))
    (d : Nonempty (Diffeomorph (𝓡 4) ((𝓘(ℝ, ℝ)).prod (𝓡 3)) M (ℝ × N) ∞)) :
    T2Space N ∧ SecondCountableTopology N := by
  obtain ⟨e⟩ := d
  obtain ⟨u⟩ := m
  exact factorProperties (e.toHomeomorph.symm.trans u)

open DoubledExterior

/-- Apply the proposed child to the explicit quotient. -/
theorem direct : ¬ OMA.R_mo_33841_R1_H1_R1.H2 := by
  intro h
  obtain ⟨hp, hc, hi⟩ := extra Space contractible noncompact
  obtain ⟨d⟩ := h Space hp hc hi contractible noncompact
  exact notHausdorff (factorProperties d.toHomeomorph).1

/-- Even adding a countable base and closed singletons to the new step
does not suffice. The missing condition is separation of distinct points. -/
theorem stronger : ¬ (∀ (N : Type) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N],
    PathConnectedSpace N → ConnectedSpace N → Infinite N →
    ContractibleSpace N → ¬ CompactSpace N →
    T1Space N → SecondCountableTopology N →
    Nonempty (Diffeomorph ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 4)
      (ℝ × N) (EuclideanSpace ℝ (Fin 4)) ∞)) := by
  intro h
  obtain ⟨hp, hc, hi⟩ := extra Space contractible noncompact
  obtain ⟨d⟩ := h Space hp hc hi contractible noncompact singletonsClosed countableBasis
  exact notHausdorff (factorProperties d.toHomeomorph).1

/-- A repair of the old split. The first premise needs to deal only with
ordinary separated, second-countable manifold factors. -/
def SeparatedProduct : Prop :=
  ∀ (N : Type) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N],
    T2Space N → SecondCountableTopology N →
    ContractibleSpace N → ¬ CompactSpace N →
    Nonempty (Diffeomorph ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 4)
      (ℝ × N) (EuclideanSpace ℝ (Fin 4)) ∞)

theorem repaired : SeparatedProduct → OMA.R_mo_33841_R1.H2 →
    type_of% @OMA.S_mo_33841.main := by
  intro product necessary M _ _ _ hm exotic N _ _ _ split
  obtain ⟨ht, hs⟩ := originalFactorProperties hm split
  obtain ⟨hc, hn⟩ := necessary M hm N split
  obtain ⟨d⟩ := product N ht hs hc hn
  obtain ⟨e⟩ := split
  exact exotic ⟨e.trans d⟩

end ProductTest

theorem OMA.disproof : ¬ (OMA.R_mo_33841_R1_H1_R1.H2) := ProductTest.direct
