import Mathlib

namespace LeftToSolve.MO242299

open scoped BigOperators

/-- Left multiplication permutes the cosets of a subgroup, regardless of normality. -/
private def cosetLeftEquiv {G : Type*} [Group G] (H : Subgroup G) (g : G) : G ⧸ H ≃ G ⧸ H where
  toFun := Quotient.map' (g * ·) (by
    intro x y h
    rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa [mul_assoc] using h)
  invFun := Quotient.map' (g⁻¹ * ·) (by
    intro x y h
    rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa [mul_assoc] using h)
  left_inv := by
    intro x
    induction x using Quotient.inductionOn
    simp [Quotient.map'_mk'']
  right_inv := by
    intro x
    induction x using Quotient.inductionOn
    simp [Quotient.map'_mk'']

/-- A relative cocycle over a subgroup of index invertible in the coefficient
field is principal, with a parameter fixed by the subgroup. -/
theorem relative_cocycle_principal {G F V : Type*} [Group G] [Finite G] [Field F]
    [AddCommGroup V] [Module F V] (H : Subgroup G) (ρ : G →* V ≃ₗ[F] V)
    (hi : (H.index : F) ≠ 0) (c : G → V)
    (hc : ∀ x y, c (x * y) = c x + ρ x (c y)) (hH : ∀ h ∈ H, c h = 0) :
    ∃ v : V, (∀ h ∈ H, ρ h v = v) ∧ ∀ g, c g = v - ρ g v := by
  classical
  let cbar : G ⧸ H → V := Quotient.lift c (by
    intro x y h
    change QuotientGroup.leftRel H x y at h
    rw [QuotientGroup.leftRel_apply] at h
    have he := hc x (x⁻¹ * y)
    rw [hH _ h, map_zero, add_zero, mul_inv_cancel_left] at he
    exact he.symm)
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  let s := ∑ q : G ⧸ H, cbar q
  let v := (H.index : F)⁻¹ • s
  have hprincipal (g : G) : c g = v - ρ g v := by
    have ht (q : G ⧸ H) : cbar (cosetLeftEquiv H g q) = c g + ρ g (cbar q) := by
      induction q using Quotient.inductionOn
      exact hc g _
    have hsum : s = (H.index : F) • c g + ρ g s := by
      calc
        s = ∑ q : G ⧸ H, cbar (cosetLeftEquiv H g q) :=
          (Equiv.sum_comp (cosetLeftEquiv H g) cbar).symm
        _ = _ := by
          simp only [ht, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
          have hmap : (∑ q : G ⧸ H, ρ g (cbar q)) = ρ g s :=
            (map_sum (ρ g).toLinearMap cbar Finset.univ).symm
          rw [hmap]
          change (Fintype.card (G ⧸ H)) • c g + ρ g s = (H.index : F) • c g + ρ g s
          rw [← Nat.cast_smul_eq_nsmul F, ← Nat.card_eq_fintype_card]
          rfl
    have hh := congrArg (fun x : V => (H.index : F)⁻¹ • x) hsum
    rw [smul_add, smul_smul, inv_mul_cancel₀ hi, one_smul, ← map_smul] at hh
    exact eq_sub_iff_add_eq.mpr hh.symm
  refine ⟨v, ?_, hprincipal⟩
  intro h hm
  have he := (hH h hm).symm.trans (hprincipal h)
  exact (sub_eq_zero.mp he.symm).symm


/-- When the stabilizer has zero fixed space, every coprime relative cocycle vanishes. -/
theorem relative_cocycle_zero_of_fixed_eq_zero {G F V : Type*}
    [Group G] [Finite G] [Field F] [AddCommGroup V] [Module F V]
    (H : Subgroup G) (ρ : G →* V ≃ₗ[F] V) (hi : (H.index : F) ≠ 0)
    (hfix : ∀ v : V, (∀ h ∈ H, ρ h v = v) → v = 0)
    (c : G → V) (hc : ∀ x y, c (x * y) = c x + ρ x (c y)) (hH : ∀ h ∈ H, c h = 0) :
    c = 0 := by
  obtain ⟨v, hv, he⟩ := relative_cocycle_principal H ρ hi c hc hH
  funext g
  simp [he, hfix v hv]

/-- With trivial bottom action and zero ambient fixed space, principal
parameters are in bijection with relative cocycles. -/
noncomputable def relative_cocycle_equiv_of_trivial_bottom {G F V : Type*}
    [Group G] [Finite G] [Field F] [AddCommGroup V] [Module F V]
    (H : Subgroup G) (ρ : G →* V ≃ₗ[F] V) (hi : (H.index : F) ≠ 0)
    (hH : ∀ h ∈ H, ∀ v : V, ρ h v = v)
    (hfix : ∀ v : V, (∀ g, ρ g v = v) → v = 0) :
    V ≃ {c : G → V // (∀ x y, c (x * y) = c x + ρ x (c y)) ∧ ∀ h ∈ H, c h = 0} := by
  let f (v : V) :
      {c : G → V // (∀ x y, c (x * y) = c x + ρ x (c y)) ∧ ∀ h ∈ H, c h = 0} :=
    ⟨fun g => v - ρ g v, by
      constructor
      · intro x y
        change v - ρ (x * y) v = (v - ρ x v) + ρ x (v - ρ y v)
        rw [map_mul, LinearEquiv.mul_apply, map_sub]
        abel
      · intro h hh
        change v - ρ h v = 0
        rw [hH h hh, sub_self]⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro v w he
    have hc (g : G) : v - ρ g v = w - ρ g w :=
      congrArg (fun c => c.val g) he
    have hz : v - w = 0 := hfix _ (fun g => by
      have h := hc g
      rw [map_sub]
      have hz := congrArg (fun z : V => z + ρ g v - w) h
      calc
        _ = (w - ρ g w) + ρ g v - w := by abel
        _ = (v - ρ g v) + ρ g v - w := hz.symm
        _ = _ := by abel)
    exact sub_eq_zero.mp hz
  · intro c
    obtain ⟨v, _, he⟩ := relative_cocycle_principal H ρ hi c.val c.property.1 c.property.2
    exact ⟨v, Subtype.ext (funext fun g => (he g).symm)⟩


/-- The multiplicative form of a linear action, for use in a semidirect product. -/
def linearActionMulAut {G F V : Type*} [Group G] [Field F] [AddCommGroup V] [Module F V]
    (ρ : G →* V ≃ₗ[F] V) : G →* MulAut (Multiplicative V) where
  toFun g :=
    { toEquiv := (ρ g).toEquiv
      map_mul' := fun x y => (ρ g).map_add x y }
  map_one' := by
    ext x
    change ρ 1 (Multiplicative.toAdd x) = Multiplicative.toAdd x
    simp [id]
  map_mul' g h := by
    ext x
    change ρ (g * h) (Multiplicative.toAdd x) = ρ g (ρ h (Multiplicative.toAdd x))
    rw [map_mul, LinearEquiv.mul_apply]

abbrev RelativeCocycles {G F V : Type*}
    [Group G] [Field F] [AddCommGroup V] [Module F V]
    (H : Subgroup G) (ρ : G →* V ≃ₗ[F] V) :=
  {c : G → V // (∀ x y, c (x * y) = c x + ρ x (c y)) ∧ ∀ h ∈ H, c h = 0}

private abbrev SplitComplements {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (H : Subgroup G) (ρ : G →* V ≃ₗ[F] V) :=
  {K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G) //
    Function.Bijective (SemidirectProduct.rightHom ∘ K.subtype) ∧
      ∀ h ∈ H, SemidirectProduct.inr h ∈ K}

private def cocycleSection {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] {H : Subgroup G} {ρ : G →* V ≃ₗ[F] V}
    (c : RelativeCocycles H ρ) : G →* Multiplicative V ⋊[linearActionMulAut ρ] G where
  toFun g := ⟨Multiplicative.ofAdd (c.val g), g⟩
  map_one' := by
    apply SemidirectProduct.ext
    · exact c.property.2 1 H.one_mem
    · rfl
  map_mul' g h := by
    apply SemidirectProduct.ext
    · exact c.property.1 g h
    · rfl

private noncomputable def complementSection {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] {H : Subgroup G} {ρ : G →* V ≃ₗ[F] V}
    (K : SplitComplements H ρ) : G →* Multiplicative V ⋊[linearActionMulAut ρ] G :=
  K.val.subtype.comp (MulEquiv.ofBijective
    (SemidirectProduct.rightHom.comp K.val.subtype) K.property.1).symm.toMonoidHom

private theorem complementSection_right {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] {H : Subgroup G} {ρ : G →* V ≃ₗ[F] V}
    (K : SplitComplements H ρ) (g : G) : (complementSection K g).right = g :=
  (MulEquiv.ofBijective (SemidirectProduct.rightHom.comp K.val.subtype)
    K.property.1).apply_symm_apply g

private theorem complementSection_mem {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] {H : Subgroup G} {ρ : G →* V ≃ₗ[F] V}
    (K : SplitComplements H ρ) (g : G) : complementSection K g ∈ K.val :=
  ((MulEquiv.ofBijective (SemidirectProduct.rightHom.comp K.val.subtype)
    K.property.1).symm g).property

private theorem complementSection_unique {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] {H : Subgroup G} {ρ : G →* V ≃ₗ[F] V}
    (K : SplitComplements H ρ) {x : Multiplicative V ⋊[linearActionMulAut ρ] G}
    (hx : x ∈ K.val) : complementSection K x.right = x := by
  have he : (⟨complementSection K x.right, complementSection_mem K x.right⟩ : K.val) = ⟨x, hx⟩ :=
    K.property.1.injective (complementSection_right K x.right)
  exact congrArg Subtype.val he

private def cocycleComplement {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] {H : Subgroup G} {ρ : G →* V ≃ₗ[F] V}
    (c : RelativeCocycles H ρ) : SplitComplements H ρ :=
    ⟨(cocycleSection c).range, by
      constructor
      · constructor
        · intro x y h
          apply Subtype.ext
          obtain ⟨u, hu⟩ := x.property
          obtain ⟨v, hv⟩ := y.property
          have hr : x.val.right = y.val.right := h
          have huv : u = v := (congrArg SemidirectProduct.right hu).trans
            (hr.trans (congrArg SemidirectProduct.right hv).symm)
          exact hu.symm.trans (huv ▸ hv)
        · intro g
          exact ⟨⟨cocycleSection c g, ⟨g, rfl⟩⟩, rfl⟩
      · intro h hh
        refine ⟨h, SemidirectProduct.ext ?_ rfl⟩
        exact c.property.2 h hh⟩

/-- Complements to the module in a split extension that contain the canonical
bottom subgroup are exactly the graphs of the relative cocycles. -/
noncomputable def splitComplementsEquivCocycles {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (H : Subgroup G) (ρ : G →* V ≃ₗ[F] V) :
    SplitComplements H ρ ≃ RelativeCocycles H ρ where
  toFun K :=
    ⟨fun g => Multiplicative.toAdd (complementSection K g).left, by
      constructor
      · intro x y
        have he := congrArg SemidirectProduct.left ((complementSection K).map_mul x y)
        rw [SemidirectProduct.mul_left, complementSection_right K x] at he
        exact he
      · intro h hh
        have he := complementSection_unique K (K.property.2 h hh)
        exact congrArg (fun x => Multiplicative.toAdd x.left) he⟩
  invFun := cocycleComplement
  left_inv K := by
    apply Subtype.ext
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      have he : (⟨(complementSection K g).left, g⟩ :
          Multiplicative V ⋊[linearActionMulAut ρ] G) = complementSection K g :=
        SemidirectProduct.ext rfl (complementSection_right K g).symm
      change (⟨(complementSection K g).left, g⟩ :
        Multiplicative V ⋊[linearActionMulAut ρ] G) ∈ K.val
      rw [he]
      exact complementSection_mem K g
    · intro hx
      refine ⟨x.right, SemidirectProduct.ext ?_ rfl⟩
      change (complementSection K x.right).left = x.left
      exact congrArg SemidirectProduct.left (complementSection_unique K hx)
  right_inv c := by
    apply Subtype.ext
    funext g
    have he := complementSection_unique (cocycleComplement c)
      (x := cocycleSection c g) ⟨g, rfl⟩
    exact congrArg (fun x => Multiplicative.toAdd x.left) he


/-- In a surjective fiber above a prime-order kernel, either the subgroup is
the whole preimage or the projection restricts to a bijection. -/
theorem top_or_bijective_of_prime_kernel {E G : Type*} [Group E] [Group G]
    (f : E →* G) {p : ℕ} (hp : p.Prime) (hker : Nat.card f.ker = p)
    (K : Subgroup E) (hs : Function.Surjective (f.comp K.subtype)) :
    K = ⊤ ∨ Function.Bijective (f.comp K.subtype) := by
  by_cases hk : f.ker ≤ K
  · apply Or.inl
    apply top_unique
    intro x _
    obtain ⟨y, hy⟩ := hs (f x)
    have hxy : x * (y : E)⁻¹ ∈ f.ker := by
      change f (x * (y : E)⁻¹) = 1
      change f (y : E) = f x at hy
      rw [map_mul, map_inv, hy, mul_inv_cancel]
    simpa using K.mul_mem (hk hxy) y.property
  · apply Or.inr
    refine ⟨?_, hs⟩
    let : Finite f.ker := Nat.finite_of_card_ne_zero (hker.symm ▸ hp.ne_zero)
    have hd := Subgroup.card_dvd_of_le (show K ⊓ f.ker ≤ f.ker from inf_le_right)
    rw [hker] at hd
    have hdis : Disjoint K f.ker := by
      obtain h1 | h2 := (Nat.dvd_prime hp).mp hd
      · exact disjoint_iff.mpr (Subgroup.card_eq_one.mp h1)
      · have he : K ⊓ f.ker = f.ker :=
          Subgroup.eq_of_le_of_card_ge inf_le_right (hker.trans h2.symm).le
        exact False.elim (hk (he.symm.le.trans inf_le_left))
    intro x y he
    apply Subtype.ext
    have hxy : (x : E) * (y : E)⁻¹ ∈ f.ker := by
      change f ((x : E) * (y : E)⁻¹) = 1
      change f (x : E) = f (y : E) at he
      rw [map_mul, map_inv, he, mul_inv_cancel]
    have hone := Subgroup.disjoint_def.mp hdis (K.mul_mem x.property (K.inv_mem y.property)) hxy
    exact mul_inv_eq_one.mp hone

private abbrev FullProjection {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (H : Subgroup G) (ρ : G →* V ≃ₗ[F] V) :=
  {K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G) //
    Function.Surjective (SemidirectProduct.rightHom ∘ K.subtype) ∧
      ∀ h ∈ H, SemidirectProduct.inr h ∈ K}

/-- Over the full split quotient of a prime-order module there is one top
subgroup in addition to the complements. -/
noncomputable def splitFullProjectionEquiv {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (H : Subgroup G) (ρ : G →* V ≃ₗ[F] V)
    {p : ℕ} (hp : p.Prime) (hV : Nat.card V = p) :
    Option (SplitComplements H ρ) ≃ FullProjection H ρ := by
  classical
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let q : E →* G := SemidirectProduct.rightHom
  let n : Multiplicative V →* E := SemidirectProduct.inl
  have hn : n.range = q.ker := SemidirectProduct.range_inl_eq_ker_rightHom
  have hker : Nat.card q.ker = p := by
    rw [← hn]
    exact (Nat.card_congr (Equiv.ofBijective n.rangeRestrict
      ⟨fun _ _ h => SemidirectProduct.inl_injective (congrArg Subtype.val h),
        n.rangeRestrict_surjective⟩)).symm.trans hV
  let top : FullProjection H ρ :=
    ⟨⊤, ⟨fun g => ⟨⟨SemidirectProduct.inr g, Subgroup.mem_top _⟩, rfl⟩,
      fun _ _ => Subgroup.mem_top _⟩⟩
  let f : Option (SplitComplements H ρ) → FullProjection H ρ
    | none => top
    | some K => ⟨K.val, K.property.1.surjective, K.property.2⟩
  have hnot (K : SplitComplements H ρ) : K.val ≠ ⊤ := by
    intro he
    have hall : q.ker ≤ (⊥ : Subgroup E) := by
      intro x hx
      have hxK : x ∈ K.val := he.symm ▸ Subgroup.mem_top x
      have h := K.property.1.injective (a₁ := ⟨x, hxK⟩) (a₂ := ⟨1, K.val.one_mem⟩)
        (by change q x = q 1; simpa using hx)
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val h)
    have h := congrArg (fun S : Subgroup E => Nat.card S) (bot_unique hall)
    rw [hker, Subgroup.card_bot] at h
    exact hp.ne_one h
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro (_ | K) (_ | L) he
    · rfl
    · exact (hnot L (congrArg (fun J : FullProjection H ρ => J.val) he).symm).elim
    · exact (hnot K (congrArg (fun J : FullProjection H ρ => J.val) he)).elim
    · exact congrArg some (Subtype.ext (congrArg (fun J : FullProjection H ρ => J.val) he))
  · intro K
    rcases top_or_bijective_of_prime_kernel q hp hker K.val K.property.1 with h | h
    · exact ⟨none, Subtype.ext h.symm⟩
    · exact ⟨some ⟨K.val, h, K.property.2⟩, rfl⟩


private theorem scalar_apply_eq_mul {F : Type*} [Field F] (e : F ≃ₗ[F] F) (x : F) :
    e x = x * e 1 := by
  calc
    e x = e (x • (1 : F)) := by simp
    _ = x * e 1 := e.map_smul x 1

private theorem scalar_fixed_eq_zero {F : Type*} [Field F] {e : F ≃ₗ[F] F}
    (hne : e ≠ 1) {v : F} (hv : e v = v) : v = 0 := by
  by_contra hv0
  have h1 : e 1 = 1 := mul_left_cancel₀ hv0
    ((scalar_apply_eq_mul e v).symm.trans (hv.trans (mul_one v).symm))
  apply hne
  ext x
  change e x = x
  rw [scalar_apply_eq_mul, h1, mul_one]

open Classical in
/-- At coprime relative index, the full fiber of a prime scalar layer has
\(p+1\) subgroups for an active quotient and trivial bottom action, and two otherwise. -/
theorem scalar_full_projection_card {G F : Type*} [Group G] [Finite G] [Field F] [Finite F]
    (H : Subgroup G) (ρ : G →* F ≃ₗ[F] F) {p : ℕ} (hp : p.Prime)
    (hF : Nat.card F = p) (hi : (H.index : F) ≠ 0) :
    Nat.card (FullProjection H ρ) =
      if (∀ h ∈ H, ρ h = 1) ∧ (∃ g, ρ g ≠ 1) then p + 1 else 2 := by
  classical
  let : Fintype (RelativeCocycles H ρ) := Fintype.ofFinite _
  have hopt : Nat.card (Option (SplitComplements H ρ)) = Nat.card (RelativeCocycles H ρ) + 1 := by
    have he := Nat.card_congr (Equiv.optionCongr (splitComplementsEquivCocycles H ρ))
    rw [he]
    simp [Nat.card_eq_fintype_card]
  rw [← Nat.card_congr (splitFullProjectionEquiv H ρ hp hF), hopt]
  by_cases h : (∀ h ∈ H, ρ h = 1) ∧ (∃ g, ρ g ≠ 1)
  · rw [if_pos h]
    obtain ⟨hb, g, hg⟩ := h
    have e := relative_cocycle_equiv_of_trivial_bottom H ρ hi
      (fun x hx v => by rw [hb x hx]; rfl)
      (fun v hv => scalar_fixed_eq_zero hg (hv g))
    rw [← Nat.card_congr e, hF]
  · rw [if_neg h]
    have hz (c : RelativeCocycles H ρ) : c.val = 0 := by
      by_cases hg : ∃ g, ρ g ≠ 1
      · have hb : ¬ ∀ x ∈ H, ρ x = 1 := fun hb => h ⟨hb, hg⟩
        push Not at hb
        obtain ⟨x, hx, hx'⟩ := hb
        exact relative_cocycle_zero_of_fixed_eq_zero H ρ hi
          (fun v hv => scalar_fixed_eq_zero hx' (hv x hx)) c.val c.property.1 c.property.2
      · have htriv (g : G) : ρ g = 1 := by
          by_contra hg'
          exact hg ⟨g, hg'⟩
        obtain ⟨v, _, he⟩ := relative_cocycle_principal H ρ hi c.val c.property.1 c.property.2
        funext g
        simp [he, htriv, id]
    let e : RelativeCocycles H ρ ≃ Unit := Equiv.ofBijective (fun _ => ()) ⟨
      fun x y _ => Subtype.ext ((hz x).trans (hz y).symm),
      fun _ => ⟨⟨0, by simp⟩, rfl⟩⟩
    rw [Nat.card_congr e, Nat.card_unique]


private def restrictSplit {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (ρ : G →* V ≃ₗ[F] V) (J : Subgroup G) :
    (Multiplicative V ⋊[linearActionMulAut (ρ.comp J.subtype)] J) →*
      (Multiplicative V ⋊[linearActionMulAut ρ] G) where
  toFun x := ⟨x.left, x.right.val⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem restrictSplit_injective {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (ρ : G →* V ≃ₗ[F] V) (J : Subgroup G) :
    Function.Injective (restrictSplit ρ J) := by
  intro x y he
  have hl : x.left = y.left :=
    congrArg (fun z : Multiplicative V ⋊[linearActionMulAut ρ] G => z.left) he
  have hr : x.right.val = y.right.val :=
    congrArg (fun z : Multiplicative V ⋊[linearActionMulAut ρ] G => z.right) he
  exact SemidirectProduct.ext hl (Subtype.ext hr)

private abbrev SplitFiber {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (H J : Subgroup G) (ρ : G →* V ≃ₗ[F] V) :=
  {K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G) //
    K.map SemidirectProduct.rightHom = J ∧ ∀ h ∈ H, SemidirectProduct.inr h ∈ K}

/-- Restricting the semidirect product to the preimage of a quotient subgroup
identifies its fiber with the subgroups having full projection there. -/
noncomputable def splitFiberEquivFullProjection {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (H J : Subgroup G) (hHJ : H ≤ J)
    (ρ : G →* V ≃ₗ[F] V) :
    SplitFiber H J ρ ≃ FullProjection (H.subgroupOf J) (ρ.comp J.subtype) := by
  let i := restrictSplit ρ J
  let f (K : SplitFiber H J ρ) : FullProjection (H.subgroupOf J) (ρ.comp J.subtype) :=
    ⟨K.val.comap i, by
      constructor
      · intro j
        have hj : j.val ∈ K.val.map SemidirectProduct.rightHom := by
          rw [K.property.1]
          exact j.property
        obtain ⟨x, hx, he⟩ := hj
        have hx' : x.right = j.val := he
        let z : Multiplicative V ⋊[linearActionMulAut (ρ.comp J.subtype)] J := ⟨x.left, j⟩
        have hz : i z = x := SemidirectProduct.ext rfl hx'.symm
        exact ⟨⟨z, (congrArg (fun y => y ∈ K.val) hz).mpr hx⟩, rfl⟩
      · intro h hh
        exact K.property.2 h.val hh⟩
  let g (K : FullProjection (H.subgroupOf J) (ρ.comp J.subtype)) : SplitFiber H J ρ :=
    ⟨K.val.map i, by
      constructor
      · apply le_antisymm
        · intro x hx
          obtain ⟨y, ⟨z, _, rfl⟩, rfl⟩ := hx
          exact z.right.property
        · intro x hx
          obtain ⟨z, hz⟩ := K.property.1 (⟨x, hx⟩ : J)
          exact ⟨i z.val, ⟨z.val, z.property, rfl⟩, congrArg Subtype.val hz⟩
      · intro h hh
        let j : J := ⟨h, hHJ hh⟩
        exact ⟨SemidirectProduct.inr j, K.property.2 j hh, rfl⟩⟩
  refine ⟨f, g, ?_, ?_⟩
  · intro K
    apply Subtype.ext
    apply le_antisymm
    · exact Subgroup.map_comap_le _ _
    · intro x hx
      have hright : x.right ∈ J := by
        have hy : x.right ∈ K.val.map SemidirectProduct.rightHom := ⟨x, hx, rfl⟩
        exact (congrArg (fun S : Subgroup G => x.right ∈ S) K.property.1).mp hy
      exact ⟨⟨x.left, ⟨x.right, hright⟩⟩, hx,
        SemidirectProduct.ext rfl rfl⟩
  · intro K
    apply Subtype.ext
    exact Subgroup.comap_map_eq_self_of_injective (restrictSplit_injective ρ J) _

open Classical in
/-- The scalar count over each quotient subgroup, with the detected action
described inside that subgroup. -/
theorem scalar_split_fiber_card {G F : Type*} [Group G] [Finite G] [Field F] [Finite F]
    (H J : Subgroup G) (hHJ : H ≤ J) (ρ : G →* F ≃ₗ[F] F)
    {p : ℕ} (hp : p.Prime) (hF : Nat.card F = p) (hi : (H.relIndex J : F) ≠ 0) :
    Nat.card (SplitFiber H J ρ) =
      if (∀ h ∈ H, ρ h = 1) ∧ (∃ g ∈ J, ρ g ≠ 1) then p + 1 else 2 := by
  classical
  rw [Nat.card_congr (splitFiberEquivFullProjection H J hHJ ρ),
    scalar_full_projection_card (H.subgroupOf J) (ρ.comp J.subtype) hp hF hi]
  have hbot : (∀ h ∈ H.subgroupOf J, (ρ.comp J.subtype) h = 1) ↔
      (∀ h ∈ H, ρ h = 1) := by
    constructor
    · intro h x hx
      exact h (⟨x, hHJ hx⟩ : J) hx
    · intro h x hx
      exact h x.val hx
  have htop : (∃ g : J, (ρ.comp J.subtype) g ≠ 1) ↔ (∃ g ∈ J, ρ g ≠ 1) := by
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g.val, g.property, hg⟩
    · rintro ⟨g, hg, heg⟩
      exact ⟨⟨g, hg⟩, heg⟩
  simp only [hbot, htop]


open Classical in
/-- The order-independent count in a split prime scalar extension is the
sum of the exact fibers over the quotient interval. -/
theorem scalar_split_interval_card {G F : Type*} [Group G] [Finite G] [Field F] [Finite F]
    (H : Subgroup G) [Fintype {J : Subgroup G // H ≤ J}] (ρ : G →* F ≃ₗ[F] F)
    {p : ℕ} (hp : p.Prime) (hF : Nat.card F = p)
    (hi : ∀ J : Subgroup G, H ≤ J → (H.relIndex J : F) ≠ 0) :
    Nat.card {K : Subgroup (Multiplicative F ⋊[linearActionMulAut ρ] G) //
        ∀ h ∈ H, SemidirectProduct.inr h ∈ K} =
      ∑ J : {J : Subgroup G // H ≤ J},
        if (∀ h ∈ H, ρ h = 1) ∧ (∃ g ∈ J.val, ρ g ≠ 1) then p + 1 else 2 := by
  classical
  let E := Multiplicative F ⋊[linearActionMulAut ρ] G
  let : Finite E := Finite.of_equiv (Multiplicative F × G) SemidirectProduct.equivProd.symm
  let A := {K : Subgroup E // ∀ h ∈ H, SemidirectProduct.inr h ∈ K}
  let B := {J : Subgroup G // H ≤ J}
  let f (K : A) : B :=
    ⟨K.val.map SemidirectProduct.rightHom, fun g hg =>
      ⟨SemidirectProduct.inr g, K.property g hg, rfl⟩⟩
  have hfiber (J : B) : Nat.card {K // f K = J} = Nat.card (SplitFiber H J.val ρ) := by
    let e : {K // f K = J} ≃ SplitFiber H J.val ρ :=
      { toFun := fun K => ⟨K.val.val, congrArg (fun j : B => j.val) K.property,
          K.val.property⟩
        invFun := fun K => ⟨⟨K.val, K.property.2⟩, Subtype.ext K.property.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Nat.card_congr e
  change Nat.card A = _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro J _
  rw [hfiber, scalar_split_fiber_card H J.val J.property ρ hp hF (hi J.val J.property)]


/-- A nontrivial prime-order character trivial on the bottom detects exactly
the overgroups whose relative index contains that prime, if its square is absent. -/
theorem character_detects_relIndex {G C : Type*} [Group G] [Group C] [Finite C]
    {p : ℕ} (hp : p.Prime) (hC : Nat.card C = p)
    (χ : G →* C) (hχ : Function.Surjective χ)
    (H J : Subgroup G) (hHJ : H ≤ J) (hH : H ≤ χ.ker)
    (hs : ¬ p ^ 2 ∣ H.index) :
    (∃ j ∈ J, χ j ≠ 1) ↔ p ∣ H.relIndex J := by
  classical
  have hker : χ.ker.index = p := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hχ, Subgroup.card_top, hC]
  constructor
  · rintro ⟨j, hj, hj'⟩
    let ψ := χ.comp J.subtype
    have hr : Nat.card ψ.range = p := by
      have hd := Subgroup.card_dvd_of_le (show ψ.range ≤ ⊤ from le_top)
      rw [Subgroup.card_top, hC] at hd
      obtain h1 | h2 := (Nat.dvd_prime hp).mp hd
      · have hb := Subgroup.card_eq_one.mp h1
        have hx : χ j ∈ ψ.range := ⟨⟨j, hj⟩, rfl⟩
        rw [hb] at hx
        exact (hj' (Subgroup.mem_bot.mp hx)).elim
      · exact h2
    have hk : H.subgroupOf J ≤ ψ.ker := fun _ h => hH h
    have hd := Subgroup.index_dvd_of_le hk
    rwa [Subgroup.index_ker, hr] at hd
  · intro hd
    by_contra! h
    have hjk : J ≤ χ.ker := fun j hj => h j hj
    have he := Subgroup.relIndex_mul_relIndex H J χ.ker hHJ hjk
    have hdiv : H.relIndex J ∣ H.relIndex χ.ker := dvd_of_mul_right_eq _ he
    have hmul := Subgroup.relIndex_mul_index hH
    rw [hker] at hmul
    exact hs (by
      rw [← hmul, pow_two]
      exact Nat.mul_dvd_mul_right (hd.trans hdiv) p)


/-- A prime dividing a cyclic image order gives a surjective quotient
character that kills the kernel of the original character. -/
theorem prime_character_of_cyclic_image {G C : Type*} [Group G] [Group C] [Finite C]
    (hcyc : IsCyclic C) (χ : G →* C) (hχ : Function.Surjective χ)
    {s : ℕ} (hs : s ∣ Nat.card C) :
    ∃ ψ : G →* Multiplicative (ZMod s), Function.Surjective ψ ∧ χ.ker ≤ ψ.ker := by
  let e := (zmodCyclicMulEquiv hcyc).symm
  let r : Multiplicative (ZMod (Nat.card C)) →* Multiplicative (ZMod s) :=
    (ZMod.castHom hs (ZMod s)).toAddMonoidHom.toMultiplicative
  have hr : Function.Surjective r := ZMod.castHom_surjective hs
  let ψ : G →* Multiplicative (ZMod s) := r.comp (e.toMonoidHom.comp χ)
  have hψ : Function.Surjective ψ := hr.comp (e.surjective.comp hχ)
  refine ⟨ψ, hψ, ?_⟩
  intro g hg
  change r (e (χ g)) = 1
  change χ g = 1 at hg
  rw [hg, map_one, map_one]

/-- A nontrivial image above the bottom supplies a prime dividing both
the image order and the relative index, with no squarefree assumption. -/
theorem character_prime_dvd_relIndex_of_nontrivial {G C : Type*} [Group G] [Group C] [Finite C]
    (χ : G →* C) (H J : Subgroup G) (hH : H ≤ χ.ker)
    (hJ : ∃ j ∈ J, χ j ≠ 1) :
    ∃ s : ℕ, s.Prime ∧ s ∣ Nat.card C ∧ s ∣ H.relIndex J := by
  obtain ⟨j, hj, hj'⟩ := hJ
  let ψ := χ.comp J.subtype
  have hr : Nat.card ψ.range ≠ 1 := by
    intro h1
    have hb := Subgroup.card_eq_one.mp h1
    have hx : χ j ∈ ψ.range := ⟨⟨j, hj⟩, rfl⟩
    rw [hb] at hx
    exact hj' (Subgroup.mem_bot.mp hx)
  obtain ⟨s, hp, hd⟩ := Nat.exists_prime_and_dvd hr
  have hC := Subgroup.card_dvd_of_le (show ψ.range ≤ ⊤ from le_top)
  rw [Subgroup.card_top] at hC
  have hHK : H.subgroupOf J ≤ ψ.ker := fun _ h => hH h
  have hidx := Subgroup.index_dvd_of_le hHK
  rw [Subgroup.index_ker] at hidx
  exact ⟨s, hp, hd.trans hC, hd.trans hidx⟩

/-- For a cyclic image trivial on the bottom, activity over a squarefree
relative interval is detected by a prime dividing the image order, provided
no square of an image prime divides the bottom index. -/
theorem cyclic_image_detects_relIndex_of_image_primes {G C : Type*} [Group G] [Group C] [Finite C]
    (hcyc : IsCyclic C) (χ : G →* C) (hχ : Function.Surjective χ)
    (H J : Subgroup G) (hHJ : H ≤ J) (hH : H ≤ χ.ker)
    (hs : ∀ s : ℕ, s.Prime → s ∣ Nat.card C → ¬ s ^ 2 ∣ H.index) :
    (∃ j ∈ J, χ j ≠ 1) ↔
      ∃ s : ℕ, s.Prime ∧ s ∣ Nat.card C ∧ s ∣ H.relIndex J := by
  constructor
  · exact character_prime_dvd_relIndex_of_nontrivial χ H J hH
  · rintro ⟨s, hp, hC, hJ⟩
    let : Fact s.Prime := ⟨hp⟩
    obtain ⟨ψ, hψ, hψker⟩ := prime_character_of_cyclic_image hcyc χ hχ hC
    have hb : H ≤ ψ.ker := hH.trans hψker
    have hcard : Nat.card (Multiplicative (ZMod s)) = s := by
      change Nat.card (ZMod s) = s
      rw [Nat.card_eq_fintype_card, ZMod.card]
    have hsq := hs s hp hC
    obtain ⟨j, hj, hj'⟩ :=
      (character_detects_relIndex hp hcard ψ hψ H J hHJ hb hsq).mpr hJ
    exact ⟨j, hj, fun he => hj' (hψker (show j ∈ χ.ker from he))⟩


/-- For a cyclic image trivial on the bottom, activity over a squarefree
relative interval is exactly detection of a prime dividing the image order. -/
theorem cyclic_image_detects_relIndex {G C : Type*} [Group G] [Group C] [Finite C]
    (hcyc : IsCyclic C) (χ : G →* C) (hχ : Function.Surjective χ)
    (H J : Subgroup G) (hHJ : H ≤ J) (hH : H ≤ χ.ker)
    (hs : Squarefree H.index) :
    (∃ j ∈ J, χ j ≠ 1) ↔
      ∃ s : ℕ, s.Prime ∧ s ∣ Nat.card C ∧ s ∣ H.relIndex J := by
  apply cyclic_image_detects_relIndex_of_image_primes hcyc χ hχ H J hHJ hH
  intro s hp _ he
  exact hp.ne_one (Nat.isUnit_iff.mp (hs s (by simpa [pow_two] using he)))

private noncomputable def scalarUnit (F : Type*) [Field F] : (F ≃ₗ[F] F) →* Fˣ where
  toFun e := Units.mk0 (e 1) fun h => one_ne_zero (e.injective (h.trans e.map_zero.symm))
  map_one' := by
    apply Units.ext
    rfl
  map_mul' e f := by
    apply Units.ext
    change e (f 1) = e 1 * f 1
    rw [scalar_apply_eq_mul e (f 1), mul_comm]

private theorem scalarUnit_injective (F : Type*) [Field F] : Function.Injective (scalarUnit F) := by
  intro e f he
  have h : e 1 = f 1 := congrArg (fun u : Fˣ => (u : F)) he
  ext x
  simp only [scalar_apply_eq_mul e x, scalar_apply_eq_mul f x, h]

/-- The order of a prime-field scalar image divides the field's unit order. -/
theorem prime_scalar_image_dvd_units {G : Type*} [Group G]
    {p : ℕ} [Fact p.Prime] (ρ : G →* ZMod p ≃ₗ[ZMod p] ZMod p) :
    Nat.card ρ.range ∣ p - 1 := by
  have hd := Subgroup.card_dvd_of_injective ((scalarUnit (ZMod p)).comp ρ.range.subtype)
    ((scalarUnit_injective (ZMod p)).comp Subtype.coe_injective)
  rwa [Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units_eq_totient,
    Nat.totient_prime Fact.out] at hd

/-- The image of a prime-field scalar action is cyclic. -/
theorem prime_scalar_image_isCyclic {G : Type*} [Group G]
    {p : ℕ} [Fact p.Prime] (ρ : G →* ZMod p ≃ₗ[ZMod p] ZMod p) :
    IsCyclic ρ.range :=
  isCyclic_of_injective ((scalarUnit (ZMod p)).comp ρ.range.subtype)
    ((scalarUnit_injective (ZMod p)).comp Subtype.coe_injective)

/-- A scalar action trivial on the bottom detects an overgroup through
the shared prime divisors of its image order and the relative index. -/
theorem scalar_image_detects_relIndex {G F : Type*} [Group G] [Finite G] [Field F] [Finite F]
    (H J : Subgroup G) (hHJ : H ≤ J) (ρ : G →* F ≃ₗ[F] F)
    (hH : ∀ h ∈ H, ρ h = 1) (hs : Squarefree H.index) :
    (∃ g ∈ J, ρ g ≠ 1) ↔
      ∃ s : ℕ, s.Prime ∧ s ∣ Nat.card ρ.range ∧ s ∣ H.relIndex J := by
  let : Finite ρ.range := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  have hcyc : IsCyclic ρ.range :=
    isCyclic_of_injective ((scalarUnit F).comp ρ.range.subtype)
      ((scalarUnit_injective F).comp Subtype.coe_injective)
  have hker : H ≤ ρ.rangeRestrict.ker := by
    intro x hx
    apply Subtype.ext
    exact hH x hx
  have he := cyclic_image_detects_relIndex hcyc ρ.rangeRestrict ρ.rangeRestrict_surjective
    H J hHJ hker hs
  have hcond : (∃ g ∈ J, ρ g ≠ 1) ↔ (∃ g ∈ J, ρ.rangeRestrict g ≠ 1) := by
    constructor
    · rintro ⟨g, hg, hneq⟩
      exact ⟨g, hg, fun h => hneq (congrArg Subtype.val h)⟩
    · rintro ⟨g, hg, hneq⟩
      exact ⟨g, hg, fun h => hneq (Subtype.ext h)⟩
  exact hcond.trans he

/-- The prime marks of a scalar action are realized by quotient characters
that are trivial on the bottom. -/
theorem prime_character_of_scalar_image {G F : Type*} [Group G] [Finite G]
    [Field F] [Finite F] (H : Subgroup G) (ρ : G →* F ≃ₗ[F] F)
    (hH : ∀ h ∈ H, ρ h = 1) {s : ℕ} (hs : s ∣ Nat.card ρ.range) :
    ∃ ψ : G →* Multiplicative (ZMod s), Function.Surjective ψ ∧ ∀ h ∈ H, ψ h = 1 := by
  let : Finite ρ.range := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  have hcyc : IsCyclic ρ.range :=
    isCyclic_of_injective ((scalarUnit F).comp ρ.range.subtype)
      ((scalarUnit_injective F).comp Subtype.coe_injective)
  obtain ⟨ψ, hψ, hker⟩ := prime_character_of_cyclic_image hcyc ρ.rangeRestrict
    ρ.rangeRestrict_surjective hs
  exact ⟨ψ, hψ, fun h hh => hker (show h ∈ ρ.rangeRestrict.ker from Subtype.ext (hH h hh))⟩

open Classical in
/-- In the squarefree, bottom-trivial case the split count is a sum of
weights depending only on the marked relative prime divisors. -/
theorem scalar_split_marked_interval_card {G F : Type*} [Group G] [Finite G] [Field F] [Finite F]
    (H : Subgroup G) [Fintype {J : Subgroup G // H ≤ J}] (ρ : G →* F ≃ₗ[F] F)
    {p : ℕ} (hp : p.Prime) (hF : Nat.card F = p) (hH : ∀ h ∈ H, ρ h = 1)
    (hs : Squarefree H.index)
    (hi : ∀ J : Subgroup G, H ≤ J → (H.relIndex J : F) ≠ 0) :
    Nat.card {K : Subgroup (Multiplicative F ⋊[linearActionMulAut ρ] G) //
        ∀ h ∈ H, SemidirectProduct.inr h ∈ K} =
      ∑ J : {J : Subgroup G // H ≤ J},
        if (∃ s : ℕ, s.Prime ∧ s ∣ Nat.card ρ.range ∧ s ∣ H.relIndex J.val)
        then p + 1 else 2 := by
  classical
  rw [scalar_split_interval_card H ρ hp hF hi]
  apply Finset.sum_congr rfl
  intro J _
  have hcases := (and_iff_right hH).trans (scalar_image_detects_relIndex H J.val J.property ρ hH hs)
  by_cases hx : ∃ s : ℕ, s.Prime ∧ s ∣ Nat.card ρ.range ∧ s ∣ H.relIndex J.val
  · rw [if_pos hx, if_pos (hcases.mpr hx)]
  · rw [if_neg hx, if_neg (fun h => hx (hcases.mp h))]


/-- The canonical bottom in the split linear extension has the quotient index
multiplied by the order of the module. -/
theorem split_bottom_index {G F V : Type*} [Group G] [Finite G]
    [Field F] [AddCommGroup V] [Module F V] [Finite V]
    (H : Subgroup G) (ρ : G →* V ≃ₗ[F] V) :
    (H.map (SemidirectProduct.inr : G →* Multiplicative V ⋊[linearActionMulAut ρ] G)).index =
      H.index * Nat.card V := by
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let i : G →* E := SemidirectProduct.inr
  have hc : Nat.card i.range = Nat.card G :=
    (Nat.card_congr (Equiv.ofBijective i.rangeRestrict
      ⟨fun _ _ h => SemidirectProduct.inr_injective (congrArg Subtype.val h),
        i.rangeRestrict_surjective⟩)).symm
  have he : Nat.card E = Nat.card V * Nat.card G :=
    (Nat.card_congr SemidirectProduct.equivProd).trans (Nat.card_prod _ _)
  have hidx := i.range.index_mul_card
  rw [hc, he] at hidx
  have h := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := G)) hidx
  exact (Subgroup.index_map_of_injective H SemidirectProduct.inr_injective).trans
    (congrArg (H.index * ·) h)


/-- Prime characters with distinct prime orders combine into a surjection
onto their product. -/
theorem prime_character_product_surjective {G : Type*} [Group G] [Finite G]
    (S : Finset ℕ) (hS : ∀ s ∈ S, s.Prime)
    (ψ : ∀ s : S, G →* Multiplicative (ZMod s.val))
    (hψ : ∀ s, Function.Surjective (ψ s)) :
    Function.Surjective (MonoidHom.pi ψ) := by
  classical
  let T (s : S) := Multiplicative (ZMod s.val)
  let : ∀ s : S, NeZero s.val := fun s => ⟨(hS _ s.property).ne_zero⟩
  let : ∀ s : S, Finite (Multiplicative (ZMod s.val)) := fun s =>
    inferInstanceAs (Finite (ZMod s.val))
  let f : G →* ∀ s, T s := MonoidHom.pi ψ
  let : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have hc : Pairwise (fun i j : S => i.val.Coprime j.val) :=
    fun i j he => (Nat.coprime_primes (hS _ i.property) (hS _ j.property)).mpr
      (fun hv => he (Subtype.ext hv))
  have hd (s : S) : s.val ∣ Nat.card f.range := by
    let proj : f.range →* T s := (Pi.evalMonoidHom T s).comp f.range.subtype
    have hs : Function.Surjective proj := by
      intro x
      obtain ⟨g, hg⟩ := hψ s x
      exact ⟨f.rangeRestrict g, hg⟩
    have he := Subgroup.card_dvd_of_surjective proj hs
    change Nat.card (ZMod s.val) ∣ Nat.card f.range at he
    rwa [Nat.card_eq_fintype_card, ZMod.card] at he
  have hcard : Nat.card (∀ s, T s) = ∏ s : S, s.val := by
    rw [Nat.card_pi]
    apply Finset.prod_congr rfl
    intro s _
    change Nat.card (ZMod s.val) = s.val
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hdiv : (∏ s : S, s.val) ∣ Nat.card f.range :=
    Fintype.prod_dvd_of_isRelPrime (fun i j he => Nat.coprime_iff_isRelPrime.mp (hc he)) hd
  have hle : Nat.card (∀ s, T s) ≤ Nat.card f.range := by
    rw [hcard]
    exact Nat.le_of_dvd Nat.card_pos hdiv
  let : Finite (∀ s, T s) := inferInstanceAs (Finite (∀ s : S, Multiplicative (ZMod s.val)))
  exact MonoidHom.range_eq_top.mp (Subgroup.eq_top_of_le_card _ hle)

/-- Reconstruct a surjective action on a squarefree cyclic group from its
prime characters. The action vanishes exactly when all components vanish. -/
theorem combine_prime_characters {G C : Type*} [Group G] [Group C] [Finite G]
    (hC : IsCyclic C) (hs : Squarefree (Nat.card C))
    (ψ : ∀ s : (Nat.card C).primeFactors, G →* Multiplicative (ZMod s.val))
    (hψ : ∀ s, Function.Surjective (ψ s)) :
    ∃ χ : G →* C, Function.Surjective χ ∧
      ∀ g, χ g = 1 ↔ ∀ s, ψ s g = 1 := by
  classical
  let d := Nat.card C
  let S := d.primeFactors
  let a (s : S) := s.val
  have hprod : (∏ s : S, a s) = d := by
    change (∏ s : S, s.val) = d
    exact (Finset.prod_finset_coe (fun s : ℕ => s) S).trans
      (Nat.prod_primeFactors_of_squarefree hs)
  have hc : Pairwise (fun i j : S => (a i).Coprime (a j)) :=
    fun i j he => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors i.property)
      (Nat.prime_of_mem_primeFactors j.property)).mpr (fun hv => he (Subtype.ext hv))
  let er : ZMod d ≃+* (∀ s : S, ZMod (a s)) :=
    (ZMod.ringEquivCongr hprod.symm).trans (ZMod.prodEquivPi a hc)
  let e : Multiplicative (ZMod d) ≃* (∀ s : S, Multiplicative (ZMod (a s))) :=
    { toEquiv := er.toEquiv
      map_mul' := fun x y => er.map_add x y }
  let E := (zmodCyclicMulEquiv hC).symm.trans e
  let χ := E.symm.toMonoidHom.comp (MonoidHom.pi ψ)
  have hc' : Function.Surjective χ :=
    E.symm.surjective.comp (prime_character_product_surjective S
      (fun _ hs => Nat.prime_of_mem_primeFactors hs) ψ hψ)
  refine ⟨χ, hc', fun g => ?_⟩
  constructor
  · intro hg s
    have he := congrArg E hg
    have hpi : (MonoidHom.pi ψ) g = 1 := by simpa [χ] using he
    exact congrFun hpi s
  · intro hg
    have hpi : (MonoidHom.pi ψ) g = 1 := funext hg
    change E.symm ((MonoidHom.pi ψ) g) = 1
    rw [hpi, map_one]


/-- The subgroup-count weight for a scalar layer of order \(p\) and an
action image of order \(d\), at relative quotient index \(m\). -/
noncomputable def scalarWeight (p d m : ℕ) : ℕ :=
  open Classical in
  if ∃ s : ℕ, s.Prime ∧ s ∣ d ∧ s ∣ m then p + 1 else 2

/-- Enlarging the marked relative prime set cannot lower the scalar weight. -/
theorem scalarWeight_mono_dvd {p d m n : ℕ} (hp : p.Prime) (hmn : m ∣ n) :
    scalarWeight p d m ≤ scalarWeight p d n := by
  classical
  unfold scalarWeight
  by_cases hm : ∃ s : ℕ, s.Prime ∧ s ∣ d ∧ s ∣ m
  · obtain ⟨s, hs, hd, hsm⟩ := hm
    rw [if_pos ⟨s, hs, hd, hsm⟩, if_pos ⟨s, hs, hd, hsm.trans hmn⟩]
  · rw [if_neg hm]
    split <;> have := hp.one_lt <;> omega

private theorem reconstructScalarAction {G Q : Type} [Group G] [Finite G] [Group Q] [Finite Q]
    {p : ℕ} [Fact p.Prime] (H : Subgroup G)
    (ρ : G →* ZMod p ≃ₗ[ZMod p] ZMod p)
    (hH : ∀ h ∈ H, ρ h = 1) (hs : Squarefree H.index)
    (ψ : ∀ s : (Nat.card ρ.range).primeFactors, Q →* Multiplicative (ZMod s.val))
    (hψ : ∀ s, Function.Surjective (ψ s)) :
    ∃ τ : Q →* ZMod p ≃ₗ[ZMod p] ZMod p, τ.range = ρ.range := by
  let : Finite ρ.range := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  have hcyc : IsCyclic ρ.range :=
    isCyclic_of_injective ((scalarUnit (ZMod p)).comp ρ.range.subtype)
      ((scalarUnit_injective (ZMod p)).comp Subtype.coe_injective)
  have hk : H ≤ ρ.rangeRestrict.ker := by
    intro x hx
    apply Subtype.ext
    exact hH x hx
  have hd : Nat.card ρ.range ∣ H.index := by
    have h := Subgroup.index_dvd_of_le hk
    rwa [Subgroup.index_ker, MonoidHom.range_eq_top.mpr ρ.rangeRestrict_surjective,
      Subgroup.card_top] at h
  obtain ⟨χ, hχ, _⟩ := combine_prime_characters hcyc (Squarefree.squarefree_of_dvd hd hs) ψ hψ
  let τ : Q →* ZMod p ≃ₗ[ZMod p] ZMod p := ρ.range.subtype.comp χ
  have hτ : τ.range = ρ.range := by
    apply le_antisymm
    · rintro x ⟨q, rfl⟩
      exact (χ q).property
    · intro x hx
      obtain ⟨q, hq⟩ := hχ ⟨x, hx⟩
      exact ⟨q, congrArg Subtype.val hq⟩
  exact ⟨τ, hτ⟩

/-- A quotient comparison retaining the marked prime characters lifts
through a coprime split scalar layer. -/
theorem lift_marked_split_scalar {G Q : Type} [Group G] [Finite G] [Group Q] [Finite Q]
    {p : ℕ} [Fact p.Prime] (H : Subgroup G) [Fintype {J : Subgroup G // H ≤ J}]
    [Fintype {J : Subgroup Q // (⊥ : Subgroup Q) ≤ J}]
    (ρ : G →* ZMod p ≃ₗ[ZMod p] ZMod p)
    (hH : ∀ h ∈ H, ρ h = 1) (hs : Squarefree H.index) (hc : ¬ p ∣ H.index)
    (hq : Nat.card Q = H.index)
    (ψ : ∀ s : (Nat.card ρ.range).primeFactors, Q →* Multiplicative (ZMod s.val))
    (hψ : ∀ s, Function.Surjective (ψ s))
    (weight_le :
      (∑ J : {J : Subgroup G // H ≤ J}, scalarWeight p (Nat.card ρ.range) (H.relIndex J.val)) ≤
      ∑ J : {J : Subgroup Q // (⊥ : Subgroup Q) ≤ J},
        scalarWeight p (Nat.card ρ.range) (Nat.card J.val)) :
    ∃ (Δ : Type) (_ : Group Δ),
      Nat.card Δ = H.index * p ∧
        Nat.card {K : Subgroup (Multiplicative (ZMod p) ⋊[linearActionMulAut ρ] G) //
            ∀ h ∈ H, SemidirectProduct.inr h ∈ K} ≤ Nat.card (Subgroup Δ) := by
  classical
  have hp : p.Prime := Fact.out
  have hF : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  obtain ⟨τ, hτ⟩ := reconstructScalarAction H ρ hH hs ψ hψ
  have hi (J : Subgroup G) (hJ : H ≤ J) : (H.relIndex J : ZMod p) ≠ 0 := by
    intro h
    exact hc (((CharP.cast_eq_zero_iff (ZMod p) p _).mp h).trans
      (Subgroup.relIndex_dvd_index_of_le hJ))
  have hsQ : Squarefree (⊥ : Subgroup Q).index := by
    simpa [Subgroup.index_bot, hq] using hs
  have hiQ (J : Subgroup Q) (_ : (⊥ : Subgroup Q) ≤ J) :
      ((⊥ : Subgroup Q).relIndex J : ZMod p) ≠ 0 := by
    intro h
    apply hc
    rw [← hq, ← Subgroup.index_bot]
    exact ((CharP.cast_eq_zero_iff (ZMod p) p _).mp h).trans
      (Subgroup.relIndex_dvd_index_of_le bot_le)
  have hbottom : ∀ q ∈ (⊥ : Subgroup Q), τ q = 1 := by
    intro q hq
    rw [Subgroup.mem_bot.mp hq, map_one]
  let Δ := Multiplicative (ZMod p) ⋊[linearActionMulAut τ] Q
  refine ⟨Δ, inferInstance, ?_, ?_⟩
  · exact (Nat.card_congr SemidirectProduct.equivProd).trans
      (by rw [Nat.card_prod, hq]; change Nat.card (ZMod p) * H.index = H.index * p
          rw [hF, mul_comm])
  · have e : {K : Subgroup Δ // ∀ h ∈ (⊥ : Subgroup Q), SemidirectProduct.inr h ∈ K} ≃
        Subgroup Δ :=
      Equiv.subtypeUnivEquiv (fun K h hh => by
        rw [Subgroup.mem_bot.mp hh, map_one]
        exact K.one_mem)
    rw [← Nat.card_congr e, scalar_split_marked_interval_card H ρ hp hF hH hs hi,
      scalar_split_marked_interval_card (⊥ : Subgroup Q) τ hp hF hbottom hsQ hiQ, hτ]
    simpa only [scalarWeight, Subgroup.relIndex_bot_left] using weight_le


private def linearizeZModAutomorphism (p : ℕ) (e : MulAut (Multiplicative (ZMod p))) :
    ZMod p ≃ₗ[ZMod p] ZMod p := by
  let a : ZMod p ≃+ ZMod p :=
    { toEquiv := e.toEquiv
      map_add' := fun x y => e.map_mul x y }
  exact { a with map_smul' := ZMod.map_smul a.toAddMonoidHom }

/-- Conjugation on an additive prime cyclic kernel is a scalar action. -/
def linearizeZModAction {G : Type*} [Group G] (p : ℕ)
    (φ : G →* MulAut (Multiplicative (ZMod p))) : G →* ZMod p ≃ₗ[ZMod p] ZMod p where
  toFun g := linearizeZModAutomorphism p (φ g)
  map_one' := by
    ext x
    change (φ 1) (Multiplicative.ofAdd x) = Multiplicative.ofAdd x
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x
    change (φ (g * h)) (Multiplicative.ofAdd x) = (φ g) ((φ h) (Multiplicative.ofAdd x))
    rw [map_mul, MulAut.mul_apply]

private theorem linearActionMulAut_linearizeZModAction {G : Type*} [Group G] (p : ℕ) [Fact p.Prime]
    (φ : G →* MulAut (Multiplicative (ZMod p))) :
    linearActionMulAut (linearizeZModAction p φ) = φ := by
  ext g v
  rfl

private abbrev ExtensionOvergroups {N E G : Type*} [Group N] [Group E] [Group G]
    (S : GroupExtension N E G) (s : S.Splitting) (H : Subgroup G) :=
  {K : Subgroup E // Function.Surjective (S.rightHom.comp K.subtype) ∧ ∀ h ∈ H, s h ∈ K}

/-- A homomorphic section identifies the full projection subgroups in an
arbitrary extension with those in its associated linear semidirect product. -/
noncomputable def extensionOvergroupsEquivSplit {E G : Type*} [Group E] [Group G]
    {p : ℕ} [Fact p.Prime] (S : GroupExtension (Multiplicative (ZMod p)) E G)
    (s : S.Splitting) (H : Subgroup G) :
    ExtensionOvergroups S s H ≃ FullProjection H (linearizeZModAction p s.conjAct) := by
  classical
  let ρ := linearizeZModAction p s.conjAct
  let D := Multiplicative (ZMod p) ⋊[linearActionMulAut ρ] G
  have hex : ∃ e : (SemidirectProduct.toGroupExtension (linearActionMulAut ρ)).Equiv S,
      ∀ g, e (SemidirectProduct.inr g) = s g := by
    change ∃ e : (SemidirectProduct.toGroupExtension
      (linearActionMulAut (linearizeZModAction p s.conjAct))).Equiv S,
      ∀ g, e (SemidirectProduct.inr g) = s g
    rw [linearActionMulAut_linearizeZModAction]
    refine ⟨s.semidirectProductToGroupExtensionEquiv, fun g => ?_⟩
    change S.inl 1 * s g = s g
    rw [map_one, one_mul]
  let e := Classical.choose hex
  have he := Classical.choose_spec hex
  have hright (x : D) : S.rightHom (e x) = x.right := e.rightHom_map x
  have he_symm (x : E) : e (e.symm x) = x := e.toMulEquiv.apply_symm_apply x
  let f (K : ExtensionOvergroups S s H) : FullProjection H ρ :=
    ⟨K.val.comap e.toMulEquiv.toMonoidHom, by
      constructor
      · intro g
        obtain ⟨x, hx⟩ := K.property.1 g
        exact ⟨⟨e.symm x.val, by
          change e (e.symm x.val) ∈ K.val
          rw [he_symm]
          exact x.property⟩, by
          change (e.symm x.val).right = g
          rw [← hright, he_symm]
          exact hx⟩
      · intro h hh
        change e (SemidirectProduct.inr h) ∈ K.val
        exact (he h).symm ▸ K.property.2 h hh⟩
  let g (K : FullProjection H ρ) : ExtensionOvergroups S s H :=
    ⟨K.val.map e.toMulEquiv.toMonoidHom, by
      constructor
      · intro x
        obtain ⟨y, hy⟩ := K.property.1 x
        exact ⟨⟨e y.val, ⟨y.val, y.property, rfl⟩⟩, by
          change S.rightHom (e y.val) = x
          rw [hright]
          exact hy⟩
      · intro h hh
        exact ⟨SemidirectProduct.inr h, K.property.2 h hh, he h⟩⟩
  exact ⟨f, g, fun _ => Subtype.ext (Subgroup.map_comap_eq_self
      (by rw [MonoidHom.range_eq_top.mpr e.surjective]; exact le_top)),
    fun _ => Subtype.ext (Subgroup.comap_map_eq_self_of_injective e.injective _)⟩


/-- The extension obtained by restricting the quotient to a subgroup. -/
def restrictExtension {N E G : Type*} [Group N] [Group E] [Group G]
    (S : GroupExtension N E G) (J : Subgroup G) :
    GroupExtension N (J.comap S.rightHom) J where
  inl := S.inl.codRestrict _ (fun n => by
    change S.rightHom (S.inl n) ∈ J
    rw [S.rightHom_inl]
    exact J.one_mem)
  rightHom := (S.rightHom.comp (J.comap S.rightHom).subtype).codRestrict J
    (fun e => e.property)
  inl_injective := fun _ _ he => S.inl_injective (congrArg Subtype.val he)
  range_inl_eq_ker_rightHom := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      apply Subtype.ext
      exact S.rightHom_inl n
    · intro hx
      have hx' : x.val ∈ S.rightHom.ker := congrArg Subtype.val hx
      rw [← S.range_inl_eq_ker_rightHom] at hx'
      obtain ⟨n, hn⟩ := hx'
      exact ⟨n, Subtype.ext hn⟩
  rightHom_surjective := by
    intro x
    obtain ⟨y, hy⟩ := S.rightHom_surjective x.val
    exact ⟨⟨y, by change S.rightHom y ∈ J; rw [hy]; exact x.property⟩, Subtype.ext hy⟩

private abbrev ExtensionFiber {N E G : Type*} [Group N] [Group E] [Group G]
    (S : GroupExtension N E G) (B : Subgroup E) (J : Subgroup G) :=
  {K : Subgroup E // B ≤ K ∧ K.map S.rightHom = J}

private theorem extensionFiber_le_preimage {N E G : Type*} [Group N] [Group E] [Group G]
    {S : GroupExtension N E G} {B : Subgroup E} {J : Subgroup G}
    (K : ExtensionFiber S B J) : K.val ≤ J.comap S.rightHom :=
  Subgroup.map_le_iff_le_comap.mp K.property.2.le

private theorem extensionFiber_projection_surj {N E G : Type*} [Group N] [Group E] [Group G]
    {S : GroupExtension N E G} {B : Subgroup E} {J : Subgroup G}
    (K : ExtensionFiber S B J) :
    Function.Surjective ((restrictExtension S J).rightHom.comp
      (K.val.subgroupOf (J.comap S.rightHom)).subtype) := by
  intro j
  have hj : j.val ∈ K.val.map S.rightHom := (congrArg (fun L : Subgroup G => j.val ∈ L)
    K.property.2).mpr j.property
  obtain ⟨g, hg, he⟩ := hj
  exact ⟨⟨⟨g, extensionFiber_le_preimage K hg⟩, hg⟩, Subtype.ext he⟩

private theorem extensionFiber_projection_inj {N E G : Type*} [Group N] [Group E] [Group G]
    {S : GroupExtension N E G} {B : Subgroup E} {J : Subgroup G}
    (K : ExtensionFiber S B J) (hd : Disjoint K.val S.rightHom.ker) :
    Function.Injective ((restrictExtension S J).rightHom.comp
      (K.val.subgroupOf (J.comap S.rightHom)).subtype) := by
  intro x y he
  apply Subtype.ext
  apply Subtype.ext
  have hxy : S.rightHom x.val.val = S.rightHom y.val.val := congrArg Subtype.val he
  have hker : x.val.val * y.val.val⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (x.val.val * y.val.val⁻¹) = 1
    rw [map_mul, map_inv, hxy, mul_inv_cancel]
  exact mul_inv_eq_one.mp
    (Subgroup.disjoint_def.mp hd (K.val.mul_mem x.property (K.val.inv_mem y.property)) hker)

/-- A reference complement in a quotient fiber supplies a splitting of the
extension restricted to that quotient subgroup. -/
noncomputable def extensionFiberSplitting {N E G : Type*} [Group N] [Group E] [Group G]
    {S : GroupExtension N E G} {B : Subgroup E} {J : Subgroup G}
    (K : ExtensionFiber S B J) (hd : Disjoint K.val S.rightHom.ker) :
    (restrictExtension S J).Splitting := by
  let L := K.val.subgroupOf (J.comap S.rightHom)
  let e : L ≃* J := MulEquiv.ofBijective ((restrictExtension S J).rightHom.comp L.subtype)
    ⟨extensionFiber_projection_inj K hd, extensionFiber_projection_surj K⟩
  exact ⟨L.subtype.comp e.symm.toMonoidHom, e.apply_symm_apply⟩

private theorem extensionFiberSplitting_mem {N E G : Type*} [Group N] [Group E] [Group G]
    {S : GroupExtension N E G} {B : Subgroup E} {J : Subgroup G}
    (K : ExtensionFiber S B J) (hd : Disjoint K.val S.rightHom.ker) (j : J) :
    ((extensionFiberSplitting K hd j : J.comap S.rightHom) : E) ∈ K.val :=
  ((MulEquiv.ofBijective
    ((restrictExtension S J).rightHom.comp (K.val.subgroupOf (J.comap S.rightHom)).subtype)
    ⟨extensionFiber_projection_inj K hd, extensionFiber_projection_surj K⟩).symm j).property

private theorem extensionFiberSplitting_unique {N E G : Type*} [Group N] [Group E] [Group G]
    {S : GroupExtension N E G} {B : Subgroup E} {J : Subgroup G}
    (K : ExtensionFiber S B J) (hd : Disjoint K.val S.rightHom.ker)
    {x : E} (hx : x ∈ K.val) {j : J} (hj : S.rightHom x = j.val) :
    ((extensionFiberSplitting K hd j : J.comap S.rightHom) : E) = x := by
  let y : K.val.subgroupOf (J.comap S.rightHom) := ⟨⟨x, extensionFiber_le_preimage K hx⟩, hx⟩
  let z : K.val.subgroupOf (J.comap S.rightHom) :=
    ⟨extensionFiberSplitting K hd j, extensionFiberSplitting_mem K hd j⟩
  have hz : ((restrictExtension S J).rightHom.comp
      (K.val.subgroupOf (J.comap S.rightHom)).subtype) z =
      ((restrictExtension S J).rightHom.comp
      (K.val.subgroupOf (J.comap S.rightHom)).subtype) y := by
    change (restrictExtension S J).rightHom (extensionFiberSplitting K hd j) =
      (restrictExtension S J).rightHom y.val
    rw [GroupExtension.Splitting.rightHom_splitting]
    exact (Subtype.ext hj).symm
  have he := (extensionFiber_projection_inj K hd) hz
  exact congrArg (fun w : K.val.subgroupOf (J.comap S.rightHom) => w.val.val) he


/-- The subgroups in a quotient fiber with a reference complement are
the full-projection overgroups for the restricted extension. -/
noncomputable def extensionFiberEquivOvergroups {N E G : Type*}
    [Group N] [Group E] [Group G] {S : GroupExtension N E G} {B : Subgroup E}
    {J : Subgroup G} (C : ExtensionFiber S B J) (hd : Disjoint C.val S.rightHom.ker) :
    ExtensionFiber S B J ≃ ExtensionOvergroups
      (restrictExtension S J) (extensionFiberSplitting C hd)
      ((B.map S.rightHom).subgroupOf J) := by
  let L := J.comap S.rightHom
  let R := restrictExtension S J
  let s := extensionFiberSplitting C hd
  let H := (B.map S.rightHom).subgroupOf J
  let f (K : ExtensionFiber S B J) : ExtensionOvergroups R s H :=
    ⟨K.val.subgroupOf L, extensionFiber_projection_surj K, by
      intro h hh
      obtain ⟨b, hb, he⟩ := hh
      have hsb := extensionFiberSplitting_unique C hd (C.property.1 hb) he
      change ((s h : L) : E) ∈ K.val
      rw [hsb]
      exact K.property.1 hb⟩
  let g (K : ExtensionOvergroups R s H) : ExtensionFiber S B J :=
    ⟨K.val.map L.subtype, by
      constructor
      · intro b hb
        let j : J := ⟨S.rightHom b, extensionFiber_le_preimage C (C.property.1 hb)⟩
        have hj : j ∈ H := ⟨b, hb, rfl⟩
        exact ⟨s j, K.property.2 j hj, extensionFiberSplitting_unique C hd (C.property.1 hb) rfl⟩
      · apply le_antisymm
        · rintro j ⟨x, ⟨y, _, rfl⟩, rfl⟩
          exact y.property
        · intro j hj
          obtain ⟨y, hy⟩ := K.property.1 (⟨j, hj⟩ : J)
          exact ⟨y.val.val, ⟨y.val, y.property, rfl⟩, congrArg Subtype.val hy⟩⟩
  refine ⟨f, g, ?_, ?_⟩
  · intro K
    exact Subtype.ext (Subgroup.map_subgroupOf_eq_of_le (extensionFiber_le_preimage K))
  · intro K
    exact Subtype.ext (Subgroup.comap_map_eq_self_of_injective Subtype.coe_injective _)

/-- Conjugation on an abelian kernel descends to the whole quotient, even
when the original extension has no global splitting. -/
noncomputable def quotientConjAction {N E G : Type*} [CommGroup N] [Group E] [Group G]
    (S : GroupExtension N E G) : G →* MulAut N :=
  S.rightHom.liftOfSurjective S.rightHom_surjective
    ⟨S.conjAct, by
      intro x hx
      rw [← S.range_inl_eq_ker_rightHom] at hx
      obtain ⟨n, rfl⟩ := hx
      apply MonoidHom.mem_ker.mpr
      ext z
      apply S.inl_injective
      rw [S.inl_conjAct_comm, MulAut.one_apply, ← map_inv, ← map_mul, ← map_mul]
      rw [mul_comm n z, mul_inv_cancel_right]⟩

private theorem quotientConjAction_apply {N E G : Type*} [CommGroup N] [Group E] [Group G]
    (S : GroupExtension N E G) (x : E) :
    quotientConjAction S (S.rightHom x) = S.conjAct x := by
  simp [quotientConjAction]

/-- The action read from a local splitting is the restriction of the
canonical action of the original quotient on its abelian kernel. -/
theorem restrictExtension_splitting_conjAct {N E G : Type*}
    [CommGroup N] [Group E] [Group G] (S : GroupExtension N E G) (J : Subgroup G)
    (s : (restrictExtension S J).Splitting) :
    s.conjAct = (quotientConjAction S).comp J.subtype := by
  ext j n
  apply S.inl_injective
  have hl := congrArg Subtype.val
    ((restrictExtension S J).inl_conjAct_comm (e := s j) (n := n))
  have hr : S.rightHom (s j).val = j.val :=
    congrArg Subtype.val (s.rightHom_splitting j)
  change S.inl ((restrictExtension S J).conjAct (s j) n) =
    S.inl (quotientConjAction S j.val n)
  rw [← hr, quotientConjAction_apply, S.inl_conjAct_comm]
  exact hl


private theorem ext_fiber_card_le_one_without_complement {N E G : Type*}
    [Group N] [Group E] [Group G] {S : GroupExtension N E G}
    {B : Subgroup E} {J : Subgroup G} {p : ℕ} (hp : p.Prime)
    (hpN : Nat.card S.rightHom.ker = p)
    (h : ¬ ∃ C : ExtensionFiber S B J, Disjoint C.val S.rightHom.ker) :
    Nat.card (ExtensionFiber S B J) ≤ 1 := by
  let : Finite S.rightHom.ker := Nat.finite_of_card_ne_zero (hpN.symm ▸ hp.ne_zero)
  have hk (K : ExtensionFiber S B J) : S.rightHom.ker ≤ K.val := by
    have hd := Subgroup.card_dvd_of_le (show K.val ⊓ S.rightHom.ker ≤ S.rightHom.ker from inf_le_right)
    rw [hpN] at hd
    obtain ho | he := (Nat.dvd_prime hp).mp hd
    · exact (h ⟨K, disjoint_iff.mpr (Subgroup.card_eq_one.mp ho)⟩).elim
    · have hEq : K.val ⊓ S.rightHom.ker = S.rightHom.ker :=
        Subgroup.eq_of_le_of_card_ge inf_le_right (hpN.trans he.symm).le
      exact hEq.symm.le.trans inf_le_left
  let f : ExtensionFiber S B J → Unit := fun _ => ()
  have hf : Function.Injective f := by
    intro K L _
    have he := congrArg (Subgroup.comap S.rightHom) (K.property.2.trans L.property.2.symm)
    apply Subtype.ext
    simpa [Subgroup.comap_map_eq, sup_eq_left.mpr (hk K), sup_eq_left.mpr (hk L)] using he
  simpa using Nat.card_le_card_of_injective f hf

open Classical in
/-- A fiber with a complement has the same count as the split scalar model. -/
theorem scalar_fiber_card_of_complement {E G : Type*} [Group E] [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (S : GroupExtension (Multiplicative (ZMod p)) E G)
    (B : Subgroup E) (J : Subgroup G) (hBJ : B.map S.rightHom ≤ J)
    (C : ExtensionFiber S B J) (hd : Disjoint C.val S.rightHom.ker)
    (hi : ((B.map S.rightHom).relIndex J : ZMod p) ≠ 0) :
    Nat.card (ExtensionFiber S B J) =
      if (∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1) ∧
        (∃ j ∈ J, quotientConjAction S j ≠ 1) then p + 1 else 2 := by
  classical
  have hp : p.Prime := Fact.out
  have hcard : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  let s := extensionFiberSplitting C hd
  let R := restrictExtension S J
  let H := (B.map S.rightHom).subgroupOf J
  rw [Nat.card_congr (extensionFiberEquivOvergroups C hd),
    Nat.card_congr (extensionOvergroupsEquivSplit R s H),
    scalar_full_projection_card H (linearizeZModAction p s.conjAct) hp hcard hi]
  have hact (g : J) : linearizeZModAction p s.conjAct g = 1 ↔ quotientConjAction S g.val = 1 := by
    have h := DFunLike.congr_fun (restrictExtension_splitting_conjAct S J s) g
    change s.conjAct g = quotientConjAction S g.val at h
    constructor
    · intro he
      have h' := DFunLike.congr_fun (linearActionMulAut_linearizeZModAction p s.conjAct) g
      change linearActionMulAut (linearizeZModAction p s.conjAct) g = s.conjAct g at h'
      calc
        _ = s.conjAct g := h.symm
        _ = linearActionMulAut (linearizeZModAction p s.conjAct) g := h'.symm
        _ = 1 := by
          ext x
          change (linearizeZModAction p s.conjAct g) (Multiplicative.toAdd x) =
            Multiplicative.toAdd x
          rw [he]
          rfl
    · intro he
      change linearizeZModAutomorphism p (s.conjAct g) = 1
      rw [h, he]
      ext x
      rfl
  have hb : (∀ h ∈ H, linearizeZModAction p s.conjAct h = 1) ↔
      (∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1) := by
    constructor
    · intro h b hb
      exact (hact ⟨b, hBJ hb⟩).mp (h ⟨b, hBJ hb⟩ hb)
    · intro h b hb
      exact (hact b).mpr (h b.val hb)
  have hJ : (∃ j : J, linearizeZModAction p s.conjAct j ≠ 1) ↔
      (∃ j ∈ J, quotientConjAction S j ≠ 1) := by
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j.val, j.property, fun he => hj ((hact j).mpr he)⟩
    · rintro ⟨j, hj, hj'⟩
      exact ⟨⟨j, hj⟩, fun he => hj' ((hact ⟨j, hj⟩).mp he)⟩
  have iff := and_congr hb hJ
  by_cases h' : (∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1) ∧
      (∃ j ∈ J, quotientConjAction S j ≠ 1)
  · rw [if_pos h', if_pos (iff.mpr h')]
  · rw [if_neg h', if_neg (fun h => h' (iff.mp h))]

open Classical in
/-- In a prime cyclic extension, a nonsplit fiber has at most one subgroup.
A fiber with a complement has the same count as the split scalar model. -/
theorem arbitrary_scalar_fiber_bound {E G : Type*} [Group E] [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (S : GroupExtension (Multiplicative (ZMod p)) E G)
    (B : Subgroup E) (J : Subgroup G) (hBJ : B.map S.rightHom ≤ J)
    (hi : ((B.map S.rightHom).relIndex J : ZMod p) ≠ 0) :
    Nat.card (ExtensionFiber S B J) ≤
      if (∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1) ∧
        (∃ j ∈ J, quotientConjAction S j ≠ 1) then p + 1 else 2 := by
  classical
  have hp : p.Prime := Fact.out
  have hcard : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  by_cases h : ∃ C : ExtensionFiber S B J, Disjoint C.val S.rightHom.ker
  · obtain ⟨C, hd⟩ := h
    exact (scalar_fiber_card_of_complement S B J hBJ C hd hi).le
  · have hker : Nat.card S.rightHom.ker = p := by
      rw [← S.range_inl_eq_ker_rightHom]
      exact (Nat.card_congr (MonoidHom.ofInjective S.inl_injective).toEquiv).symm.trans hcard
    have he := ext_fiber_card_le_one_without_complement hp hker h
    exact he.trans (by split <;> omega)


theorem linearizeZModAction_eq_one {G : Type*} [Group G]
    {p : ℕ} [Fact p.Prime] (φ : G →* MulAut (Multiplicative (ZMod p))) (g : G) :
    linearizeZModAction p φ g = 1 ↔ φ g = 1 := by
  let ρ := linearizeZModAction p (φ)
  constructor
  · intro he
    have h := DFunLike.congr_fun
      (linearActionMulAut_linearizeZModAction p (φ)) g
    change linearActionMulAut ρ g = φ g at h
    rw [← h]
    ext x
    change (ρ g) (Multiplicative.toAdd x) = Multiplicative.toAdd x
    rw [he]
    rfl
  · intro he
    change linearizeZModAutomorphism p (φ g) = 1
    rw [he]
    ext x
    rfl

theorem linearized_quotientConjAction_eq_one {E G : Type*} [Group E] [Group G]
    {p : ℕ} [Fact p.Prime] (S : GroupExtension (Multiplicative (ZMod p)) E G) (g : G) :
    linearizeZModAction p (quotientConjAction S) g = 1 ↔ quotientConjAction S g = 1 := by
  exact linearizeZModAction_eq_one (quotientConjAction S) g

/-- The subgroup interval of an arbitrary prime cyclic extension is bounded
by the split extension with the same quotient action and canonical bottom. -/
theorem arbitrary_scalar_interval_le_split {E G : Type*} [Group E] [Group G]
    [Finite E] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E)
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    (hi : ∀ J : Subgroup G, B.map S.rightHom ≤ J →
      ((B.map S.rightHom).relIndex J : ZMod p) ≠ 0) :
    Nat.card {K : Subgroup E // B ≤ K} ≤
      Nat.card {K : Subgroup (Multiplicative (ZMod p) ⋊[
          linearActionMulAut (linearizeZModAction p (quotientConjAction S))] G) //
        ∀ h ∈ B.map S.rightHom, SemidirectProduct.inr h ∈ K} := by
  classical
  have hp : p.Prime := Fact.out
  have hcard : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  let H := B.map S.rightHom
  let ρ := linearizeZModAction p (quotientConjAction S)
  let f (K : {K : Subgroup E // B ≤ K}) : {J : Subgroup G // H ≤ J} :=
    ⟨K.val.map S.rightHom, Subgroup.map_mono K.property⟩
  have hfiber (J : {J : Subgroup G // H ≤ J}) :
      Nat.card {K // f K = J} = Nat.card (ExtensionFiber S B J.val) := by
    let e : {K // f K = J} ≃ ExtensionFiber S B J.val :=
      { toFun := fun K => ⟨K.val.val, K.val.property, congrArg (fun j => j.val) K.property⟩
        invFun := fun K => ⟨⟨K.val, K.property.1⟩, Subtype.ext K.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Nat.card_congr e
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma,
    scalar_split_interval_card H ρ hp hcard hi]
  apply Finset.sum_le_sum
  intro J _
  rw [hfiber]
  have hact := linearized_quotientConjAction_eq_one S
  have hb : (∀ b ∈ H, ρ b = 1) ↔ (∀ b ∈ H, quotientConjAction S b = 1) :=
    forall₂_congr fun b _ => hact b
  have hj : (∃ j ∈ J.val, ρ j ≠ 1) ↔ (∃ j ∈ J.val, quotientConjAction S j ≠ 1) := by
    constructor
    · rintro ⟨j, hj, hne⟩
      exact ⟨j, hj, fun he => hne ((hact j).mpr he)⟩
    · rintro ⟨j, hj, hne⟩
      exact ⟨j, hj, fun he => hne ((hact j).mp he)⟩
  have he := arbitrary_scalar_fiber_bound S B J.val J.property (hi J.val J.property)
  by_cases h : (∀ b ∈ H, ρ b = 1) ∧ (∃ j ∈ J.val, ρ j ≠ 1)
  · rw [if_pos h]
    rw [if_pos ((and_congr hb hj).mp h)] at he
    exact he
  · rw [if_neg h]
    rw [if_neg (fun h' => h ((and_congr hb hj).mpr h'))] at he
    exact he


/-- A bottom disjoint from the kernel has index equal to the quotient
bottom index times the kernel order. -/
theorem extension_disjoint_bottom_index {N E G : Type*} [Group N] [Group E] [Group G]
    [Finite E] (S : GroupExtension N E G) (B : Subgroup E)
    (hd : Disjoint B S.rightHom.ker) :
    B.index = (B.map S.rightHom).index * Nat.card N := by
  let Q := B.map S.rightHom
  let q := S.rightHom.subgroupMap B
  have hq : Function.Injective q := by
    intro x y he
    apply Subtype.ext
    have hxy : S.rightHom x.val = S.rightHom y.val := congrArg Subtype.val he
    have hk : x.val * y.val⁻¹ ∈ S.rightHom.ker := by
      change S.rightHom (x.val * y.val⁻¹) = 1
      rw [map_mul, map_inv, hxy, mul_inv_cancel]
    exact mul_inv_eq_one.mp
      (Subgroup.disjoint_def.mp hd (B.mul_mem x.property (B.inv_mem y.property)) hk)
  have hc : Nat.card B = Nat.card Q :=
    Nat.card_congr (Equiv.ofBijective q ⟨hq, S.rightHom.subgroupMap_surjective B⟩)
  have hk : Nat.card S.rightHom.ker = Nat.card N := by
    rw [← S.range_inl_eq_ker_rightHom]
    exact (Nat.card_congr (MonoidHom.ofInjective S.inl_injective).toEquiv).symm
  have he := S.rightHom.ker.index_mul_card
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr S.rightHom_surjective,
    Subgroup.card_top, hk] at he
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := B))
  calc
    Nat.card B * B.index = Nat.card E := B.card_mul_index
    _ = Nat.card G * Nat.card N := he.symm
    _ = Nat.card B * (Q.index * Nat.card N) := by rw [← Q.card_mul_index, ← hc, mul_assoc]

/-- Lift a marked squarefree comparison through any prime cyclic extension,
using its canonical quotient action and a bottom disjoint from the kernel. -/
theorem lift_marked_scalar_extension {E G Q : Type} [Group E] [Finite E]
    [Group G] [Finite G] [Group Q] [Finite Q] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E)
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    [Fintype {J : Subgroup Q // (⊥ : Subgroup Q) ≤ J}]
    (hd : Disjoint B S.rightHom.ker) (hs : Squarefree (B.map S.rightHom).index)
    (hc : ¬ p ∣ (B.map S.rightHom).index)
    (hH : ∀ h ∈ B.map S.rightHom, quotientConjAction S h = 1)
    (hq : Nat.card Q = (B.map S.rightHom).index)
    (ψ : ∀ s : (Nat.card (linearizeZModAction p (quotientConjAction S)).range).primeFactors,
      Q →* Multiplicative (ZMod s.val))
    (hψ : ∀ s, Function.Surjective (ψ s))
    (weight_le :
      (∑ J : {J : Subgroup G // B.map S.rightHom ≤ J},
        scalarWeight p (Nat.card (linearizeZModAction p (quotientConjAction S)).range)
          ((B.map S.rightHom).relIndex J.val)) ≤
      ∑ J : {J : Subgroup Q // (⊥ : Subgroup Q) ≤ J},
        scalarWeight p (Nat.card (linearizeZModAction p (quotientConjAction S)).range)
          (Nat.card J.val)) :
    ∃ (Δ : Type) (_ : Group Δ), Nat.card Δ = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup Δ) := by
  let H := B.map S.rightHom
  let ρ := linearizeZModAction p (quotientConjAction S)
  have hbot : ∀ h ∈ H, ρ h = 1 := by
    intro h hh
    change linearizeZModAutomorphism p (quotientConjAction S h) = 1
    rw [hH h hh]
    ext x
    rfl
  have hi (J : Subgroup G) (hJ : H ≤ J) : (H.relIndex J : ZMod p) ≠ 0 := by
    intro he
    exact hc (((CharP.cast_eq_zero_iff (ZMod p) p _).mp he).trans
      (Subgroup.relIndex_dvd_index_of_le hJ))
  obtain ⟨Δ, hΔ, hsize, hsub⟩ := lift_marked_split_scalar H ρ hbot hs hc hq ψ hψ weight_le
  have hindex := extension_disjoint_bottom_index S B hd
  change B.index = H.index * Nat.card (ZMod p) at hindex
  rw [Nat.card_eq_fintype_card, ZMod.card] at hindex
  exact ⟨Δ, hΔ, hsize.trans hindex.symm,
    (arbitrary_scalar_interval_le_split S B hi).trans hsub⟩


/-- The extension of a quotient by a normal subgroup of prime order,
with the kernel identified with the additive prime field. -/
noncomputable def primeCyclicQuotientExtension {E : Type*} [Group E]
    (N : Subgroup E) [N.Normal] {p : ℕ} (hp : p.Prime) (hN : Nat.card N = p) :
    GroupExtension (Multiplicative (ZMod p)) E (E ⧸ N) := by
  let : Fact p.Prime := ⟨hp⟩
  let e : Multiplicative (ZMod p) ≃* N :=
    (ZMod.ringEquivCongr hN.symm).toAddEquiv.toMultiplicative.trans
      (zmodCyclicMulEquiv (isCyclic_of_prime_card hN))
  exact
    { inl := N.subtype.comp e.toMonoidHom
      rightHom := QuotientGroup.mk' N
      inl_injective := Subtype.coe_injective.comp e.injective
      range_inl_eq_ker_rightHom := by
        rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr e.surjective,
          ← MonoidHom.range_eq_map, Subgroup.range_subtype, QuotientGroup.ker_mk']
      rightHom_surjective := QuotientGroup.mk'_surjective N }

/-- A prime-order subgroup outside the bottom intersects it trivially. -/
theorem disjoint_avoided_prime_kernel {E : Type*} [Group E] [Finite E]
    (B N : Subgroup E) {p : ℕ} (hp : p.Prime) (hN : Nat.card N = p)
    (havoid : ¬ N ≤ B) : Disjoint B N := by
  have h := Subgroup.card_dvd_of_le (show B ⊓ N ≤ N from inf_le_right)
  rw [hN] at h
  obtain ho | he := (Nat.dvd_prime hp).mp h
  · exact disjoint_iff.mpr (Subgroup.card_eq_one.mp ho)
  · have hEq : B ⊓ N = N := Subgroup.eq_of_le_of_card_ge inf_le_right (hN.trans he.symm).le
    exact False.elim (havoid (hEq.symm.le.trans inf_le_left))

/-- With squarefree total index, an avoided normal prime-order layer is
disjoint from the bottom and coprime to the quotient index. -/
theorem squarefree_primeCyclicQuotient {E : Type*} [Group E] [Finite E]
    (B N : Subgroup E) [N.Normal] {p : ℕ} (hp : p.Prime) (hN : Nat.card N = p)
    (hs : Squarefree B.index) (havoid : ¬ N ≤ B) :
    Disjoint B N ∧ Squarefree (B.map (QuotientGroup.mk' N)).index ∧
      ¬ p ∣ (B.map (QuotientGroup.mk' N)).index := by
  have hd := disjoint_avoided_prime_kernel B N hp hN havoid
  let S := primeCyclicQuotientExtension N hp hN
  let : Fact p.Prime := ⟨hp⟩
  have hker : S.rightHom.ker = N := QuotientGroup.ker_mk' N
  have hi := extension_disjoint_bottom_index S B (hker.symm ▸ hd)
  change B.index = (B.map (QuotientGroup.mk' N)).index * Nat.card (ZMod p) at hi
  rw [Nat.card_eq_fintype_card, ZMod.card] at hi
  have hdvd : (B.map (QuotientGroup.mk' N)).index ∣ B.index := by
    rw [hi]
    exact dvd_mul_right _ _
  refine ⟨hd, Squarefree.squarefree_of_dvd hdvd hs, fun h => ?_⟩
  have h2 : p * p ∣ B.index := hi ▸ Nat.mul_dvd_mul_right h p
  exact hp.ne_one (Nat.isUnit_iff.mp (hs p h2))

/-- For a bottom disjoint from the kernel, relative rank is the quotient
rank multiplied by the order of the overgroup's intersection with the kernel. -/
theorem extension_relIndex_eq {E G : Type*} [Group E] [Group G] [Finite E]
    (f : E →* G) (B K : Subgroup E) (hBK : B ≤ K) (hd : Disjoint B f.ker) :
    B.relIndex K = Nat.card (K ⊓ f.ker : Subgroup E) * (B.map f).relIndex (K.map f) := by
  have card_mul_rank (U V : Subgroup E) (h : U ≤ V) :
      Nat.card U * U.relIndex V = Nat.card V := by
    simpa only [Subgroup.relIndex_bot_left] using
      (Subgroup.relIndex_mul_relIndex (⊥ : Subgroup E) U V bot_le h)
  have card_eq (U : Subgroup E) :
      Nat.card (U ⊓ f.ker : Subgroup E) * Nat.card (U.map f) = Nat.card U := by
    rw [← Subgroup.relIndex_ker, ← Subgroup.inf_relIndex_left U f.ker]
    exact card_mul_rank _ _ inf_le_left
  have hB := card_eq B
  rw [disjoint_iff.mp hd, Subgroup.card_bot, one_mul] at hB
  have hm := Subgroup.relIndex_mul_relIndex (⊥ : Subgroup G) (B.map f) (K.map f)
    bot_le (Subgroup.map_mono hBK)
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, hB] at hm
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := B))
  calc
    Nat.card B * B.relIndex K = Nat.card K := card_mul_rank B K hBK
    _ = Nat.card (K ⊓ f.ker : Subgroup E) * Nat.card (K.map f) := (card_eq K).symm
    _ = Nat.card B * (Nat.card (K ⊓ f.ker : Subgroup E) * (B.map f).relIndex (K.map f)) := by
      rw [← hm]
      ac_rfl

open Classical in
/-- Each quotient fiber contributes one full-kernel term. Its remaining terms
have unchanged relative rank. -/
theorem scalar_weighted_fiber_sum {E G : Type*} [Group E] [Group G]
    [Finite E] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E) (J : Subgroup G)
    [Fintype (ExtensionFiber S B J)]
    (hBJ : B.map S.rightHom ≤ J) (hd : Disjoint B S.rightHom.ker)
    (w : ℕ → ℕ) :
    (∑ K : ExtensionFiber S B J, w (B.relIndex K.val)) =
      w (p * (B.map S.rightHom).relIndex J) +
        (Fintype.card (ExtensionFiber S B J) - 1) *
          w ((B.map S.rightHom).relIndex J) := by
  classical
  have hp : p.Prime := Fact.out
  have hcard : Nat.card S.rightHom.ker = p := by
    rw [← S.range_inl_eq_ker_rightHom,
      ← Nat.card_congr (MonoidHom.ofInjective S.inl_injective).toEquiv]
    exact (Nat.card_eq_fintype_card (α := ZMod p)).trans (ZMod.card p)
  let T : ExtensionFiber S B J :=
    ⟨J.comap S.rightHom, Subgroup.map_le_iff_le_comap.mp hBJ,
      Subgroup.map_comap_eq_self_of_surjective S.rightHom_surjective J⟩
  have hTker : S.rightHom.ker ≤ T.val := by
    intro x hx
    change S.rightHom x = 1 at hx
    change S.rightHom x ∈ J
    simp [hx]
  have hT : B.relIndex T.val = p * (B.map S.rightHom).relIndex J := by
    rw [extension_relIndex_eq S.rightHom B T.val T.property.1 hd,
      inf_eq_right.mpr hTker, hcard, T.property.2]
  have hother (K : ExtensionFiber S B J) (hK : K ≠ T) :
      B.relIndex K.val = (B.map S.rightHom).relIndex J := by
    have hdiv := Subgroup.card_dvd_of_le
      (show K.val ⊓ S.rightHom.ker ≤ S.rightHom.ker from inf_le_right)
    rw [hcard] at hdiv
    obtain ho | he := (Nat.dvd_prime hp).mp hdiv
    · rw [extension_relIndex_eq S.rightHom B K.val K.property.1 hd, ho, one_mul, K.property.2]
    · exfalso
      apply hK
      have hinf : K.val ⊓ S.rightHom.ker = S.rightHom.ker :=
        Subgroup.eq_of_le_of_card_ge inf_le_right (hcard.trans he.symm).le
      have hk : S.rightHom.ker ≤ K.val := hinf.symm.le.trans inf_le_left
      apply Subtype.ext
      change K.val = J.comap S.rightHom
      exact (by rw [Subgroup.comap_map_eq, sup_eq_left.mpr hk] :
        (K.val.map S.rightHom).comap S.rightHom = K.val).symm.trans
          (congrArg (Subgroup.comap S.rightHom) K.property.2)
  let others := (Finset.univ : Finset (ExtensionFiber S B J)).erase T
  have ho : others.card = Fintype.card (ExtensionFiber S B J) - 1 := by
    have h := Finset.card_erase_add_one (Finset.mem_univ T)
    change others.card + 1 = Fintype.card (ExtensionFiber S B J) at h
    omega
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ T), hT, add_comm]
  congr 1
  calc
    (∑ K ∈ others, w (B.relIndex K.val)) =
        ∑ _K ∈ others, w ((B.map S.rightHom).relIndex J) := by
      apply Finset.sum_congr rfl
      intro K hk
      rw [hother K (Finset.mem_erase.mp hk).1]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ho]
      rfl

open Classical in
/-- Each quotient fiber contributes one full-kernel term. Its remaining terms
have unchanged relative rank and are bounded by the split complement count. -/
theorem arbitrary_scalar_weighted_fiber_le {E G : Type*} [Group E] [Group G]
    [Finite E] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E) (J : Subgroup G)
    [Fintype (ExtensionFiber S B J)]
    (hBJ : B.map S.rightHom ≤ J) (hd : Disjoint B S.rightHom.ker)
    (hi : ((B.map S.rightHom).relIndex J : ZMod p) ≠ 0) (w : ℕ → ℕ) :
    (∑ K : ExtensionFiber S B J, w (B.relIndex K.val)) ≤
      w (p * (B.map S.rightHom).relIndex J) +
        (if (∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1) ∧
          (∃ j ∈ J, quotientConjAction S j ≠ 1) then p else 1) *
          w ((B.map S.rightHom).relIndex J) := by
  classical
  rw [scalar_weighted_fiber_sum S B J hBJ hd w]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  have h := arbitrary_scalar_fiber_bound S B J hBJ hi
  rw [Nat.card_eq_fintype_card] at h
  by_cases ha : (∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1) ∧
      (∃ j ∈ J, quotientConjAction S j ≠ 1)
  · rw [if_pos ha] at h ⊢
    omega
  · rw [if_neg ha] at h ⊢
    omega

open Classical in
/-- A complement makes the weighted fiber bound exact. -/
theorem scalar_weighted_fiber_of_complement {E G : Type*} [Group E] [Group G]
    [Finite E] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E) (J : Subgroup G)
    [Fintype (ExtensionFiber S B J)]
    (hBJ : B.map S.rightHom ≤ J) (hd : Disjoint B S.rightHom.ker)
    (C : ExtensionFiber S B J) (hC : Disjoint C.val S.rightHom.ker)
    (hi : ((B.map S.rightHom).relIndex J : ZMod p) ≠ 0) (w : ℕ → ℕ) :
    (∑ K : ExtensionFiber S B J, w (B.relIndex K.val))=
      w (p * (B.map S.rightHom).relIndex J) +
        (if (∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1) ∧
          (∃ j ∈ J, quotientConjAction S j ≠ 1) then p else 1) *
          w ((B.map S.rightHom).relIndex J) := by
  classical
  rw [scalar_weighted_fiber_sum S B J hBJ hd w, ← Nat.card_eq_fintype_card,
    scalar_fiber_card_of_complement S B J hBJ C hC hi]
  split <;> simp

open Classical in
/-- Sum the exact fiber counts with arbitrary nonnegative rank weights. -/
private theorem scalar_weighted_interval_sum {E G : Type*} [Group E] [Group G]
    [Finite E] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E)
    [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    (hd : Disjoint B S.rightHom.ker)
    (w : ℕ → ℕ) :
    (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) =
      ∑ J : {J : Subgroup G // B.map S.rightHom ≤ J},
        (w (p * (B.map S.rightHom).relIndex J.val) +
          (Nat.card (ExtensionFiber S B J.val) - 1) * w ((B.map S.rightHom).relIndex J.val)) := by
  classical
  let H := B.map S.rightHom
  let f (K : {K : Subgroup E // B ≤ K}) : {J : Subgroup G // H ≤ J} :=
    ⟨K.val.map S.rightHom, Subgroup.map_mono K.property⟩
  let e (J : {J : Subgroup G // H ≤ J}) : {K // f K = J} ≃ ExtensionFiber S B J.val :=
    { toFun := fun K => ⟨K.val.val, K.val.property, congrArg (fun j => j.val) K.property⟩
      invFun := fun K => ⟨⟨K.val, K.property.1⟩, Subtype.ext K.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g (K : {K : Subgroup E // B ≤ K}) := w (B.relIndex K.val)
  let (J : {J : Subgroup G // H ≤ J}) : Fintype (ExtensionFiber S B J.val) :=
    Fintype.ofFinite _
  change (∑ K, g K) = _
  rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv f) g, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro J _
  let gJ (K : ExtensionFiber S B J.val) := w (B.relIndex K.val)
  have he := Equiv.sum_comp (e J) gJ
  change (∑ K : {K // f K = J}, gJ (e J K)) = _
  rw [he]
  rw [Nat.card_eq_fintype_card]
  exact scalar_weighted_fiber_sum S B J.val J.property hd w

open Classical in
/-- Transfer an arbitrary nonnegative rank weight to the quotient of a
prime cyclic extension, allowing both split and nonsplit fibers. -/
theorem arbitrary_scalar_weighted_interval_le {E G : Type*} [Group E] [Group G]
    [Finite E] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E)
    [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    (hd : Disjoint B S.rightHom.ker)
    (hi : ∀ J : Subgroup G, B.map S.rightHom ≤ J →
      ((B.map S.rightHom).relIndex J : ZMod p) ≠ 0) (w : ℕ → ℕ) :
    (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) ≤
      ∑ J : {J : Subgroup G // B.map S.rightHom ≤ J},
        (w (p * (B.map S.rightHom).relIndex J.val) +
          (if (∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1) ∧
            (∃ j ∈ J.val, quotientConjAction S j ≠ 1) then p else 1) *
            w ((B.map S.rightHom).relIndex J.val)) := by
  classical
  rw [scalar_weighted_interval_sum S B hd w]
  apply Finset.sum_le_sum
  intro J _
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  have h := arbitrary_scalar_fiber_bound S B J.val J.property (hi J.val J.property)
  by_cases ha : (∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1) ∧
      (∃ j ∈ J.val, quotientConjAction S j ≠ 1)
  · rw [if_pos ha] at h ⊢
    omega
  · rw [if_neg ha] at h ⊢
    omega

open Classical in
/-- A section containing the bottom makes the weighted quotient count exact. -/
theorem split_scalar_weighted_interval_sum {E G : Type*} [Group E] [Group G]
    [Finite E] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E)
    [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    (hd : Disjoint B S.rightHom.ker)
    (s : S.Splitting) (hB : ∀ b ∈ B, s (S.rightHom b) = b)
    (hi : ∀ J : Subgroup G, B.map S.rightHom ≤ J →
      ((B.map S.rightHom).relIndex J : ZMod p) ≠ 0) (w : ℕ → ℕ) :
    (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) =
      ∑ J : {J : Subgroup G // B.map S.rightHom ≤ J},
        (w (p * (B.map S.rightHom).relIndex J.val) +
          (if (∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1) ∧
            (∃ j ∈ J.val, quotientConjAction S j ≠ 1) then p else 1) *
            w ((B.map S.rightHom).relIndex J.val)) := by
  classical
  rw [scalar_weighted_interval_sum S B hd w]
  apply Finset.sum_congr rfl
  intro J _
  let C : ExtensionFiber S B J.val :=
    ⟨J.val.map s.toMonoidHom,
      fun b hb => ⟨S.rightHom b, J.property ⟨b, hb, rfl⟩, hB b hb⟩,
      by
        rw [Subgroup.map_map]
        change J.val.map (S.rightHom.comp (s : G →* E)) = J.val
        rw [s.rightHom_comp_splitting, Subgroup.map_id]⟩
  have hC : Disjoint C.val S.rightHom.ker := by
    refine Subgroup.disjoint_def.mpr ?_
    rintro x ⟨y, _, rfl⟩ hx
    have hy : y = 1 := (s.rightHom_splitting y).symm.trans hx
    rw [hy, map_one]
  rw [scalar_fiber_card_of_complement S B J.val J.property C hC (hi J.val J.property)]
  split <;> simp

/-- The rank weight induced by a prime scalar layer on its quotient. -/
noncomputable def scalarRankWeight (p d : ℕ) (w : ℕ → ℕ) (r : ℕ) : ℕ :=
  open Classical in
  w (p * r) + (if ∃ s : ℕ, s.Prime ∧ s ∣ d ∧ s ∣ r then p else 1) * w r

/-- Scalar rank transfer preserves monotonicity under divisibility. -/
theorem scalarRankWeight_mono_dvd {p d : ℕ} (hp : p.Prime) {w : ℕ → ℕ}
    (hw : ∀ ⦃m n⦄, m ∣ n → w m ≤ w n) {m n : ℕ} (hmn : m ∣ n) :
    scalarRankWeight p d w m ≤ scalarRankWeight p d w n := by
  classical
  unfold scalarRankWeight
  apply Nat.add_le_add (hw (Nat.mul_dvd_mul_left p hmn))
  apply Nat.mul_le_mul _ (hw hmn)
  by_cases hm : ∃ s : ℕ, s.Prime ∧ s ∣ d ∧ s ∣ m
  · obtain ⟨s, hs, hd, hsm⟩ := hm
    rw [if_pos ⟨s, hs, hd, hsm⟩, if_pos ⟨s, hs, hd, hsm.trans hmn⟩]
  · rw [if_neg hm]
    split <;> first | exact hp.pos | exact le_rfl

open Classical in
private theorem scalar_quotient_marked_weight_eq {E G : Type*} [Group E] [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (H J : Subgroup G) (hHJ : H ≤ J)
    (hH : ∀ h ∈ H, quotientConjAction S h = 1)
    (hs : Squarefree H.index) (w : ℕ → ℕ) :
    w (p * H.relIndex J) +
        (if (∀ b ∈ H, quotientConjAction S b = 1) ∧
          (∃ j ∈ J, quotientConjAction S j ≠ 1) then p else 1) * w (H.relIndex J) =
      scalarRankWeight p (Nat.card (linearizeZModAction p (quotientConjAction S)).range)
        w (H.relIndex J) := by
  classical
  let ρ := linearizeZModAction p (quotientConjAction S)
  have hact := linearized_quotientConjAction_eq_one S
  have hb : ∀ b ∈ H, ρ b = 1 := fun b h => (hact b).mpr (hH b h)
  have hj : (∃ j ∈ J, quotientConjAction S j ≠ 1) ↔ (∃ j ∈ J, ρ j ≠ 1) :=
    exists_congr fun j => and_congr_right fun _ => not_congr (hact j).symm
  have he := (and_iff_right hH).trans
    (hj.trans (scalar_image_detects_relIndex H J hHJ ρ hb hs))
  unfold scalarRankWeight
  by_cases h : (∀ b ∈ H, quotientConjAction S b = 1) ∧
       (∃ j ∈ J, quotientConjAction S j ≠ 1)
  · rw [if_pos h, if_pos (he.mp h)]
  · rw [if_neg h, if_neg (fun hm => h (he.mpr hm))]

open Classical in
/-- In the squarefree bottom-trivial case the induced quotient weights depend
only on rank, with the scalar image recorded by its marked primes. -/
theorem arbitrary_scalar_marked_weighted_interval_le {E G : Type*} [Group E] [Group G]
    [Finite E] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E)
    [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    (hd : Disjoint B S.rightHom.ker)
    (hH : ∀ h ∈ B.map S.rightHom, quotientConjAction S h = 1)
    (hs : Squarefree (B.map S.rightHom).index) (hc : ¬ p ∣ (B.map S.rightHom).index)
    (w : ℕ → ℕ) :
    (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) ≤
      ∑ J : {J : Subgroup G // B.map S.rightHom ≤ J},
        scalarRankWeight p (Nat.card (linearizeZModAction p (quotientConjAction S)).range)
          w ((B.map S.rightHom).relIndex J.val) := by
  classical
  let H := B.map S.rightHom
  have hi (J : Subgroup G) (hJ : H ≤ J) : (H.relIndex J : ZMod p) ≠ 0 := by
    intro he
    exact hc (((CharP.cast_eq_zero_iff (ZMod p) p _).mp he).trans
      (Subgroup.relIndex_dvd_index_of_le hJ))
  refine (arbitrary_scalar_weighted_interval_le S B hd hi w).trans_eq ?_
  exact Finset.sum_congr rfl fun J _ =>
    scalar_quotient_marked_weight_eq S H J.val J.property hH hs w

open Classical in
/-- Exact marked rank weights for a section containing the bottom. -/
theorem split_scalar_marked_weighted_interval_sum {E G : Type*} [Group E] [Group G]
    [Finite E] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E)
    [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    (s : S.Splitting) (hB : ∀ b ∈ B, s (S.rightHom b) = b)
    (hd : Disjoint B S.rightHom.ker)
    (hH : ∀ h ∈ B.map S.rightHom, quotientConjAction S h = 1)
    (hs : Squarefree (B.map S.rightHom).index) (hc : ¬ p ∣ (B.map S.rightHom).index)
    (w : ℕ → ℕ) :
    (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) =
      ∑ J : {J : Subgroup G // B.map S.rightHom ≤ J},
        scalarRankWeight p (Nat.card (linearizeZModAction p (quotientConjAction S)).range)
          w ((B.map S.rightHom).relIndex J.val) := by
  classical
  let H := B.map S.rightHom
  have hi (J : Subgroup G) (hJ : H ≤ J) : (H.relIndex J : ZMod p) ≠ 0 := by
    intro he
    exact hc (((CharP.cast_eq_zero_iff (ZMod p) p _).mp he).trans
      (Subgroup.relIndex_dvd_index_of_le hJ))
  refine (split_scalar_weighted_interval_sum S B hd s hB hi w).trans ?_
  exact Finset.sum_congr rfl fun J _ =>
    scalar_quotient_marked_weight_eq S H J.val J.property hH hs w

/-- The quotient conjugation action of a semidirect product is its defining action. -/
theorem semidirect_quotientConjAction {N Q : Type*} [CommGroup N] [Group Q]
    (φ : Q →* MulAut N) :
    quotientConjAction (SemidirectProduct.toGroupExtension φ) = φ := by
  let R := SemidirectProduct.toGroupExtension φ
  let s := SemidirectProduct.inr_splitting φ
  ext q n
  change quotientConjAction R q n = φ q n
  have h := quotientConjAction_apply R (s q)
  rw [s.rightHom_splitting] at h
  apply R.inl_injective
  rw [h, R.inl_conjAct_comm]
  change SemidirectProduct.inr q * SemidirectProduct.inl n * (SemidirectProduct.inr q)⁻¹ =
    SemidirectProduct.inl (φ q n)
  rw [← map_inv]
  exact (SemidirectProduct.inl_aut q n).symm

open Classical in
/-- A marked comparison for the transformed rank weight lifts through a
possibly nonsplit prime cyclic extension. -/
theorem lift_marked_scalar_rank_weight {E G Q : Type} [Group E] [Group G] [Group Q]
    [Finite E] [Finite G] [Finite Q] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E)
    [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    [Fintype (Subgroup Q)]
    (hd : Disjoint B S.rightHom.ker)
    (hH : ∀ h ∈ B.map S.rightHom, quotientConjAction S h = 1)
    (hs : Squarefree (B.map S.rightHom).index) (hc : ¬ p ∣ (B.map S.rightHom).index)
    (hq : Nat.card Q = (B.map S.rightHom).index)
    (ψ : ∀ s : (Nat.card (linearizeZModAction p (quotientConjAction S)).range).primeFactors,
      Q →* Multiplicative (ZMod s.val))
    (hψ : ∀ s, Function.Surjective (ψ s)) (w : ℕ → ℕ)
    (weight_le :
      (∑ J : {J : Subgroup G // B.map S.rightHom ≤ J},
        scalarRankWeight p (Nat.card (linearizeZModAction p (quotientConjAction S)).range)
          w ((B.map S.rightHom).relIndex J.val)) ≤
      ∑ J : Subgroup Q,
        scalarRankWeight p (Nat.card (linearizeZModAction p (quotientConjAction S)).range)
          w (Nat.card J)) :
    ∃ (Δ : Type) (_ : Group Δ) (_ : Fintype (Subgroup Δ)),
      Nat.card Δ = B.index ∧
        (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) ≤
          (∑ K : Subgroup Δ, w (Nat.card K)) ∧
        ∃ π : Δ →* Q, Function.Surjective π := by
  classical
  let H := B.map S.rightHom
  let ρ := linearizeZModAction p (quotientConjAction S)
  have hb : ∀ h ∈ H, ρ h = 1 :=
    fun h hh => (linearized_quotientConjAction_eq_one S h).mpr (hH h hh)
  obtain ⟨τ, hτ⟩ := reconstructScalarAction H ρ hb hs ψ hψ
  let φ := linearActionMulAut τ
  let Δ := Multiplicative (ZMod p) ⋊[φ] Q
  let R := SemidirectProduct.toGroupExtension φ
  let s := SemidirectProduct.inr_splitting φ
  have ha := semidirect_quotientConjAction φ
  have hlin : linearizeZModAction p (quotientConjAction R) = τ := by
    rw [ha]
    ext q x
    rfl
  have hindex : ((⊥ : Subgroup Δ).map R.rightHom).index = H.index := by
    rw [Subgroup.map_bot, Subgroup.index_bot, hq]
  have hQ : ∀ h ∈ (⊥ : Subgroup Δ).map R.rightHom, quotientConjAction R h = 1 := by
    rw [Subgroup.map_bot]
    intro q hq
    rw [Subgroup.mem_bot.mp hq, map_one]
  let : Finite Δ := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Fintype (Subgroup Δ) := Fintype.ofFinite _
  let : Fintype {K : Subgroup Δ // (⊥ : Subgroup Δ) ≤ K} := Fintype.ofFinite _
  let : Fintype {J : Subgroup Q // (⊥ : Subgroup Δ).map R.rightHom ≤ J} := Fintype.ofFinite _
  have hex := split_scalar_marked_weighted_interval_sum R (⊥ : Subgroup Δ) s
    (fun b hb => by rw [Subgroup.mem_bot.mp hb, map_one]; exact map_one s)
    disjoint_bot_left hQ (hindex.symm ▸ hs) (hindex.symm ▸ hc) w
  rw [hlin, hτ] at hex
  let eΔ : Subgroup Δ ≃ {K : Subgroup Δ // (⊥ : Subgroup Δ) ≤ K} :=
    (Equiv.subtypeUnivEquiv fun _ => bot_le).symm
  let eQ : Subgroup Q ≃ {J : Subgroup Q // (⊥ : Subgroup Δ).map R.rightHom ≤ J} :=
    (Equiv.subtypeUnivEquiv fun _ => by rw [Subgroup.map_bot]; exact bot_le).symm
  rw [← Equiv.sum_comp eΔ, ← Equiv.sum_comp eQ] at hex
  have hcount :
      (∑ K : Subgroup Δ, w (Nat.card K)) =
        ∑ J : Subgroup Q, scalarRankWeight p (Nat.card ρ.range) w (Nat.card J) := by
    have eΔ_val (K : Subgroup Δ) : (eΔ K).val = K := rfl
    have eQ_val (J : Subgroup Q) : (eQ J).val = J := rfl
    simpa only [Function.comp_apply, eΔ_val, eQ_val, Subgroup.map_bot,
      Subgroup.relIndex_bot_left] using hex
  refine ⟨Δ, inferInstance, inferInstance, ?_, ?_, ⟨R.rightHom, R.rightHom_surjective⟩⟩
  · have hsize := extension_disjoint_bottom_index S B hd
    rw [hsize, Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hq, mul_comm]
  · exact ((arbitrary_scalar_marked_weighted_interval_le S B hd hH hs hc w).trans weight_le).trans_eq
      hcount.symm

/-- The quotient acts trivially exactly when the kernel is central. -/
theorem quotientConjAction_eq_one_iff_central {N E G : Type*}
    [CommGroup N] [Group E] [Group G] (S : GroupExtension N E G) :
    quotientConjAction S = 1 ↔ S.rightHom.ker ≤ Subgroup.center E := by
  rw [← S.range_inl_eq_ker_rightHom]
  constructor
  · intro h x hx
    obtain ⟨n, rfl⟩ := hx
    apply Subgroup.mem_center_iff.mpr
    intro g
    have hg : S.conjAct g = 1 := by rw [← quotientConjAction_apply, h]; rfl
    have he := S.inl_conjAct_comm (e := g) (n := n)
    rw [hg, MulAut.one_apply] at he
    calc
      g * S.inl n = (g * S.inl n * g⁻¹) * g := by simp [mul_assoc]
      _ = S.inl n * g := congrArg (· * g) he.symm
  · intro h
    ext q n
    obtain ⟨g, rfl⟩ := S.rightHom_surjective q
    change quotientConjAction S (S.rightHom g) n = n
    apply S.inl_injective
    rw [quotientConjAction_apply, S.inl_conjAct_comm]
    have hg := Subgroup.mem_center_iff.mp (h ⟨n, rfl⟩) g
    rw [hg, mul_inv_cancel_right]

open Classical in
/-- Central and bottom-nontrivial scalar actions both admit the same
product comparison for arbitrary nonnegative rank weights. -/
theorem lift_scalar_rank_weight_product {E G Q : Type} [Group E] [Group G] [Group Q]
    [Finite E] [Finite G] [Finite Q] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E)
    [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    [Fintype (Subgroup Q)]
    (hd : Disjoint B S.rightHom.ker)
    (htriv : quotientConjAction S = 1 ∨ ∃ b ∈ B.map S.rightHom, quotientConjAction S b ≠ 1)
    (hc : ¬ p ∣ (B.map S.rightHom).index) (hq : Nat.card Q = (B.map S.rightHom).index)
    (w : ℕ → ℕ)
    (weight_le :
      (∑ J : {J : Subgroup G // B.map S.rightHom ≤ J},
        (w (p * (B.map S.rightHom).relIndex J.val) + w ((B.map S.rightHom).relIndex J.val))) ≤
      ∑ J : Subgroup Q, (w (p * Nat.card J) + w (Nat.card J))) :
    ∃ _ : Fintype (Subgroup (Multiplicative (ZMod p) × Q)),
      Nat.card (Multiplicative (ZMod p) × Q) = B.index ∧
        (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) ≤
          ∑ K : Subgroup (Multiplicative (ZMod p) × Q), w (Nat.card K) := by
  classical
  let H := B.map S.rightHom
  have hi (J : Subgroup G) (hJ : H ≤ J) : (H.relIndex J : ZMod p) ≠ 0 := by
    intro he
    exact hc (((CharP.cast_eq_zero_iff (ZMod p) p _).mp he).trans
      (Subgroup.relIndex_dvd_index_of_le hJ))
  have hupper := arbitrary_scalar_weighted_interval_le S B hd hi w
  have hoff (J : Subgroup G) : ¬ ((∀ b ∈ H, quotientConjAction S b = 1) ∧
      (∃ j ∈ J, quotientConjAction S j ≠ 1)) := by
    rintro ⟨hb, j, _, hj⟩
    rcases htriv with ht | ⟨b, hbH, hbne⟩
    · exact hj (by rw [ht]; rfl)
    · exact hbne (hb b hbH)
  have hupper' := hupper.trans_eq
    (Finset.sum_congr rfl fun J _ => by rw [if_neg (hoff J.val), one_mul])
  let φ : Q →* MulAut (Multiplicative (ZMod p)) := 1
  let Δ := Multiplicative (ZMod p) ⋊[φ] Q
  let R := SemidirectProduct.toGroupExtension φ
  let s := SemidirectProduct.inr_splitting φ
  let eqProd : Δ ≃* Multiplicative (ZMod p) × Q := SemidirectProduct.mulEquivProd
  let : Finite Δ := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Fintype (Subgroup Δ) := Fintype.ofFinite _
  let : Fintype {K : Subgroup Δ // (⊥ : Subgroup Δ) ≤ K} := Fintype.ofFinite _
  let : Fintype {J : Subgroup Q // (⊥ : Subgroup Δ).map R.rightHom ≤ J} := Fintype.ofFinite _
  let : Fintype (Subgroup (Multiplicative (ZMod p) × Q)) := Fintype.ofFinite _
  have hiQ (J : Subgroup Q) (_ : (⊥ : Subgroup Δ).map R.rightHom ≤ J) :
      (((⊥ : Subgroup Δ).map R.rightHom).relIndex J : ZMod p) ≠ 0 := by
    rw [Subgroup.map_bot]
    intro he
    apply hc
    rw [← hq, ← Subgroup.index_bot]
    exact ((CharP.cast_eq_zero_iff (ZMod p) p _).mp he).trans
      (Subgroup.relIndex_dvd_index_of_le bot_le)
  have hex := split_scalar_weighted_interval_sum R (⊥ : Subgroup Δ) disjoint_bot_left s
    (fun b hb => by rw [Subgroup.mem_bot.mp hb, map_one]; exact map_one s) hiQ w
  have ha : quotientConjAction R = 1 := semidirect_quotientConjAction φ
  simp only [ha, MonoidHom.one_apply, ne_self_iff_false, and_false, exists_false,
    if_false, one_mul] at hex
  let eΔ : Subgroup Δ ≃ {K : Subgroup Δ // (⊥ : Subgroup Δ) ≤ K} :=
    (Equiv.subtypeUnivEquiv fun _ => bot_le).symm
  let eQ : Subgroup Q ≃ {J : Subgroup Q // (⊥ : Subgroup Δ).map R.rightHom ≤ J} :=
    (Equiv.subtypeUnivEquiv fun _ => by rw [Subgroup.map_bot]; exact bot_le).symm
  rw [← Equiv.sum_comp eΔ, ← Equiv.sum_comp eQ] at hex
  have eΔ_val (K : Subgroup Δ) : (eΔ K).val = K := rfl
  have eQ_val (J : Subgroup Q) : (eQ J).val = J := rfl
  have hcount :
      (∑ K : Subgroup Δ, w (Nat.card K)) =
        ∑ J : Subgroup Q, (w (p * Nat.card J) + w (Nat.card J)) := by
    simpa only [Function.comp_apply, eΔ_val, eQ_val, Subgroup.map_bot,
      Subgroup.relIndex_bot_left] using hex
  let e := eqProd.mapSubgroup.toEquiv
  have he (K : Subgroup Δ) : Nat.card (e K) = Nat.card K := by
    change Nat.card (K.map eqProd.toMonoidHom) = Nat.card K
    exact Nat.card_congr (K.equivMapOfInjective eqProd.toMonoidHom eqProd.injective).symm
  have hprod :
      (∑ K : Subgroup Δ, w (Nat.card K)) =
        ∑ K : Subgroup (Multiplicative (ZMod p) × Q), w (Nat.card K) := by
    simpa only [Function.comp_apply, he] using
      (Equiv.sum_comp e fun K => w (Nat.card K))
  refine ⟨inferInstance, ?_, ((hupper'.trans weight_le).trans_eq hcount.symm).trans_eq hprod⟩
  rw [extension_disjoint_bottom_index S B hd, Nat.card_prod, hq, mul_comm]

/-- A prime character coprime to a kernel order descends to the quotient. -/
theorem prime_character_descends_of_coprime {N E G : Type*} [Group N] [Group E] [Group G]
    (S : GroupExtension N E G) (B : Subgroup E) {s : ℕ} (hs : s.Prime)
    (hc : s.Coprime (Nat.card N))
    (χ : E →* Multiplicative (ZMod s)) (hχ : Function.Surjective χ)
    (hB : ∀ b ∈ B, χ b = 1) :
    ∃ ψ : G →* Multiplicative (ZMod s), Function.Surjective ψ ∧
      (∀ b ∈ B.map S.rightHom, ψ b = 1) ∧ ψ.comp S.rightHom = χ := by
  let : NeZero s := ⟨hs.ne_zero⟩
  have hcard : Nat.card (Multiplicative (ZMod s)) = s :=
    (Nat.card_eq_fintype_card (α := ZMod s)).trans (ZMod.card s)
  have hk : S.rightHom.ker ≤ χ.ker := by
    intro x hx
    rw [← S.range_inl_eq_ker_rightHom] at hx
    obtain ⟨n, rfl⟩ := hx
    apply MonoidHom.mem_ker.mpr
    apply orderOf_eq_one_iff.mp
    have hdiv := (orderOf_map_dvd (χ.comp S.inl) n).trans (orderOf_dvd_natCard n)
    have hdiv' := orderOf_dvd_natCard (χ (S.inl n))
    rw [hcard] at hdiv'
    exact Nat.eq_one_of_dvd_coprimes hc hdiv' hdiv
  let ψ := S.rightHom.liftOfSurjective S.rightHom_surjective ⟨χ, hk⟩
  have hψ (x : E) : ψ (S.rightHom x) = χ x := by simp [ψ]
  refine ⟨ψ, ?_, ?_, MonoidHom.ext hψ⟩
  · intro y
    obtain ⟨x, rfl⟩ := hχ y
    exact ⟨S.rightHom x, hψ x⟩
  · rintro b ⟨x, hx, rfl⟩
    exact (hψ x).trans (hB x hx)

/-- A prime character of order different from the kernel order descends to
the quotient and remains surjective and trivial on the image of the bottom. -/
theorem prime_character_descends {N E G : Type*} [Group N] [Group E] [Group G]
    (S : GroupExtension N E G) (B : Subgroup E) {p s : ℕ} (hp : p.Prime) (hs : s.Prime)
    (hN : Nat.card N = p) (hsp : s ≠ p)
    (χ : E →* Multiplicative (ZMod s)) (hχ : Function.Surjective χ)
    (hB : ∀ b ∈ B, χ b = 1) :
    ∃ ψ : G →* Multiplicative (ZMod s), Function.Surjective ψ ∧
      (∀ b ∈ B.map S.rightHom, ψ b = 1) ∧ ψ.comp S.rightHom = χ := by
  exact prime_character_descends_of_coprime S B hs
    (hN.symm ▸ (Nat.coprime_primes hs hp).mpr hsp) χ hχ hB

/-- If the layer prime is coprime to the quotient index, a surjective
character of that prime order killing the bottom identifies the extension
with a direct product and forces the kernel to be central. -/
theorem prime_character_splits_extension {N E G : Type*}
    [Group N] [Group E] [Group G] (S : GroupExtension N E G) (B : Subgroup E)
    {p : ℕ} (hp : p.Prime) (hN : Nat.card N = p)
    (hc : ¬ p ∣ (B.map S.rightHom).index)
    (χ : E →* Multiplicative (ZMod p)) (hχ : Function.Surjective χ)
    (hB : ∀ b ∈ B, χ b = 1) :
    Function.Bijective (χ.prod S.rightHom) ∧ S.rightHom.ker ≤ Subgroup.center E := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Finite N := Nat.finite_of_card_ne_zero (hN.symm ▸ hp.ne_zero)
  let : Fintype N := Fintype.ofFinite N
  let χN := χ.comp S.inl
  have hcard : Nat.card (Multiplicative (ZMod p)) = p :=
    (Nat.card_eq_fintype_card (α := ZMod p)).trans (ZMod.card p)
  have hn : χN ≠ 1 := by
    intro ht
    have hk : S.rightHom.ker ≤ χ.ker := by
      intro x hx
      rw [← S.range_inl_eq_ker_rightHom] at hx
      obtain ⟨n, rfl⟩ := hx
      change χN n = 1
      rw [ht, MonoidHom.one_apply]
    let ψ := S.rightHom.liftOfSurjective S.rightHom_surjective ⟨χ, hk⟩
    have he (x : E) : ψ (S.rightHom x) = χ x := by simp [ψ]
    have hψ : Function.Surjective ψ := by
      intro y
      obtain ⟨x, rfl⟩ := hχ y
      exact ⟨S.rightHom x, he x⟩
    have hb : B.map S.rightHom ≤ ψ.ker := by
      rintro b ⟨x, hx, rfl⟩
      change ψ (S.rightHom x) = 1
      exact (he x).trans (hB x hx)
    have h := Subgroup.index_dvd_of_le hb
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hψ, Subgroup.card_top, hcard] at h
    exact hc h
  have hinj : Function.Injective χN := by
    have hk := Subgroup.card_dvd_of_le (show χN.ker ≤ (⊤ : Subgroup N) from le_top)
    rw [Subgroup.card_top, hN] at hk
    rcases (Nat.dvd_prime hp).mp hk with h | h
    · exact χN.ker_eq_bot_iff.mp (Subgroup.card_eq_one.mp h)
    · have htop : χN.ker = ⊤ := Subgroup.eq_of_le_of_card_ge le_top
        (by rw [Subgroup.card_top, hN, h])
      exact (hn (MonoidHom.ker_eq_top_iff.mp htop)).elim
  have hsurj : Function.Surjective χN := by
    apply ((Fintype.bijective_iff_injective_and_card χN).mpr ⟨hinj, ?_⟩).surjective
    simpa only [Nat.card_eq_fintype_card] using hN.trans hcard.symm
  constructor
  · constructor
    · apply (χ.prod S.rightHom).ker_eq_bot_iff.mp
      apply le_antisymm _ bot_le
      intro x hx
      change (χ x, S.rightHom x) = (1, 1) at hx
      have hR : x ∈ S.rightHom.ker := congrArg Prod.snd hx
      rw [← S.range_inl_eq_ker_rightHom] at hR
      obtain ⟨n, rfl⟩ := hR
      have hχn : χN n = χN 1 := (congrArg Prod.fst hx).trans (map_one χN).symm
      rw [hinj hχn, map_one]
      exact Subgroup.one_mem _
    · rintro ⟨a, q⟩
      obtain ⟨x, rfl⟩ := S.rightHom_surjective q
      obtain ⟨n, hn⟩ := hsurj (a * (χ x)⁻¹)
      refine ⟨S.inl n * x, Prod.ext ?_ ?_⟩
      · change χ (S.inl n * x) = a
        rw [map_mul]
        change χN n * χ x = a
        rw [hn, mul_assoc, inv_mul_cancel, mul_one]
      · change S.rightHom (S.inl n * x) = S.rightHom x
        rw [map_mul, S.rightHom_inl, one_mul]
  · intro x hx
    rw [← S.range_inl_eq_ker_rightHom] at hx
    obtain ⟨n, rfl⟩ := hx
    apply Subgroup.mem_center_iff.mpr
    intro g
    have he : S.conjAct g n = n := by
      apply hinj
      change χ (S.inl (S.conjAct g n)) = χ (S.inl n)
      rw [S.inl_conjAct_comm, map_mul, map_mul, map_inv, mul_comm (χ g), mul_inv_cancel_right]
    have hh := S.inl_conjAct_comm (e := g) (n := n)
    rw [he] at hh
    calc
      g * S.inl n = (g * S.inl n * g⁻¹) * g := by simp [mul_assoc]
      _ = S.inl n * g := congrArg (· * g) hh.symm

/-- A noncentral prime layer cannot support a bottom-trivial character of
its own prime order. Every other prime character can be recovered in a
comparison group projecting onto a quotient model retaining those characters. -/
theorem prime_characters_transport_noncentral {N E G Q Δ : Type*}
    [Group N] [Group E] [Group G] [Group Q] [Group Δ]
    (S : GroupExtension N E G) (B : Subgroup E)
    {p : ℕ} (hp : p.Prime) (hN : Nat.card N = p)
    (hc : ¬ p ∣ (B.map S.rightHom).index) (hnc : ¬ S.rightHom.ker ≤ Subgroup.center E)
    (π : Δ →* Q) (hπ : Function.Surjective π)
    (retain : ∀ r : ℕ, r.Prime → ∀ ψ : G →* Multiplicative (ZMod r),
      Function.Surjective ψ → (∀ b ∈ B.map S.rightHom, ψ b = 1) →
      ∃ η : Q →* Multiplicative (ZMod r), Function.Surjective η)
    {r : ℕ} (hr : r.Prime) (χ : E →* Multiplicative (ZMod r))
    (hχ : Function.Surjective χ) (hB : ∀ b ∈ B, χ b = 1) :
    ∃ η : Δ →* Multiplicative (ZMod r), Function.Surjective η := by
  have hrp : r ≠ p := by
    rintro rfl
    exact hnc (prime_character_splits_extension S B hp hN hc χ hχ hB).2
  obtain ⟨ψ, hψ, hbot, _⟩ := prime_character_descends S B hp hr hN hrp χ hχ hB
  obtain ⟨η, hη⟩ := retain r hr ψ hψ hbot
  exact ⟨η.comp π, hη.comp hπ⟩

/-- A comparison group retains the bottom-trivial prime characters of an
interval if it has a surjective character of each required prime order. -/
def RetainsPrimeCharacters {G Q : Type*} [Group G] [Group Q] (H : Subgroup G) : Prop :=
  ∀ r : ℕ, r.Prime → ∀ χ : G →* Multiplicative (ZMod r),
    Function.Surjective χ → (∀ h ∈ H, χ h = 1) →
    ∃ η : Q →* Multiplicative (ZMod r), Function.Surjective η

open Classical in
/-- The comparison has the required order, retains prime characters, and
dominates the weighted interval. -/
def HasMarkedRankComparison {G : Type} [Group G] (H : Subgroup G)
    [Fintype {K : Subgroup G // H ≤ K}] (w : ℕ → ℕ) : Prop :=
  ∃ (Q : Type) (_ : Group Q) (_ : Fintype (Subgroup Q)),
    Nat.card Q = H.index ∧ RetainsPrimeCharacters (Q := Q) H ∧
      (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) ≤
        ∑ J : Subgroup Q, w (Nat.card J)

open Classical in
/-- Lift the needed weighted quotient comparison through an
avoided prime cyclic layer of a squarefree interval, retaining the characters
needed by the next layer. -/
theorem lift_squarefree_prime_layer {E G : Type} [Group E] [Group G] [Finite E] [Finite G]
    {p : ℕ} [Fact p.Prime] (S : GroupExtension (Multiplicative (ZMod p)) E G)
    (B : Subgroup E) [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    (hd : Disjoint B S.rightHom.ker)
    (hs : Squarefree (B.map S.rightHom).index) (hc : ¬ p ∣ (B.map S.rightHom).index)
    (w : ℕ → ℕ)
    (product : (quotientConjAction S = 1 ∨
      ∃ b ∈ B.map S.rightHom, quotientConjAction S b ≠ 1) →
      HasMarkedRankComparison (B.map S.rightHom) (fun r => w (p * r) + w r))
    (scalar : (∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1) →
      HasMarkedRankComparison (B.map S.rightHom)
        (scalarRankWeight p (Nat.card (linearizeZModAction p (quotientConjAction S)).range) w)) :
    HasMarkedRankComparison B w := by
  classical
  have hp : p.Prime := Fact.out
  have hcard : Nat.card (Multiplicative (ZMod p)) = p :=
    (Nat.card_eq_fintype_card (α := ZMod p)).trans (ZMod.card p)
  let H := B.map S.rightHom
  by_cases hprod : quotientConjAction S = 1 ∨ ∃ b ∈ H, quotientConjAction S b ≠ 1
  · obtain ⟨Q, _, _, hq, hret, hwt⟩ := product hprod
    let : Finite Q := Nat.finite_of_card_ne_zero (hq.symm ▸ H.index_ne_zero_of_finite)
    obtain ⟨_, hsize, hcount⟩ := lift_scalar_rank_weight_product S B hd hprod hc hq w hwt
    refine ⟨Multiplicative (ZMod p) × Q, inferInstance, inferInstance, hsize, ?_, hcount⟩
    intro r hr χ hχ hB
    by_cases hrp : r = p
    · subst r
      exact ⟨MonoidHom.fst _ _, fun a => ⟨(a, 1), rfl⟩⟩
    · obtain ⟨ψ, hψ, hbot, _⟩ := prime_character_descends S B hp hr hcard hrp χ hχ hB
      obtain ⟨η, hη⟩ := hret r hr ψ hψ hbot
      exact ⟨η.comp (MonoidHom.snd _ _), hη.comp (fun q => ⟨(1, q), rfl⟩)⟩
  · have hH : ∀ b ∈ H, quotientConjAction S b = 1 := by
      intro b hb
      by_contra hn
      exact hprod (Or.inr ⟨b, hb, hn⟩)
    have hnc : ¬ S.rightHom.ker ≤ Subgroup.center E :=
      fun h => hprod (Or.inl ((quotientConjAction_eq_one_iff_central S).mpr h))
    let ρ := linearizeZModAction p (quotientConjAction S)
    obtain ⟨Q, _, _, hq, hret, hwt⟩ := scalar hH
    let : Finite Q := Nat.finite_of_card_ne_zero (hq.symm ▸ H.index_ne_zero_of_finite)
    have hb : ∀ h ∈ H, ρ h = 1 := fun h hh => (linearized_quotientConjAction_eq_one S h).mpr (hH h hh)
    have hmarks (r : (Nat.card ρ.range).primeFactors) :
        ∃ ψ : Q →* Multiplicative (ZMod r.val), Function.Surjective ψ := by
      have hr := Nat.mem_primeFactors.mp r.property
      obtain ⟨χ, hχ, hχbot⟩ := prime_character_of_scalar_image H ρ hb hr.2.1
      exact hret r.val hr.1 χ hχ hχbot
    choose ψ hψ using hmarks
    obtain ⟨Δ, _, _, hsize, hcount, π, hπ⟩ :=
      lift_marked_scalar_rank_weight S B hd hH hs hc hq ψ hψ w hwt
    exact ⟨Δ, inferInstance, inferInstance, hsize,
      fun _ hr χ hχ hB => prime_characters_transport_noncentral S B hp hcard hc hnc π hπ
        hret hr χ hχ hB, hcount⟩

/-- A prime character restricts surjectively to a subgroup unless its prime
is supplied by the index of that subgroup. -/
theorem prime_character_restrict_or_dvd_index {G : Type*} [Group G]
    (T : Subgroup G) {r : ℕ} (hr : r.Prime)
    (χ : G →* Multiplicative (ZMod r)) (hχ : Function.Surjective χ) :
    Function.Surjective (χ.comp T.subtype) ∨ r ∣ T.index := by
  let : NeZero r := ⟨hr.ne_zero⟩
  let ψ := χ.comp T.subtype
  have hc : Nat.card (Multiplicative (ZMod r)) = r :=
    (Nat.card_eq_fintype_card (α := ZMod r)).trans (ZMod.card r)
  have hd := Subgroup.card_dvd_of_le (show ψ.range ≤ ⊤ from le_top)
  rw [Subgroup.card_top, hc] at hd
  rcases (Nat.dvd_prime hr).mp hd with h1 | h2
  · have hb := Subgroup.card_eq_one.mp h1
    have hk : T ≤ χ.ker := by
      intro t ht
      have hh : χ t ∈ ψ.range := ⟨⟨t, ht⟩, rfl⟩
      rw [hb] at hh
      exact Subgroup.mem_bot.mp hh
    have hi := Subgroup.index_dvd_of_le hk
    right
    rwa [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hχ, Subgroup.card_top, hc] at hi
  · have ht : ψ.range = ⊤ := Subgroup.eq_of_le_of_card_ge le_top
      (by rw [Subgroup.card_top, hc, h2])
    exact Or.inl (MonoidHom.range_eq_top.mp ht)

/-- If a minimal normal layer meets the bottom in a nonnormal subgroup,
its prime cannot be marked when it is coprime to the quotient index. -/
theorem prime_character_impossible_of_nonnormal_intersection {G : Type*} [Group G]
    (H N : Subgroup G) [N.Normal]
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hnon : ¬ (H ⊓ N).Normal)
    {p : ℕ} (hp : p.Prime) (hc : ¬ p ∣ (H.map (QuotientGroup.mk' N)).index)
    (χ : G →* Multiplicative (ZMod p)) (hχ : Function.Surjective χ)
    (hH : ∀ h ∈ H, χ h = 1) : False := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hb : H ≤ χ.ker := fun h hh => hH h hh
  rcases hmin (χ.ker ⊓ N) inferInstance inf_le_right with hker | hker
  · have he : H ⊓ N = ⊥ :=
      le_antisymm ((inf_le_inf_right N hb).trans hker.le) bot_le
    exact hnon (he.symm ▸ (inferInstance : (⊥ : Subgroup G).Normal))
  · have hn : N ≤ χ.ker := hker.symm.le.trans inf_le_left
    have hi := Subgroup.index_dvd_of_le (sup_le hb hn)
    have hcard : Nat.card (Multiplicative (ZMod p)) = p :=
      (Nat.card_eq_fintype_card (α := ZMod p)).trans (ZMod.card p)
    have hquot : (H.map (QuotientGroup.mk' N)).index = (H ⊔ N).index := by
      rw [Subgroup.index_map, QuotientGroup.ker_mk',
        MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N), Subgroup.index_top, mul_one]
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hχ, Subgroup.card_top, hcard, ← hquot] at hi
    exact hc hi

/-- The subgroup comparison padded by its index retains all ambient marks. -/
theorem padded_subgroup_retains_prime_characters {G Q : Type*} [Group G] [Group Q]
    (H T : Subgroup G)
    (retain : RetainsPrimeCharacters (Q := Q) (H.subgroupOf T)) :
    RetainsPrimeCharacters (Q := Q × Multiplicative (ZMod T.index)) H := by
  intro r hr χ hχ hH
  rcases prime_character_restrict_or_dvd_index T hr χ hχ with hsurj | hd
  · obtain ⟨η, hη⟩ := retain r hr (χ.comp T.subtype) hsurj (fun t ht => hH t.val ht)
    exact ⟨η.comp (MonoidHom.fst _ _), hη.comp (fun q => ⟨(q, 1), rfl⟩)⟩
  · let η : Multiplicative (ZMod T.index) →* Multiplicative (ZMod r) :=
      (ZMod.castHom hd (ZMod r)).toAddMonoidHom.toMultiplicative
    have hη : Function.Surjective η := ZMod.castHom_surjective hd
    exact ⟨η.comp (MonoidHom.snd _ _), hη.comp (fun x => ⟨(1, x), rfl⟩)⟩

/-- The quotient comparison padded by the layer prime retains all ambient marks. -/
theorem padded_pgroup_quotient_retains_prime_characters {E G Q N : Type*}
    [Group E] [Group G] [Group Q] [Group N]
    (S : GroupExtension N E G) (H : Subgroup E) {p a : ℕ} (hp : p.Prime)
    (hN : Nat.card N = p ^ a)
    (retain : RetainsPrimeCharacters (Q := Q) (H.map S.rightHom)) :
    RetainsPrimeCharacters (Q := Q × Multiplicative (ZMod p)) H := by
  intro r hr χ hχ hH
  by_cases hrp : r = p
  · subst r
    exact ⟨MonoidHom.snd _ _, fun x => ⟨(1, x), rfl⟩⟩
  · have hc : r.Coprime (Nat.card N) := by
      rw [hN]
      exact ((Nat.coprime_primes hr hp).mpr hrp).pow_right _
    obtain ⟨ψ, hψ, hbot, _⟩ := prime_character_descends_of_coprime S H hr hc χ hχ hH
    obtain ⟨η, hη⟩ := retain r hr ψ hψ hbot
    exact ⟨η.comp (MonoidHom.fst _ _), hη.comp (fun q => ⟨(q, 1), rfl⟩)⟩

/-- Two fibers admitting complements have equal size when their quotient
action and projected bottoms agree. No coprimality is required. -/
theorem scalar_fiber_card_congr_of_complements {E E' G : Type*}
    [Group E] [Group E'] [Group G] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G)
    (R : GroupExtension (Multiplicative (ZMod p)) E' G)
    (B : Subgroup E) (C : Subgroup E') (J : Subgroup G)
    (hH : B.map S.rightHom = C.map R.rightHom)
    (ha : quotientConjAction S = quotientConjAction R)
    (K : ExtensionFiber S B J) (L : ExtensionFiber R C J)
    (hK : Disjoint K.val S.rightHom.ker) (hL : Disjoint L.val R.rightHom.ker) :
    Nat.card (ExtensionFiber S B J) = Nat.card (ExtensionFiber R C J) := by
  let s := extensionFiberSplitting K hK
  let r := extensionFiberSplitting L hL
  have he : s.conjAct = r.conjAct := by
    change (extensionFiberSplitting K hK).conjAct = (extensionFiberSplitting L hL).conjAct
    rw [restrictExtension_splitting_conjAct, restrictExtension_splitting_conjAct, ha]
  have hb : (B.map S.rightHom).subgroupOf J = (C.map R.rightHom).subgroupOf J :=
    congrArg (fun H : Subgroup G => H.subgroupOf J) hH
  calc
    Nat.card (ExtensionFiber S B J) =
        Nat.card (FullProjection ((B.map S.rightHom).subgroupOf J)
          (linearizeZModAction p s.conjAct)) :=
      (Nat.card_congr (extensionFiberEquivOvergroups K hK)).trans
        (Nat.card_congr (extensionOvergroupsEquivSplit (restrictExtension S J) s _))
    _ = Nat.card (FullProjection ((C.map R.rightHom).subgroupOf J)
          (linearizeZModAction p r.conjAct)) := by rw [he, hb]
    _ = Nat.card (ExtensionFiber R C J) :=
      ((Nat.card_congr (extensionFiberEquivOvergroups L hL)).trans
        (Nat.card_congr (extensionOvergroupsEquivSplit (restrictExtension R J) r _))).symm

/-- A matching complement model bounds each prime-cyclic quotient fiber
even when the layer prime divides its relative index. -/
theorem scalar_fiber_card_le_of_complement_model {E E' G : Type*}
    [Group E] [Group E'] [Group G] [Finite E'] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G)
    (R : GroupExtension (Multiplicative (ZMod p)) E' G)
    (B : Subgroup E) (C : Subgroup E') (J : Subgroup G)
    (hH : B.map S.rightHom = C.map R.rightHom)
    (ha : quotientConjAction S = quotientConjAction R)
    (L : ExtensionFiber R C J) (hL : Disjoint L.val R.rightHom.ker) :
    Nat.card (ExtensionFiber S B J) ≤ Nat.card (ExtensionFiber R C J) := by
  classical
  by_cases h : ∃ K : ExtensionFiber S B J, Disjoint K.val S.rightHom.ker
  · obtain ⟨K, hK⟩ := h
    exact (scalar_fiber_card_congr_of_complements S R B C J hH ha K L hK hL).le
  · have hp : p.Prime := Fact.out
    have hc : Nat.card S.rightHom.ker = p := by
      rw [← S.range_inl_eq_ker_rightHom,
        ← Nat.card_congr (MonoidHom.ofInjective S.inl_injective).toEquiv]
      exact (Nat.card_eq_fintype_card (α := ZMod p)).trans (ZMod.card p)
    let : Nonempty (ExtensionFiber R C J) := ⟨L⟩
    exact (ext_fiber_card_le_one_without_complement hp hc h).trans (Nat.card_pos (α := ExtensionFiber R C J))

open Classical in
/-- Arbitrary nonnegative rank weights can be compared with a model
whose section contains the bottom, even at repeated prime indices. -/
theorem scalar_weighted_interval_le_of_split_model {E E' G : Type*}
    [Group E] [Group E'] [Group G] [Finite E] [Finite E'] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G)
    (R : GroupExtension (Multiplicative (ZMod p)) E' G)
    (B : Subgroup E) (C : Subgroup E')
    [Fintype {K : Subgroup E // B ≤ K}] [Fintype {L : Subgroup E' // C ≤ L}]
    (hdB : Disjoint B S.rightHom.ker) (hdC : Disjoint C R.rightHom.ker)
    (hH : B.map S.rightHom = C.map R.rightHom)
    (ha : quotientConjAction S = quotientConjAction R)
    (s : R.Splitting) (hC : ∀ c ∈ C, s (R.rightHom c) = c) (w : ℕ → ℕ) :
    (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) ≤
      ∑ L : {L : Subgroup E' // C ≤ L}, w (C.relIndex L.val) := by
  classical
  let H := B.map S.rightHom
  let H' := C.map R.rightHom
  have hHe : H = H' := hH
  let : Fintype {J : Subgroup G // H ≤ J} := Fintype.ofFinite _
  let : Fintype {J : Subgroup G // H' ≤ J} := Fintype.ofFinite _
  let e : {J : Subgroup G // H ≤ J} ≃ {J : Subgroup G // H' ≤ J} :=
    { toFun := fun J => ⟨J.val, hHe ▸ J.property⟩
      invFun := fun J => ⟨J.val, hHe.symm ▸ J.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [scalar_weighted_interval_sum S B hdB w, scalar_weighted_interval_sum R C hdC w,
    ← Equiv.sum_comp e]
  apply Finset.sum_le_sum
  intro J _
  have he : (e J).val = J.val := rfl
  change w (p * H.relIndex J.val) + (Nat.card (ExtensionFiber S B J.val) - 1) * w (H.relIndex J.val) ≤
    w (p * H'.relIndex (e J).val) + (Nat.card (ExtensionFiber R C (e J).val) - 1) *
      w (H'.relIndex (e J).val)
  rw [he, ← hHe]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  apply Nat.sub_le_sub_right
  let L : ExtensionFiber R C J.val :=
    ⟨J.val.map s.toMonoidHom,
      fun c hc => ⟨R.rightHom c, (e J).property ⟨c, hc, rfl⟩, hC c hc⟩,
      by
        rw [Subgroup.map_map]
        change J.val.map (R.rightHom.comp (s : G →* E')) = J.val
        rw [s.rightHom_comp_splitting, Subgroup.map_id]⟩
  have hL : Disjoint L.val R.rightHom.ker := by
    refine Subgroup.disjoint_def.mpr ?_
    rintro x ⟨y, _, rfl⟩ hx
    have hy : y = 1 := (s.rightHom_splitting y).symm.trans hx
    rw [hy, map_one]
  exact scalar_fiber_card_le_of_complement_model S R B C J.val hH ha L hL

open Classical in
/-- The canonical split model of an avoided prime cyclic layer dominates
every nonnegative rank weight at the same bottom index. -/
theorem scalar_split_replacement_rank_weight {E G : Type*}
    [Group E] [Group G] [Finite E] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E)
    [Fintype {K : Subgroup E // B ≤ K}]
    (hd : Disjoint B S.rightHom.ker) (w : ℕ → ℕ) :
    let φ := quotientConjAction S
    let Δ := Multiplicative (ZMod p) ⋊[φ] G
    let C := (B.map S.rightHom).map (SemidirectProduct.inr : G →* Δ)
    ∃ _ : Fintype {L : Subgroup Δ // C ≤ L}, C.index = B.index ∧
      (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) ≤
        ∑ L : {L : Subgroup Δ // C ≤ L}, w (C.relIndex L.val) := by
  classical
  let H := B.map S.rightHom
  let φ := quotientConjAction S
  let Δ := Multiplicative (ZMod p) ⋊[φ] G
  let C := H.map (SemidirectProduct.inr : G →* Δ)
  let R := SemidirectProduct.toGroupExtension φ
  let s := SemidirectProduct.inr_splitting φ
  let : Finite Δ := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Fintype {L : Subgroup Δ // C ≤ L} := Fintype.ofFinite _
  have hmap : C.map R.rightHom = H := by
    change (H.map s.toMonoidHom).map R.rightHom = H
    rw [Subgroup.map_map]
    change H.map (R.rightHom.comp (s : G →* Δ)) = H
    rw [s.rightHom_comp_splitting, Subgroup.map_id]
  have hC : ∀ c ∈ C, s (R.rightHom c) = c := by
    rintro c ⟨g, _, rfl⟩
    change s (R.rightHom (s g)) = s g
    rw [s.rightHom_splitting]
  have hdC : Disjoint C R.rightHom.ker := by
    apply Subgroup.disjoint_def.mpr
    intro c hc hker
    change R.rightHom c = 1 at hker
    have hh := hC c hc
    rw [hker, map_one] at hh
    exact hh.symm
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [extension_disjoint_bottom_index R C hdC, hmap, extension_disjoint_bottom_index S B hd]
  · exact scalar_weighted_interval_le_of_split_model S R B C hd hdC hmap.symm
      (semidirect_quotientConjAction φ).symm s hC w

/-- If two relative cocycles agree on a subgroup of invertible index, their
difference is principal with parameter fixed by the bottom. -/
theorem relative_cocycle_sub_principal_of_agree {G F V : Type*}
    [Group G] [Finite G] [Field F] [AddCommGroup V] [Module F V]
    (H P : Subgroup G) (ρ : G →* V ≃ₗ[F] V) (hi : (P.index : F) ≠ 0)
    (c d : RelativeCocycles H ρ) (he : ∀ g ∈ P, c.val g = d.val g) :
    ∃ v : V, (∀ h ∈ H, ρ h v = v) ∧ ∀ g, c.val g - d.val g = v - ρ g v := by
  let z (g : G) := c.val g - d.val g
  have hz (x y : G) : z (x * y) = z x + ρ x (z y) := by
    change c.val (x * y) - d.val (x * y) =
      (c.val x - d.val x) + ρ x (c.val y - d.val y)
    rw [c.property.1, d.property.1, map_sub]
    abel
  obtain ⟨v, _, h⟩ := relative_cocycle_principal P ρ hi z hz
    (fun g hg => sub_eq_zero.mpr (he g hg))
  refine ⟨v, ?_, h⟩
  intro g hg
  have hh := h g
  change c.val g - d.val g = v - ρ g v at hh
  rw [c.property.2 g hg, d.property.2 g hg, sub_self] at hh
  exact (sub_eq_zero.mp hh.symm).symm

open Classical in
/-- Restricting scalar cocycles to a subgroup of invertible index costs at
most one field parameter, and no parameter when the bottom acts nontrivially
or the ambient action is trivial. -/
theorem scalar_relative_cocycles_card_le_restrict {G F : Type*}
    [Group G] [Finite G] [Field F] [Finite F]
    (H P : Subgroup G) (ρ : G →* F ≃ₗ[F] F) (hi : (P.index : F) ≠ 0) :
    Nat.card (RelativeCocycles H ρ) ≤
      (if (∀ h ∈ H, ρ h = 1) ∧ (∃ g : G, ρ g ≠ 1) then Nat.card F else 1) *
        Nat.card (RelativeCocycles (H.subgroupOf P) (ρ.comp P.subtype)) := by
  classical
  let restrict (c : RelativeCocycles H ρ) :
      RelativeCocycles (H.subgroupOf P) (ρ.comp P.subtype) :=
    ⟨fun g => c.val g.val, fun x y => c.property.1 x.val y.val,
      fun h hh => c.property.2 h.val hh⟩
  have hdiff (c d : RelativeCocycles H ρ) (he : restrict c = restrict d) :
      ∃ v : F, (∀ h ∈ H, ρ h v = v) ∧ ∀ g, c.val g - d.val g = v - ρ g v :=
    relative_cocycle_sub_principal_of_agree H P ρ hi c d
      (fun g hg => congrArg (fun z => z.val ⟨g, hg⟩) he)
  by_cases ha : (∀ h ∈ H, ρ h = 1) ∧ (∃ g : G, ρ g ≠ 1)
  · rw [if_pos ha]
    obtain ⟨g, hg⟩ := ha.2
    let f (c : RelativeCocycles H ρ) := (c.val g, restrict c)
    have hf : Function.Injective f := by
      intro c d h
      obtain ⟨v, _, hv⟩ := hdiff c d (congrArg Prod.snd h)
      have he := hv g
      rw [show c.val g = d.val g from congrArg Prod.fst h, sub_self] at he
      have hzero := scalar_fixed_eq_zero hg (sub_eq_zero.mp he.symm).symm
      apply Subtype.ext
      funext x
      exact sub_eq_zero.mp (by simpa [hzero] using hv x)
    exact (Nat.card_le_card_of_injective f hf).trans_eq (Nat.card_prod _ _)
  · rw [if_neg ha, one_mul]
    apply Nat.card_le_card_of_injective restrict
    intro c d h
    obtain ⟨v, hb, hv⟩ := hdiff c d h
    have hz (g : G) : v - ρ g v = 0 := by
      by_cases he : ρ g = 1
      · rw [he]
        exact sub_self _
      · have hb' : ¬ ∀ h ∈ H, ρ h = 1 := fun hh => ha ⟨hh, g, he⟩
        push Not at hb'
        obtain ⟨x, hx, hx'⟩ := hb'
        rw [scalar_fixed_eq_zero hx' (hb x hx), map_zero, sub_self]
    apply Subtype.ext
    funext g
    exact sub_eq_zero.mp ((hv g).trans (hz g))

/-- Prime characters trivial on the bottom are linearly independent as
complex-valued functions on its left cosets, so their count is at most the index. -/
theorem relative_prime_character_card_le_index {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) {p : ℕ} [NeZero p] :
    Nat.card {χ : G →* Multiplicative (ZMod p) // ∀ h ∈ H, χ h = 1} ≤ H.index := by
  classical
  let C := {χ : G →* Multiplicative (ZMod p) // ∀ h ∈ H, χ h = 1}
  let : Finite (G →* Multiplicative (ZMod p)) :=
    Finite.of_injective (fun χ : G →* Multiplicative (ZMod p) => (χ : G → Multiplicative (ZMod p)))
      DFunLike.coe_injective
  let : Fintype C := Fintype.ofFinite _
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  let e : Multiplicative (ZMod p) ≃* rootsOfUnity p ℂ :=
    (ZMod.ringEquivCongr (Complex.card_rootsOfUnity p).symm).toAddEquiv.toMultiplicative.trans
      (zmodCyclicMulEquiv (inferInstance : IsCyclic (rootsOfUnity p ℂ)))
  let f : Multiplicative (ZMod p) →* ℂ := (Units.coeHom ℂ).comp
    ((rootsOfUnity p ℂ).subtype.comp e.toMonoidHom)
  have hf : Function.Injective f :=
    Units.val_injective.comp (Subtype.coe_injective.comp e.injective)
  let χc (χ : C) := f.comp χ.val
  have hc : Function.Injective χc := by
    intro χ ψ he
    apply Subtype.ext
    ext x
    exact hf (DFunLike.congr_fun he x)
  let onCosets (χ : C) : G ⧸ H → ℂ := Quotient.lift (χc χ) (by
    intro x y he
    change QuotientGroup.leftRel H x y at he
    rw [QuotientGroup.leftRel_apply] at he
    have hh := χ.property (x⁻¹ * y) he
    have heq : χ.val x = χ.val y := by
      calc
        χ.val x = χ.val x * χ.val (x⁻¹ * y) := by rw [hh, mul_one]
        _ = χ.val y := by rw [← map_mul, mul_inv_cancel_left]
    exact congrArg f heq)
  let pullback : (G ⧸ H → ℂ) →ₗ[ℂ] (G → ℂ) :=
    { toFun := fun g x => g (QuotientGroup.mk x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hli : LinearIndependent ℂ onCosets := by
    apply LinearIndependent.of_comp pullback
    exact (linearIndependent_monoidHom G ℂ).comp χc hc
  change Nat.card C ≤ Nat.card (G ⧸ H)
  have h := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at h
  simpa only [Nat.card_eq_fintype_card] using h

open Classical in
/-- If the restricting subgroup acts trivially, the repeated-prime
cocycle bound is its relative index times at most one field parameter. -/
theorem scalar_relative_cocycles_card_le_index_of_restrict_trivial {G : Type*}
    [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (H P : Subgroup G) (ρ : G →* ZMod p ≃ₗ[ZMod p] ZMod p)
    (hi : (P.index : ZMod p) ≠ 0) (hP : ∀ g ∈ P, ρ g = 1) :
    Nat.card (RelativeCocycles H ρ) ≤
      (if (∀ h ∈ H, ρ h = 1) ∧ (∃ g : G, ρ g ≠ 1) then p else 1) *
        (H.subgroupOf P).index := by
  classical
  let I := H.subgroupOf P
  let τ := ρ.comp P.subtype
  let : Finite (P →* Multiplicative (ZMod p)) :=
    Finite.of_injective (fun χ : P →* Multiplicative (ZMod p) => (χ : P → Multiplicative (ZMod p)))
      DFunLike.coe_injective
  let f (c : RelativeCocycles I τ) :
      {χ : P →* Multiplicative (ZMod p) // ∀ h ∈ I, χ h = 1} :=
    ⟨{ toFun := fun x => Multiplicative.ofAdd (c.val x)
       map_one' := by
         change c.val 1 = 0
         exact c.property.2 1 I.one_mem
       map_mul' := fun x y => by
         change c.val (x * y) = c.val x + c.val y
         have h := c.property.1 x y
         change c.val (x * y) = c.val x + ρ x.val (c.val y) at h
         rw [hP x.val x.property] at h
         exact h },
      fun h hh => c.property.2 h hh⟩
  have hf : Function.Injective f := by
    intro c d h
    apply Subtype.ext
    funext x
    exact congrArg (fun z => Multiplicative.toAdd (z.val x)) h
  have hrestrict := (Nat.card_le_card_of_injective f hf).trans
    (relative_prime_character_card_le_index (p := p) I)
  have h := scalar_relative_cocycles_card_le_restrict H P ρ hi
  rw [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] at h
  exact h.trans (Nat.mul_le_mul_left _ hrestrict)

open Classical in
/-- A Sylow subgroup acts trivially on the scalar line. Restriction therefore
bounds the relative cocycles by the Sylow relative index with at most a factor
of the layer prime, including when that prime repeats in the quotient index. -/
theorem scalar_relative_cocycles_card_le_sylow_index {G : Type*}
    [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (H : Subgroup G) (P : Sylow p G)
    (ρ : G →* ZMod p ≃ₗ[ZMod p] ZMod p) :
    Nat.card (RelativeCocycles H ρ) ≤
      (if (∀ h ∈ H, ρ h = 1) ∧ (∃ g : G, ρ g ≠ 1) then p else 1) *
        (H.subgroupOf (P : Subgroup G)).index := by
  classical
  have hp : p.Prime := Fact.out
  have hi : ((P : Subgroup G).index : ZMod p) ≠ 0 := by
    intro he
    exact P.not_dvd_index ((CharP.cast_eq_zero_iff (ZMod p) p _).mp he)
  apply scalar_relative_cocycles_card_le_index_of_restrict_trivial H (P : Subgroup G) ρ hi
  intro g hg
  let ψ := (scalarUnit (ZMod p)).comp (ρ.comp (P : Subgroup G).subtype)
  let x : (P : Subgroup G) := ⟨g, hg⟩
  obtain ⟨k, hk⟩ := P.isPGroup'.exists_orderOf_dvd_pow x
  have hd := (orderOf_map_dvd ψ x).trans hk
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hc : (p ^ k).Coprime (p - 1) :=
    ((Nat.coprime_self_sub_right hp.one_lt.le).mpr (Nat.coprime_one_right p)).pow_left _
  have hn := orderOf_dvd_natCard (ψ x)
  rw [hcard] at hn
  apply scalarUnit_injective (ZMod p)
  rw [map_one]
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc hd hn)

/-- A Sylow subgroup containing a Sylow subgroup of the bottom sees precisely
the prime-power part of the relative index. -/
theorem exists_sylow_relative_index_eq_prime_part {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (H : Subgroup G) :
    ∃ P : Sylow p G, (H.subgroupOf (P : Subgroup G)).index = p ^ H.index.factorization p := by
  classical
  have hp : p.Prime := Fact.out
  let Q : Sylow p H := default
  obtain ⟨P, hP⟩ := Q.exists_comap_subtype_eq
  have hPH : (P : Subgroup G).subgroupOf H = (Q : Subgroup H) :=
    hP
  let A := H.subgroupOf (P : Subgroup G)
  have hm : A.index * (P : Subgroup G).index = (Q : Subgroup H).index * H.index := by
    rw [← hPH]
    change H.relIndex (P : Subgroup G) * (P : Subgroup G).index =
      (P : Subgroup G).relIndex H * H.index
    rw [← Subgroup.inf_relIndex_right H (P : Subgroup G),
      ← Subgroup.inf_relIndex_left H (P : Subgroup G),
      Subgroup.relIndex_mul_index inf_le_right, Subgroup.relIndex_mul_index inf_le_left]
  obtain ⟨a, ha⟩ := P.isPGroup'.exists_card_eq
  have hd : A.index ∣ p ^ a := ha ▸ A.index_dvd_card
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hd
  have he := congrArg (fun n : ℕ => n.factorization p) hm
  change (A.index * (P : Subgroup G).index).factorization p =
    ((Q : Subgroup H).index * H.index).factorization p at he
  rw [Nat.factorization_mul A.index_ne_zero_of_finite (P : Subgroup G).index_ne_zero_of_finite,
    Nat.factorization_mul (Q : Subgroup H).index_ne_zero_of_finite H.index_ne_zero_of_finite,
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd P.not_dvd_index,
    Nat.factorization_eq_zero_of_not_dvd Q.not_dvd_index, add_zero, zero_add,
    hk, hp.factorization_pow, Finsupp.single_eq_same] at he
  exact ⟨P, hk.trans (congrArg (p ^ ·) he)⟩

open Classical in
/-- Relative scalar cocycles are bounded by the prime-power part of the
relative index, with at most one extra scalar parameter. -/
theorem scalar_relative_cocycles_card_le_prime_part {G : Type*}
    [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (H : Subgroup G)
    (ρ : G →* ZMod p ≃ₗ[ZMod p] ZMod p) :
    Nat.card (RelativeCocycles H ρ) ≤
      (if (∀ h ∈ H, ρ h = 1) ∧ (∃ g : G, ρ g ≠ 1) then p else 1) *
        p ^ H.index.factorization p := by
  obtain ⟨P, hP⟩ := exists_sylow_relative_index_eq_prime_part (p := p) H
  rw [← hP]
  exact scalar_relative_cocycles_card_le_sylow_index H P ρ

/-- All full-projection subgroups are accounted for by the relative cocycles
and the single subgroup containing the prime kernel. -/
theorem scalar_full_projection_card_add_one {G : Type*}
    [Group G] {p : ℕ} [Fact p.Prime] (H : Subgroup G)
    (ρ : G →* ZMod p ≃ₗ[ZMod p] ZMod p)
    [Finite (RelativeCocycles H ρ)] :
    Nat.card (FullProjection H ρ) = Nat.card (RelativeCocycles H ρ) + 1 := by
  let hp : p.Prime := Fact.out
  have hc : Nat.card (ZMod p) = p := (Nat.card_eq_fintype_card (α := ZMod p)).trans (ZMod.card p)
  calc
    Nat.card (FullProjection H ρ) = Nat.card (Option (SplitComplements H ρ)) :=
      (Nat.card_congr (splitFullProjectionEquiv H ρ hp hc)).symm
    _ = Nat.card (Option (RelativeCocycles H ρ)) :=
      Nat.card_congr (Equiv.optionCongr (splitComplementsEquivCocycles H ρ))
    _ = _ := Finite.card_option

/-- A reference complement identifies the quotient fiber with one full
lift and the relative cocycles of the canonical quotient action. -/
theorem scalar_fiber_card_eq_relative_cocycles_of_complement
    {E G : Type*} [Group E] [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G)
    (B : Subgroup E) (J : Subgroup G)
    (K : ExtensionFiber S B J) (hK : Disjoint K.val S.rightHom.ker) :
    Nat.card (ExtensionFiber S B J) =
      Nat.card (RelativeCocycles ((B.map S.rightHom).subgroupOf J)
        ((linearizeZModAction p (quotientConjAction S)).comp J.subtype)) + 1 := by
  let R := restrictExtension S J
  let s := extensionFiberSplitting K hK
  let H := (B.map S.rightHom).subgroupOf J
  rw [Nat.card_congr (extensionFiberEquivOvergroups K hK),
    Nat.card_congr (extensionOvergroupsEquivSplit R s H), scalar_full_projection_card_add_one]
  rw [restrictExtension_splitting_conjAct S J s]
  rfl

open Classical in
/-- Each prime-cyclic fiber has one subgroup containing the kernel and at most
the prime part of the relative quotient index times the scalar action factor
in complements. -/
theorem arbitrary_scalar_fiber_card_le_prime_part {E G : Type*}
    [Group E] [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G)
    (B : Subgroup E) (J : Subgroup G) (hBJ : B.map S.rightHom ≤ J) :
    Nat.card (ExtensionFiber S B J) ≤
      (if (∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1) ∧
        (∃ j ∈ J, quotientConjAction S j ≠ 1) then p else 1) *
        p ^ ((B.map S.rightHom).relIndex J).factorization p + 1 := by
  classical
  by_cases h : ∃ K : ExtensionFiber S B J, Disjoint K.val S.rightHom.ker
  · obtain ⟨K, hK⟩ := h
    let s := extensionFiberSplitting K hK
    let H := (B.map S.rightHom).subgroupOf J
    let ρ := linearizeZModAction p s.conjAct
    rw [Nat.card_congr (extensionFiberEquivOvergroups K hK),
      Nat.card_congr (extensionOvergroupsEquivSplit (restrictExtension S J) s H),
      scalar_full_projection_card_add_one]
    apply Nat.add_le_add_right
    have hact (g : J) : ρ g = 1 ↔ quotientConjAction S g.val = 1 := by
      change linearizeZModAction p (extensionFiberSplitting K hK).conjAct g = 1 ↔ _
      rw [linearizeZModAction_eq_one, restrictExtension_splitting_conjAct]
      rfl
    have hb : (∀ h ∈ H, ρ h = 1) ↔ (∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1) := by
      constructor
      · intro hh b hb
        exact (hact ⟨b, hBJ hb⟩).mp (hh ⟨b, hBJ hb⟩ hb)
      · intro hh b hb
        exact (hact b).mpr (hh b.val hb)
    have hj : (∃ g : J, ρ g ≠ 1) ↔ (∃ j ∈ J, quotientConjAction S j ≠ 1) := by
      constructor
      · rintro ⟨g, hg⟩
        exact ⟨g.val, g.property, fun he => hg ((hact g).mpr he)⟩
      · rintro ⟨j, hj, hj'⟩
        exact ⟨⟨j, hj⟩, fun he => hj' ((hact ⟨j, hj⟩).mp he)⟩
    have hcount := scalar_relative_cocycles_card_le_prime_part H ρ
    by_cases ha : (∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1) ∧
        (∃ j ∈ J, quotientConjAction S j ≠ 1)
    · rw [if_pos ha]
      rw [if_pos ((and_congr hb hj).mpr ha)] at hcount
      exact hcount
    · rw [if_neg ha]
      rw [if_neg (fun he => ha ((and_congr hb hj).mp he))] at hcount
      exact hcount
  · have hp : p.Prime := Fact.out
    have hc : Nat.card S.rightHom.ker = p := by
      rw [← S.range_inl_eq_ker_rightHom,
        ← Nat.card_congr (MonoidHom.ofInjective S.inl_injective).toEquiv]
      exact (Nat.card_eq_fintype_card (α := ZMod p)).trans (ZMod.card p)
    exact (ext_fiber_card_le_one_without_complement hp hc h).trans (by omega)

open Classical in
/-- In a prime-cyclic layer, the repeated-prime fiber bound transfers every
nonnegative rank weight to the quotient. -/
theorem scalar_weighted_interval_le_prime_part {E G : Type*}
    [Group E] [Group G] [Finite E] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G)
    (B : Subgroup E) [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    (hd : Disjoint B S.rightHom.ker) (w : ℕ → ℕ) :
    (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) ≤
      ∑ J : {J : Subgroup G // B.map S.rightHom ≤ J},
        (w (p * (B.map S.rightHom).relIndex J.val) +
          ((if (∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1) ∧
            (∃ j ∈ J.val, quotientConjAction S j ≠ 1) then p else 1) *
            p ^ ((B.map S.rightHom).relIndex J.val).factorization p) *
            w ((B.map S.rightHom).relIndex J.val)) := by
  classical
  rw [scalar_weighted_interval_sum S B hd w]
  apply Finset.sum_le_sum
  intro J _
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  have h := arbitrary_scalar_fiber_card_le_prime_part S B J.val J.property
  omega

/-- A rank-only upper weight for a scalar layer at arbitrary index. -/
noncomputable def scalarPrimePartRankWeight (p d : ℕ) (w : ℕ → ℕ) (r : ℕ) : ℕ :=
  open Classical in
  w (p * r) +
    ((if ∃ s : ℕ, s.Prime ∧ s ∣ d ∧ s ∣ r then p else 1) * p ^ r.factorization p) * w r

/-- The upper weight increases under divisibility of positive relative indices. -/
theorem scalarPrimePartRankWeight_mono_dvd {p d : ℕ} (hp : p.Prime) {w : ℕ → ℕ}
    (hw : ∀ ⦃m n⦄, m ∣ n → w m ≤ w n) {m n : ℕ} (hn : n ≠ 0) (hmn : m ∣ n) :
    scalarPrimePartRankWeight p d w m ≤ scalarPrimePartRankWeight p d w n := by
  classical
  have hm : m ≠ 0 := fun he => hn (by simpa [he] using hmn)
  have he := (Nat.factorization_le_iff_dvd hm hn).mpr hmn p
  unfold scalarPrimePartRankWeight
  apply Nat.add_le_add (hw (Nat.mul_dvd_mul_left p hmn))
  apply Nat.mul_le_mul _ (hw hmn)
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_right hp.pos he)
  by_cases ha : ∃ s : ℕ, s.Prime ∧ s ∣ d ∧ s ∣ m
  · obtain ⟨s, hs, hd, hm⟩ := ha
    rw [if_pos ⟨s, hs, hd, hm⟩, if_pos ⟨s, hs, hd, hm.trans hmn⟩]
  · rw [if_neg ha]
    split <;> first | exact hp.pos | exact le_rfl

/-- Increasing the image order under divisibility can only enlarge the
rank-only repeated-prime weight. -/
theorem scalarPrimePartRankWeight_mono_image {p d D : ℕ} (hp : p.Prime)
    (hd : d ∣ D) (w : ℕ → ℕ) (r : ℕ) :
    scalarPrimePartRankWeight p d w r ≤ scalarPrimePartRankWeight p D w r := by
  classical
  unfold scalarPrimePartRankWeight
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  by_cases h : ∃ s : ℕ, s.Prime ∧ s ∣ d ∧ s ∣ r
  · obtain ⟨s, hs, hsD, hsr⟩ := h
    rw [if_pos ⟨s, hs, hsD, hsr⟩, if_pos ⟨s, hs, hsD.trans hd, hsr⟩]
  · rw [if_neg h]
    split <;> first | exact hp.pos | exact le_rfl

open Classical in
/-- The repeated-prime fiber bound can be expressed using relative indices
and the prime divisors of the scalar image. -/
theorem scalar_weighted_interval_le_prime_part_rank_weight {E G : Type*}
    [Group E] [Group G] [Finite E] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G)
    (B : Subgroup E) [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    (hd : Disjoint B S.rightHom.ker) (w : ℕ → ℕ) :
    let d := if ∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1 then
      Nat.card (linearizeZModAction p (quotientConjAction S)).range else 1
    (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) ≤
      ∑ J : {J : Subgroup G // B.map S.rightHom ≤ J},
        scalarPrimePartRankWeight p d w ((B.map S.rightHom).relIndex J.val) := by
  classical
  let H := B.map S.rightHom
  let ρ := linearizeZModAction p (quotientConjAction S)
  let d := if ∀ b ∈ H, quotientConjAction S b = 1 then Nat.card ρ.range else 1
  let : Finite ρ.range := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  change _ ≤ ∑ J : {J : Subgroup G // H ≤ J}, scalarPrimePartRankWeight p d w (H.relIndex J.val)
  refine (scalar_weighted_interval_le_prime_part S B hd w).trans ?_
  apply Finset.sum_le_sum
  intro J _
  unfold scalarPrimePartRankWeight
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  by_cases ha : (∀ b ∈ H, quotientConjAction S b = 1) ∧ (∃ j ∈ J.val, quotientConjAction S j ≠ 1)
  · rw [if_pos ha]
    have hb : H ≤ ρ.rangeRestrict.ker := by
      intro b h
      apply Subtype.ext
      exact (linearized_quotientConjAction_eq_one S b).mpr (ha.1 b h)
    obtain ⟨j, hj, hne⟩ := ha.2
    have hj' : ρ.rangeRestrict j ≠ 1 := fun he =>
      hne ((linearized_quotientConjAction_eq_one S j).mp (congrArg Subtype.val he))
    have he := character_prime_dvd_relIndex_of_nontrivial ρ.rangeRestrict H J.val hb ⟨j, hj, hj'⟩
    have hd' : d = Nat.card ρ.range := if_pos ha.1
    rw [hd', if_pos he]
  · rw [if_neg ha]
    split <;> first | exact (Fact.out : p.Prime).pos | exact le_rfl

/-- Scalar cocycles with trivial action and bottom are ordinary homomorphisms. -/
def trivial_scalar_cocycles_equiv_hom {G : Type*} [Group G]
    {p : ℕ} [Fact p.Prime] :
    RelativeCocycles (⊥ : Subgroup G) (1 : G →* ZMod p ≃ₗ[ZMod p] ZMod p) ≃
      (G →* Multiplicative (ZMod p)) where
  toFun c :=
    { toFun := fun g => Multiplicative.ofAdd (c.val g)
      map_one' := c.property.2 1 (Subgroup.one_mem _)
      map_mul' := c.property.1 }
  invFun f :=
    ⟨fun g => Multiplicative.toAdd (f g), f.map_mul, fun h hh => by
      change Multiplicative.toAdd (f h) = 0
      rw [Subgroup.mem_bot.mp hh, map_one]
      rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- In a split prime layer with trivial bottom, every quotient fiber has one
full-kernel subgroup and one complement for each relative cocycle. -/
theorem split_scalar_fiber_card_of_bot {E G : Type*}
    [Group E] [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (R : GroupExtension (Multiplicative (ZMod p)) E G)
    (s : R.Splitting) (J : Subgroup G) :
    Nat.card (ExtensionFiber R ⊥ J) = Nat.card (RelativeCocycles (⊥ : Subgroup J)
      (linearizeZModAction p ((quotientConjAction R).comp J.subtype))) + 1 := by
  let L : ExtensionFiber R ⊥ J :=
    ⟨J.map s.toMonoidHom, bot_le, by
      rw [Subgroup.map_map]
      change J.map (R.rightHom.comp (s : G →* E)) = J
      rw [s.rightHom_comp_splitting, Subgroup.map_id]⟩
  have hL : Disjoint L.val R.rightHom.ker := by
    refine Subgroup.disjoint_def.mpr ?_
    rintro x ⟨y, _, rfl⟩ hx
    have hy : y = 1 := (s.rightHom_splitting y).symm.trans hx
    rw [hy, map_one]
  let r := extensionFiberSplitting L hL
  let H := ((⊥ : Subgroup E).map R.rightHom).subgroupOf J
  have hH : H = ⊥ := by simp [H]
  have hρ : r.conjAct = (quotientConjAction R).comp J.subtype :=
    restrictExtension_splitting_conjAct R J r
  rw [Nat.card_congr (extensionFiberEquivOvergroups L hL),
    Nat.card_congr (extensionOvergroupsEquivSplit (restrictExtension R J) r H),
    scalar_full_projection_card_add_one, hH, hρ]

/-- In a split central prime layer with trivial bottom, every quotient fiber
has one full-kernel subgroup and one complement for each prime character. -/
theorem central_split_fiber_card_of_bot {E G : Type*}
    [Group E] [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (R : GroupExtension (Multiplicative (ZMod p)) E G)
    (s : R.Splitting) (ha : quotientConjAction R = 1) (J : Subgroup G) :
    Nat.card (ExtensionFiber R ⊥ J) = Nat.card (J →* Multiplicative (ZMod p)) + 1 := by
  have hρ : linearizeZModAction p ((quotientConjAction R).comp J.subtype) = 1 := by
    ext j x
    have he : ((quotientConjAction R).comp J.subtype) j = 1 := by rw [ha]; rfl
    rw [(linearizeZModAction_eq_one _ j).mpr he]
    rfl
  rw [split_scalar_fiber_card_of_bot R s J, hρ, Nat.card_congr trivial_scalar_cocycles_equiv_hom]

open Classical in
/-- The weighted subgroup count of a direct product with a cyclic group of
prime order is an exact sum with character counts as the complement factors. -/
theorem prime_cyclic_product_weighted_subgroup_sum {Q : Type*} [Group Q] [Finite Q]
    {p : ℕ} [Fact p.Prime] [Fintype (Subgroup Q)]
    [Fintype (Subgroup (Multiplicative (ZMod p) × Q))] (w : ℕ → ℕ) :
    (∑ K : Subgroup (Multiplicative (ZMod p) × Q), w (Nat.card K)) =
      ∑ J : Subgroup Q, (w (p * Nat.card J) + Nat.card (J →* Multiplicative (ZMod p)) * w (Nat.card J)) := by
  classical
  let Δ := Multiplicative (ZMod p) × Q
  let R : GroupExtension (Multiplicative (ZMod p)) Δ Q :=
    { inl := MonoidHom.inl _ _
      rightHom := MonoidHom.snd _ _
      inl_injective := fun _ _ h => congrArg Prod.fst h
      range_inl_eq_ker_rightHom := by
        ext x
        constructor
        · rintro ⟨y, rfl⟩
          rfl
        · intro hx
          exact ⟨x.1, Prod.ext rfl (show x.2 = 1 from hx).symm⟩
      rightHom_surjective := fun q => ⟨(1, q), rfl⟩ }
  let s : R.Splitting := ⟨MonoidHom.inr _ _, fun _ => rfl⟩
  have ha : quotientConjAction R = 1 := by
    apply (quotientConjAction_eq_one_iff_central R).mpr
    intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    have he : x.2 = 1 := hx
    exact Prod.ext (mul_comm y.1 x.1) (by change y.2 * x.2 = x.2 * y.2; rw [he, one_mul, mul_one])
  let : Fintype {K : Subgroup Δ // (⊥ : Subgroup Δ) ≤ K} := Fintype.ofFinite _
  let : Fintype {J : Subgroup Q // (⊥ : Subgroup Δ).map R.rightHom ≤ J} := Fintype.ofFinite _
  have hex := scalar_weighted_interval_sum R (⊥ : Subgroup Δ) disjoint_bot_left w
  simp only [central_split_fiber_card_of_bot R s ha, Nat.add_sub_cancel] at hex
  let eΔ : Subgroup Δ ≃ {K : Subgroup Δ // (⊥ : Subgroup Δ) ≤ K} :=
    (Equiv.subtypeUnivEquiv fun _ => bot_le).symm
  let eQ : Subgroup Q ≃ {J : Subgroup Q // (⊥ : Subgroup Δ).map R.rightHom ≤ J} :=
    (Equiv.subtypeUnivEquiv fun _ => by rw [Subgroup.map_bot]; exact bot_le).symm
  rw [← Equiv.sum_comp eΔ, ← Equiv.sum_comp eQ] at hex
  have eΔ_val (K : Subgroup Δ) : (eΔ K).val = K := rfl
  have eQ_val (J : Subgroup Q) : (eQ J).val = J := rfl
  have eQ_card (J : Subgroup Q) : Nat.card ((eQ J).val →* Multiplicative (ZMod p)) =
      Nat.card (J →* Multiplicative (ZMod p)) := rfl
  simpa only [Function.comp_apply, eΔ_val, eQ_val, eQ_card, Subgroup.map_bot,
    Subgroup.relIndex_bot_left] using hex

/-- Cocycles on a semidirect product with elementary kernel split into
equivariant linear forms on the kernel and cocycles on the acting group.
The action on the coefficient line factors through the acting group. -/
noncomputable def scalar_cocycles_equiv_semidirect {T V : Type*} {p : ℕ} [Fact p.Prime]
    [Group T] [AddCommGroup V] [Module (ZMod p) V]
    (ρ : T →* V ≃ₗ[(ZMod p)] V) (τ : T →* (ZMod p) ≃ₗ[(ZMod p)] (ZMod p))
    :
    let G := Multiplicative V ⋊[linearActionMulAut ρ] T
    RelativeCocycles (⊥ : Subgroup G) (τ.comp SemidirectProduct.rightHom) ≃
      {L : V →ₗ[(ZMod p)] (ZMod p) // ∀ t v, L (ρ t v) = τ t (L v)} ×
        RelativeCocycles (⊥ : Subgroup T) τ := by
  let G := Multiplicative V ⋊[linearActionMulAut ρ] T
  let π := (SemidirectProduct.rightHom : G →* T)
  let σ := τ.comp π
  let i := (SemidirectProduct.inl : Multiplicative V →* G)
  let j := (SemidirectProduct.inr : T →* G)
  have hi (v : V) : σ (i (Multiplicative.ofAdd v)) = 1 := by
    change τ 1 = 1
    exact map_one τ
  have hj (t : T) : σ (j t) = τ t := rfl
  let left (c : RelativeCocycles (⊥ : Subgroup G) σ) : V →+ (ZMod p) :=
    { toFun := fun v => c.val (i (Multiplicative.ofAdd v))
      map_zero' := by
        change c.val (i 1) = 0
        rw [map_one]
        exact c.property.2 1 (Subgroup.one_mem _)
      map_add' := fun u v => by
        change c.val (i (Multiplicative.ofAdd u * Multiplicative.ofAdd v)) = _
        rw [map_mul, c.property.1, hi]
        rfl }
  have hleft (c : RelativeCocycles (⊥ : Subgroup G) σ) (t : T) (v : V) :
      left c (ρ t v) = τ t (left c v) := by
    have hc : i (Multiplicative.ofAdd (ρ t v)) = j t * i (Multiplicative.ofAdd v) * (j t)⁻¹ := by
      rw [← map_inv j]
      exact SemidirectProduct.inl_aut t (Multiplicative.ofAdd v)
    have hmul : i (Multiplicative.ofAdd (ρ t v)) * j t = j t * i (Multiplicative.ofAdd v) := by
      rw [hc, inv_mul_cancel_right]
    have h := congrArg c.val hmul
    rw [c.property.1, c.property.1, hi, hj] at h
    change left c (ρ t v) + c.val (j t) = c.val (j t) + τ t (left c v) at h
    exact add_right_cancel (h.trans (add_comm _ _))
  let right (c : RelativeCocycles (⊥ : Subgroup G) σ) : RelativeCocycles (⊥ : Subgroup T) τ :=
    ⟨fun t => c.val (j t), fun x y => by
      change c.val (j (x * y)) = c.val (j x) + τ x (c.val (j y))
      rw [map_mul, c.property.1, hj], fun h hh => by
      rw [Subgroup.mem_bot.mp hh]
      change c.val (j 1) = 0
      rw [map_one]
      exact c.property.2 1 (Subgroup.one_mem _)⟩
  let assemble (L : {L : V →ₗ[(ZMod p)] (ZMod p) // ∀ t v, L (ρ t v) = τ t (L v)})
      (b : RelativeCocycles (⊥ : Subgroup T) τ) :
      RelativeCocycles (⊥ : Subgroup G) σ :=
    ⟨fun g => L.val (Multiplicative.toAdd g.left) + b.val g.right, by
      constructor
      · intro x y
        change L.val (Multiplicative.toAdd x.left + ρ x.right (Multiplicative.toAdd y.left)) +
          b.val (x.right * y.right) =
          L.val (Multiplicative.toAdd x.left) + b.val x.right +
            τ x.right (L.val (Multiplicative.toAdd y.left) + b.val y.right)
        rw [map_add, b.property.1, map_add, L.property]
        abel
      · intro g hg
        rw [Subgroup.mem_bot.mp hg]
        change L.val 0 + b.val 1 = 0
        rw [map_zero, zero_add]
        exact b.property.2 1 (Subgroup.one_mem _)⟩
  refine
    { toFun := fun c => ⟨⟨(left c).toZModLinearMap p, hleft c⟩, right c⟩
      invFun := fun z => assemble z.1 z.2
      left_inv := ?_
      right_inv := ?_ }
  · intro c
    apply Subtype.ext
    funext g
    change c.val (i g.left) + c.val (j g.right) = c.val g
    have this := c.property.1 (i g.left) (j g.right)
    change c.val (i g.left * j g.right) = c.val (i g.left) + σ (i g.left) (c.val (j g.right)) at this
    have he : σ (i g.left) = 1 := hi (Multiplicative.toAdd g.left)
    rw [he] at this
    change c.val (i g.left * j g.right) = c.val (i g.left) + c.val (j g.right) at this
    exact this.symm.trans (congrArg c.val (SemidirectProduct.inl_left_mul_inr_right g))
  · rintro ⟨L, b⟩
    apply Prod.ext
    · apply Subtype.ext
      ext v
      change L.val v + b.val 1 = L.val v
      rw [b.property.2 1 (Subgroup.one_mem _), add_zero]
    · apply Subtype.ext
      funext t
      change L.val 0 + b.val t = b.val t
      rw [map_zero, zero_add]

/-- If the quotient acts on the elementary module and the coefficient line
by the same scalars, every linear form on the module extends to a cocycle.
The remaining choice is a cocycle on the acting group. -/
noncomputable def scalar_cocycles_equiv_matched_semidirect {T V : Type*} {p : ℕ} [Fact p.Prime]
    [Group T] [AddCommGroup V] [Module (ZMod p) V]
    (ρ : T →* V ≃ₗ[(ZMod p)] V) (τ : T →* (ZMod p) ≃ₗ[(ZMod p)] (ZMod p))
    (hmatch : ∀ t v, ρ t v = (τ t 1) • v) :
    let G := Multiplicative V ⋊[linearActionMulAut ρ] T
    RelativeCocycles (⊥ : Subgroup G) (τ.comp SemidirectProduct.rightHom) ≃
      (V →ₗ[(ZMod p)] (ZMod p)) × RelativeCocycles (⊥ : Subgroup T) τ :=
  (scalar_cocycles_equiv_semidirect ρ τ).trans (Equiv.prodCongr
    (Equiv.subtypeUnivEquiv fun L t v => by
      rw [hmatch, map_smul, smul_eq_mul, scalar_apply_eq_mul (τ t) (L v), mul_comm]) (Equiv.refl _))

/-- The diagonal linear action on a direct sum of two representations. -/
def prodLinearAction {T F V W : Type*} [Group T] [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (ρ : T →* V ≃ₗ[F] V) (η : T →* W ≃ₗ[F] W) : T →* (V × W) ≃ₗ[F] (V × W) where
  toFun t := (ρ t).prodCongr (η t)
  map_one' := by
    rw [map_one, map_one]
    rfl
  map_mul' t u := by
    rw [map_mul, map_mul]
    rfl

/-- Equivariant linear forms split across a diagonal decomposition of
the elementary module. -/
def equivariantScalarFormsProd {T F V W : Type*} [Group T] [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (ρ : T →* V ≃ₗ[F] V) (η : T →* W ≃ₗ[F] W) (τ : T →* F ≃ₗ[F] F) :
    {L : V × W →ₗ[F] F // ∀ t v, L (prodLinearAction ρ η t v) = τ t (L v)} ≃
      {L : V →ₗ[F] F // ∀ t v, L (ρ t v) = τ t (L v)} ×
        {L : W →ₗ[F] F // ∀ t w, L (η t w) = τ t (L w)} where
  toFun L :=
    ⟨⟨L.val.comp (LinearMap.inl F V W), fun t v => by
        have h := L.property t (v, 0)
        change L.val (ρ t v, η t 0) = τ t (L.val (v, 0)) at h
        rw [map_zero] at h
        exact h⟩,
      ⟨L.val.comp (LinearMap.inr F V W), fun t w => by
        have h := L.property t (0, w)
        change L.val (ρ t 0, η t w) = τ t (L.val (0, w)) at h
        rw [map_zero] at h
        exact h⟩⟩
  invFun L := ⟨L.1.val.coprod L.2.val, fun t v => by
    change L.1.val (ρ t v.1) + L.2.val (η t v.2) = τ t (L.1.val v.1 + L.2.val v.2)
    rw [L.1.property, L.2.property, map_add]⟩
  left_inv L := Subtype.ext (LinearMap.coprod_comp_inl_inr L.val)
  right_inv L := Prod.ext (Subtype.ext (LinearMap.coprod_inl L.1.val L.2.val))
    (Subtype.ext (LinearMap.coprod_inr L.1.val L.2.val))

/-- The cocycle choices on a diagonal module can be counted separately
on its summands, with one shared cocycle on the acting group. -/
noncomputable def scalar_cocycles_equiv_prod_semidirect
    {T V W : Type*} [Group T] [AddCommGroup V] [AddCommGroup W]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Module (ZMod p) W]
    (ρ : T →* V ≃ₗ[ZMod p] V) (η : T →* W ≃ₗ[ZMod p] W)
    (τ : T →* ZMod p ≃ₗ[ZMod p] ZMod p) :
    let G := Multiplicative (V × W) ⋊[linearActionMulAut (prodLinearAction ρ η)] T
    RelativeCocycles (⊥ : Subgroup G) (τ.comp SemidirectProduct.rightHom) ≃
      ({L : V →ₗ[ZMod p] ZMod p // ∀ t v, L (ρ t v) = τ t (L v)} ×
        {L : W →ₗ[ZMod p] ZMod p // ∀ t w, L (η t w) = τ t (L w)}) ×
      RelativeCocycles (⊥ : Subgroup T) τ :=
  (scalar_cocycles_equiv_semidirect (prodLinearAction ρ η) τ).trans
    (Equiv.prodCongr (equivariantScalarFormsProd ρ η τ) (Equiv.refl _))

/-- A finite elementary abelian module and its linear dual have the same size. -/
theorem elementary_dual_card {V : Type*} [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] :
    Nat.card (V →ₗ[ZMod p] ZMod p) = Nat.card V := by
  classical
  let D := Module.Dual (ZMod p) V
  let : Finite D := Finite.of_injective (fun f : D => (f : V → ZMod p)) DFunLike.coe_injective
  let : Fintype D := Fintype.ofFinite _
  let : Fintype V := Fintype.ofFinite _
  have hD : Fintype.card D = Fintype.card (ZMod p) ^ Module.finrank (ZMod p) D :=
    Module.card_eq_pow_finrank
  have hV : Fintype.card V = Fintype.card (ZMod p) ^ Module.finrank (ZMod p) V :=
    Module.card_eq_pow_finrank
  change Nat.card D = Nat.card V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hD, hV, Subspace.dual_finrank_eq]

open Classical in
/-- In a matched scalar semidirect product with prime-to-p acting group,
the relative cocycle count attains the prime-part bound. -/
theorem scalar_cocycles_card_matched_semidirect {T V : Type*} [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (ρ : T →* V ≃ₗ[ZMod p] V) (τ : T →* ZMod p ≃ₗ[ZMod p] ZMod p)
    (hmatch : ∀ t v, ρ t v = (τ t 1) • v) (hc : ¬ p ∣ Nat.card T) :
    let G := Multiplicative V ⋊[linearActionMulAut ρ] T
    Nat.card (RelativeCocycles (⊥ : Subgroup G) (τ.comp SemidirectProduct.rightHom)) =
      Nat.card V * (if ∃ t : T, τ t ≠ 1 then p else 1) := by
  classical
  let G := Multiplicative V ⋊[linearActionMulAut ρ] T
  have hi : ((⊥ : Subgroup T).index : ZMod p) ≠ 0 := by
    rw [Subgroup.index_bot]
    intro he
    exact hc ((CharP.cast_eq_zero_iff (ZMod p) p _).mp he)
  have hp : p.Prime := Fact.out
  have hcard : Nat.card (ZMod p) = p := (Nat.card_eq_fintype_card (α := ZMod p)).trans (ZMod.card p)
  have hτ := scalar_full_projection_card (⊥ : Subgroup T) τ hp hcard hi
  rw [scalar_full_projection_card_add_one] at hτ
  have hbot : ∀ h ∈ (⊥ : Subgroup T), τ h = 1 := by
    intro h hh
    rw [Subgroup.mem_bot.mp hh, map_one]
  have hcount : Nat.card (RelativeCocycles (⊥ : Subgroup T) τ) = if ∃ t : T, τ t ≠ 1 then p else 1 := by
    by_cases h : ∃ t : T, τ t ≠ 1
    · rw [if_pos ⟨hbot, h⟩] at hτ
      rw [if_pos h]
      omega
    · rw [if_neg (fun he => h he.2)] at hτ
      rw [if_neg h]
      omega
  change Nat.card (RelativeCocycles (⊥ : Subgroup G) (τ.comp SemidirectProduct.rightHom)) = _
  rw [Nat.card_congr (scalar_cocycles_equiv_matched_semidirect ρ τ hmatch),
    Nat.card_prod, elementary_dual_card, hcount]

/-- A character into the field units acts by the same scalar on any vector space. -/
def scalarActionOfUnits {T F V : Type*} [Group T] [Field F] [AddCommGroup V] [Module F V]
    (χ : T →* Fˣ) : T →* V ≃ₗ[F] V where
  toFun t := LinearEquiv.smulOfUnit (χ t)
  map_one' := by
    ext x
    change ((χ 1 : Fˣ) : F) • x = x
    rw [map_one, Units.val_one, one_smul]
  map_mul' x y := by
    ext v
    change ((χ (x * y) : Fˣ) : F) • v = (χ x : F) • ((χ y : F) • v)
    rw [map_mul, Units.val_mul, mul_smul]

open Classical in
/-- A unit character explicitly gives a matched scalar model with the
predicted cocycle count. -/
theorem scalar_cocycles_card_unit_semidirect {T V : Type*} [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (χ : T →* (ZMod p)ˣ) (hc : ¬ p ∣ Nat.card T) :
    let G := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
    Nat.card (RelativeCocycles (⊥ : Subgroup G)
      ((scalarActionOfUnits (V := ZMod p) χ).comp SemidirectProduct.rightHom)) =
        Nat.card V * (if ∃ t : T, χ t ≠ 1 then p else 1) := by
  classical
  let ρ := scalarActionOfUnits (V := V) χ
  let τ := scalarActionOfUnits (V := ZMod p) χ
  have hmatch (t : T) (v : V) : ρ t v = (τ t 1) • v := by
    change (χ t : ZMod p) • v = ((χ t : ZMod p) * 1) • v
    rw [mul_one]
  have h := scalar_cocycles_card_matched_semidirect ρ τ hmatch hc
  change _ = Nat.card V * (if ∃ t : T, χ t ≠ 1 then p else 1)
  rw [h]
  have ha (t : T) : τ t = 1 ↔ χ t = 1 := by
    constructor
    · intro he
      apply Units.ext
      have hh := DFunLike.congr_fun he (1 : ZMod p)
      change (χ t : ZMod p) * 1 = 1 at hh
      simpa only [mul_one, Units.val_one] using hh
    · intro he
      ext x
      change (χ t : ZMod p) * x = x
      rw [he, Units.val_one, one_mul]
  have hb : (∃ t : T, τ t ≠ 1) ↔ ∃ t : T, χ t ≠ 1 :=
    exists_congr fun t => not_congr (ha t)
  by_cases hχ : ∃ t : T, χ t ≠ 1
  · rw [if_pos hχ, if_pos (hb.mpr hχ)]
  · rw [if_neg hχ, if_neg (fun hτ => hχ (hb.mp hτ))]

open Classical in
/-- With distinct scalar characters on the kernel and the coefficient
line, all equivariant linear forms vanish. The acting group still
supplies the principal cocycle parameter. -/
theorem scalar_cocycles_card_mixed_semidirect {T V : Type*} [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (χ ψ : T →* (ZMod p)ˣ) (hc : ¬ p ∣ Nat.card T) :
    let G := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
    Nat.card (RelativeCocycles (⊥ : Subgroup G)
      ((scalarActionOfUnits (V := ZMod p) ψ).comp SemidirectProduct.rightHom)) =
        (if χ = ψ then Nat.card V else 1) * (if ∃ t : T, ψ t ≠ 1 then p else 1) := by
  by_cases h : χ = ψ
  · subst ψ
    rw [if_pos rfl]
    exact scalar_cocycles_card_unit_semidirect χ hc
  rw [if_neg h]
  let ρ := scalarActionOfUnits (V := V) χ
  let τ := scalarActionOfUnits (V := ZMod p) ψ
  let D := {L : V →ₗ[ZMod p] ZMod p // ∀ t v, L (ρ t v) = τ t (L v)}
  have hd : Subsingleton D := by
    refine ⟨fun L M => ?_⟩
    have hne : ∃ t, χ t ≠ ψ t := by
      by_contra hn
      push Not at hn
      exact h (MonoidHom.ext hn)
    obtain ⟨t, ht⟩ := hne
    have hz (x : D) (v : V) : x.val v = 0 := by
      have he := x.property t v
      change x.val ((χ t : ZMod p) • v) = (ψ t : ZMod p) * x.val v at he
      rw [map_smul, smul_eq_mul] at he
      have hzero : ((χ t : ZMod p) - (ψ t : ZMod p)) * x.val v = 0 := by
        rw [sub_mul, he, sub_self]
      exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr fun he => ht (Units.ext he))
    exact Subtype.ext (LinearMap.ext fun v => (hz L v).trans (hz M v).symm)
  let : Unique D := ⟨⟨⟨0, fun _ _ => (map_zero _).symm⟩⟩, fun x => hd.elim x _⟩
  have hcard : Nat.card (ZMod p) = p := Nat.card_zmod p
  have hi : ((⊥ : Subgroup T).index : ZMod p) ≠ 0 := by
    rw [Subgroup.index_bot]
    exact fun he => hc ((CharP.cast_eq_zero_iff (ZMod p) p _).mp he)
  have he := scalar_full_projection_card (⊥ : Subgroup T) τ Fact.out hcard hi
  rw [scalar_full_projection_card_add_one] at he
  have hb : ∀ t ∈ (⊥ : Subgroup T), τ t = 1 := by
    intro t ht
    rw [Subgroup.mem_bot.mp ht, map_one]
  have hψ (t : T) : τ t = 1 ↔ ψ t = 1 := by
    constructor
    · intro ht
      apply Units.ext
      have hx := DFunLike.congr_fun ht (1 : ZMod p)
      change (ψ t : ZMod p) * 1 = 1 at hx
      simpa only [mul_one, Units.val_one] using hx
    · intro ht
      ext v
      change (ψ t : ZMod p) * v = v
      rw [ht, Units.val_one, one_mul]
  change Nat.card (RelativeCocycles (⊥ : Subgroup
    (Multiplicative V ⋊[linearActionMulAut ρ] T)) (τ.comp SemidirectProduct.rightHom)) = _
  rw [Nat.card_congr (scalar_cocycles_equiv_semidirect ρ τ), Nat.card_prod,
    show Nat.card D = 1 from Nat.card_unique, one_mul, one_mul]
  by_cases ha : ∃ t : T, ψ t ≠ 1
  · obtain ⟨t, ht⟩ := ha
    rw [if_pos ⟨t, ht⟩]
    rw [if_pos ⟨hb, ⟨t, fun hx => ht ((hψ t).mp hx)⟩⟩] at he
    omega
  · rw [if_neg ha]
    rw [if_neg (fun h => ha (h.2.imp fun t hx h => hx ((hψ t).mpr h)))] at he
    omega

/-- A group extension with coprime kernel and quotient orders has a
homomorphic section by Schur–Zassenhaus. -/
theorem extension_splits_of_coprime {N E G : Type*} [Group N] [Group E] [Group G]
    (S : GroupExtension N E G) (hc : (Nat.card N).Coprime (Nat.card G)) :
    Nonempty S.Splitting := by
  let K := S.rightHom.ker
  have hk : Nat.card K = Nat.card N := by
    change Nat.card S.rightHom.ker = Nat.card N
    rw [← S.range_inl_eq_ker_rightHom]
    exact (Nat.card_congr (MonoidHom.ofInjective S.inl_injective).toEquiv).symm
  have hi : K.index = Nat.card G := by
    change S.rightHom.ker.index = Nat.card G
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr S.rightHom_surjective, Subgroup.card_top]
  obtain ⟨L, hL⟩ := Subgroup.exists_right_complement'_of_coprime (hk.symm ▸ hi.symm ▸ hc)
  let f := S.rightHom.comp L.subtype
  have hinj : Function.Injective f := by
    apply f.ker_eq_bot_iff.mp
    apply le_antisymm _ bot_le
    intro x hx
    have he : x.val ∈ K := hx
    exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.disjoint_def.mp hL.disjoint he x.property))
  have hsurj : Function.Surjective f := by
    intro g
    obtain ⟨x, rfl⟩ := S.rightHom_surjective g
    have hx : x ∈ K ⊔ L := by rw [hL.sup_eq_top]; exact Subgroup.mem_top x
    obtain ⟨k, hk, l, hl, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
    refine ⟨⟨l, hl⟩, ?_⟩
    change S.rightHom l = S.rightHom (k * l)
    rw [map_mul, show S.rightHom k = 1 from hk, one_mul]
  let e := MulEquiv.ofBijective f ⟨hinj, hsurj⟩
  exact ⟨⟨L.subtype.comp e.symm.toMonoidHom, e.apply_symm_apply⟩⟩

/-- A subgroup of a semidirect product with elementary kernel and
prime-to-p complement splits over its projected subgroup. Its kernel is
an invariant submodule with the restricted ambient linear action. -/
theorem elementary_semidirect_subgroup_split {T V : Type*} [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (ρ : T →* V ≃ₗ[ZMod p] V) (hc : p.Coprime (Nat.card T)) :
    let D := Multiplicative V ⋊[linearActionMulAut ρ] T
    let π : D →* T := SemidirectProduct.rightHom
    ∀ J : Subgroup D,
      let W := AddSubgroup.toZModSubmodule p
        (show AddSubgroup V from (J.comap (SemidirectProduct.inl : Multiplicative V →* D)).toAddSubgroup)
      let L := J.map π
      ∃ η : L →* W ≃ₗ[ZMod p] W,
        (∀ l w, (η l w).val = ρ l.val w.val) ∧
        ∃ e : (Multiplicative W ⋊[linearActionMulAut η] L) ≃* J,
          ∀ x, π (e x).val = x.right.val := by
  let D := Multiplicative V ⋊[linearActionMulAut ρ] T
  let π : D →* T := SemidirectProduct.rightHom
  let i : Multiplicative V →* D := SemidirectProduct.inl
  dsimp only
  intro J
  let L := J.map π
  let U : AddSubgroup V := (J.comap i).toAddSubgroup
  let W := AddSubgroup.toZModSubmodule p U
  let k : Multiplicative W →* J :=
    { toFun := fun w => ⟨i (Multiplicative.ofAdd (Multiplicative.toAdd w).val),
        (Multiplicative.toAdd w).property⟩
      map_one' := rfl
      map_mul' := fun x y => Subtype.ext (i.map_mul
        (Multiplicative.ofAdd (Multiplicative.toAdd x).val)
        (Multiplicative.ofAdd (Multiplicative.toAdd y).val)) }
  have hk : Function.Injective k := by
    intro x y he
    change Multiplicative.toAdd x = Multiplicative.toAdd y
    apply Subtype.ext
    have hh : i (Multiplicative.ofAdd (Multiplicative.toAdd x).val) =
        i (Multiplicative.ofAdd (Multiplicative.toAdd y).val) := congrArg Subtype.val he
    exact congrArg Multiplicative.toAdd (SemidirectProduct.inl_injective hh)
  let q := π.subgroupMap J
  have hrange : k.range = q.ker := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      rfl
    · intro hx
      have hright : x.val.right = 1 := congrArg Subtype.val hx
      have he : i x.val.left = x.val := SemidirectProduct.ext rfl hright.symm
      have hmem : Multiplicative.toAdd x.val.left ∈ W := by
        change i x.val.left ∈ J
        exact he.symm ▸ x.property
      exact ⟨Multiplicative.ofAdd ⟨Multiplicative.toAdd x.val.left, hmem⟩, Subtype.ext he⟩
  let S : GroupExtension (Multiplicative W) J L :=
    { inl := k
      rightHom := q
      inl_injective := hk
      range_inl_eq_ker_rightHom := hrange
      rightHom_surjective := π.subgroupMap_surjective J }
  let : Fintype W := Fintype.ofFinite _
  have hW : Nat.card (Multiplicative W) = p ^ Module.finrank (ZMod p) W := by
    change Nat.card W = _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hL : Nat.card L ∣ Nat.card T := by
    simpa only [Subgroup.card_top] using Subgroup.card_dvd_of_le (show L ≤ ⊤ from le_top)
  have hc' : (Nat.card (Multiplicative W)).Coprime (Nat.card L) := by
    rw [hW]
    exact (hc.coprime_dvd_right hL).pow_left _
  obtain ⟨s⟩ := extension_splits_of_coprime S hc'
  let A := SemidirectProduct.toGroupExtension (linearActionMulAut ρ)
  have hambient (x : D) : A.conjAct x = linearActionMulAut ρ x.right := by
    have he := quotientConjAction_apply A x
    change quotientConjAction (SemidirectProduct.toGroupExtension (linearActionMulAut ρ)) x.right =
      A.conjAct x at he
    rw [semidirect_quotientConjAction] at he
    exact he.symm
  have hright (l : L) : (s l).val.right = l.val :=
    congrArg Subtype.val (s.rightHom_splitting l)
  let η (l : L) : W ≃ₗ[ZMod p] W := by
    let a : W ≃+ W :=
      { toEquiv := (s.conjAct l).toEquiv
        map_add' := fun x y => (s.conjAct l).map_mul x y }
    exact { a with map_smul' := ZMod.map_smul a.toAddMonoidHom }
  let ηHom : L →* W ≃ₗ[ZMod p] W :=
    { toFun := η
      map_one' := by
        apply LinearEquiv.ext
        intro w
        change s.conjAct 1 (Multiplicative.ofAdd w) = Multiplicative.ofAdd w
        rw [map_one]
        rfl
      map_mul' := by
        intro l t
        apply LinearEquiv.ext
        intro w
        change s.conjAct (l * t) (Multiplicative.ofAdd w) =
          s.conjAct l (s.conjAct t (Multiplicative.ofAdd w))
        rw [map_mul, MulAut.mul_apply] }
  have ha : s.conjAct = linearActionMulAut ηHom := by
    ext l w
    rfl
  have hres (l : L) (w : W) : (ηHom l w).val = ρ l.val w.val := by
    let v : Multiplicative V := Multiplicative.ofAdd w.val
    have h₁ := congrArg Subtype.val
      (S.inl_conjAct_comm (e := s l) (n := Multiplicative.ofAdd w))
    have h₂ := A.inl_conjAct_comm (e := (s l).val) (n := v)
    rw [hambient, hright] at h₂
    exact congrArg Multiplicative.toAdd (SemidirectProduct.inl_injective (h₁.trans h₂.symm))
  have hex : Nonempty ((SemidirectProduct.toGroupExtension (linearActionMulAut ηHom)).Equiv S) := by
    rw [← ha]
    exact ⟨s.semidirectProductToGroupExtensionEquiv⟩
  obtain ⟨e⟩ := hex
  exact ⟨ηHom, hres, e.toMulEquiv, fun x => congrArg Subtype.val (e.rightHom_map x)⟩

/-- A subgroup of a scalar semidirect product with prime-to-p acting group
is itself a matched scalar semidirect product over its projected subgroup. -/
theorem matched_scalar_subgroup_split {T V : Type*} [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (χ : T →* (ZMod p)ˣ) (hc : p.Coprime (Nat.card T)) :
    let D := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
    let π : D →* T := SemidirectProduct.rightHom
    ∀ J : Subgroup D, ∃ W : Submodule (ZMod p) V,
      let L := J.map π
      let ε := χ.comp L.subtype
      ∃ e : (Multiplicative W ⋊[linearActionMulAut (scalarActionOfUnits ε)] L) ≃* J,
        ∀ x, π (e x).val = x.right.val := by
  dsimp only
  intro J
  let W := AddSubgroup.toZModSubmodule p (show AddSubgroup V from
    (J.comap SemidirectProduct.inl).toAddSubgroup)
  obtain ⟨η, hη, e, he⟩ := elementary_semidirect_subgroup_split (scalarActionOfUnits (V := V) χ) hc J
  let L := J.map SemidirectProduct.rightHom
  have h : η = scalarActionOfUnits (V := W) (χ.comp L.subtype) := by
    ext l w
    exact hη l w
  subst η
  exact ⟨W, e, he⟩

/-- Transport cocycles with trivial bottom along a multiplicative equivalence. -/
def relative_cocycles_equiv_mulEquiv_bot {A B F V : Type*}
    [Group A] [Group B] [Field F] [AddCommGroup V] [Module F V]
    (e : A ≃* B) (ρ : B →* V ≃ₗ[F] V) :
    RelativeCocycles (⊥ : Subgroup B) ρ ≃
      RelativeCocycles (⊥ : Subgroup A) (ρ.comp e.toMonoidHom) where
  toFun c :=
    ⟨fun x => c.val (e x), fun x y => by
      change c.val (e (x * y)) = c.val (e x) + ρ (e x) (c.val (e y))
      rw [map_mul, c.property.1], fun x hx => by
        change c.val (e x) = 0
        rw [Subgroup.mem_bot.mp hx, map_one]
        exact c.property.2 1 (Subgroup.one_mem _)⟩
  invFun d :=
    ⟨fun y => d.val (e.symm y), fun x y => by
      change d.val (e.symm (x * y)) = d.val (e.symm x) + ρ x (d.val (e.symm y))
      rw [map_mul]
      have h := d.property.1 (e.symm x) (e.symm y)
      change d.val (e.symm x * e.symm y) =
        d.val (e.symm x) + ρ (e (e.symm x)) (d.val (e.symm y)) at h
      rw [e.apply_symm_apply] at h
      exact h, fun y hy => by
        change d.val (e.symm y) = 0
        rw [Subgroup.mem_bot.mp hy, map_one]
        exact d.property.2 1 (Subgroup.one_mem _)⟩
  left_inv c := Subtype.ext (funext fun x => congrArg c.val (e.apply_symm_apply x))
  right_inv d := Subtype.ext (funext fun x => congrArg d.val (e.symm_apply_apply x))

open Classical in
/-- A subgroup of a scalar model contributes its full elementary
dual precisely where the two characters agree on its acting image. -/
theorem scalar_cocycles_card_mixed_subgroup {T V : Type*} [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (χ ψ : T →* (ZMod p)ˣ) (hc : p.Coprime (Nat.card T)) :
    let D := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
    let π : D →* T := SemidirectProduct.rightHom
    ∀ J : Subgroup D,
      Nat.card (RelativeCocycles (⊥ : Subgroup J)
        ((scalarActionOfUnits (V := ZMod p) ψ).comp (π.comp J.subtype))) =
        (if χ.comp (J.map π).subtype = ψ.comp (J.map π).subtype
          then p ^ (Nat.card J).factorization p else 1) *
          (if ∃ j : J, ψ (π j.val) ≠ 1 then p else 1) := by
  classical
  let ρ := scalarActionOfUnits (V := V) χ
  let D := Multiplicative V ⋊[linearActionMulAut ρ] T
  let π : D →* T := SemidirectProduct.rightHom
  dsimp only
  intro J
  let L := J.map π
  let ε := χ.comp L.subtype
  let δ := ψ.comp L.subtype
  let σ := (scalarActionOfUnits (V := ZMod p) ψ).comp (π.comp J.subtype)
  obtain ⟨W, e, he⟩ := matched_scalar_subgroup_split χ hc J
  let M := Multiplicative W ⋊[linearActionMulAut (scalarActionOfUnits ε)] L
  let q : M →* L := SemidirectProduct.rightHom
  have ha : σ.comp e.toMonoidHom = (scalarActionOfUnits (V := ZMod p) δ).comp q := by
    ext x z
    change (ψ (π (e x).val) : ZMod p) * z = (ψ x.right.val : ZMod p) * z
    rw [he x]
  have hL : Nat.card L ∣ Nat.card T := by
    simpa only [Subgroup.card_top] using Subgroup.card_dvd_of_le (show L ≤ ⊤ from le_top)
  have hcL : ¬ p ∣ Nat.card L :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mp (hc.coprime_dvd_right hL)
  have hec := Nat.card_congr (relative_cocycles_equiv_mulEquiv_bot e σ)
  rw [ha] at hec
  have hwcard : Nat.card W = p ^ (Nat.card J).factorization p := by
    let : Fintype W := Fintype.ofFinite _
    have hw : Nat.card W = p ^ Module.finrank (ZMod p) W := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    have hj : Nat.card J = Nat.card W * Nat.card L :=
      (Nat.card_congr e.symm.toEquiv).trans
        ((Nat.card_congr SemidirectProduct.equivProd).trans (Nat.card_prod _ _))
    rw [hj, Nat.factorization_mul (Nat.card_pos (α := W)).ne' (Nat.card_pos (α := L)).ne',
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hcL, add_zero, hw,
      (Fact.out : p.Prime).factorization_pow, Finsupp.single_eq_same]
  have hactive : (∃ l : L, δ l ≠ 1) ↔ (∃ j : J, ψ (π j.val) ≠ 1) := by
    constructor
    · rintro ⟨l, hl⟩
      obtain ⟨j, rfl⟩ := π.subgroupMap_surjective J l
      exact ⟨j, hl⟩
    · rintro ⟨j, hj⟩
      exact ⟨π.subgroupMap J j, hj⟩
  change Nat.card (RelativeCocycles (⊥ : Subgroup J) σ) = _
  rw [hec, scalar_cocycles_card_mixed_semidirect ε δ hcL, hwcard]
  by_cases h : ∃ j : J, ψ (π j.val) ≠ 1
  · rw [if_pos h, if_pos (hactive.mpr h)]
  · rw [if_neg h, if_neg (fun hl => h (hactive.mp hl))]

open Classical in
/-- Each subgroup of the matched scalar model attains the Sylow bound for
cocycles, with the extra scalar parameter exactly when its action is nontrivial. -/
theorem scalar_cocycles_card_unit_subgroup {T V : Type*} [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (χ : T →* (ZMod p)ˣ) (hc : p.Coprime (Nat.card T)) :
    let D := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
    let π : D →* T := SemidirectProduct.rightHom
    ∀ J : Subgroup D,
      Nat.card (RelativeCocycles (⊥ : Subgroup J)
        ((scalarActionOfUnits (V := ZMod p) χ).comp (π.comp J.subtype))) =
        p ^ (Nat.card J).factorization p * (if ∃ j : J, χ (π j.val) ≠ 1 then p else 1) := by
  dsimp only
  intro J
  simpa only [if_pos rfl, if_true] using scalar_cocycles_card_mixed_subgroup χ χ hc J

open Classical in
/-- Adding a line with the same unit character gives the exact weighted
subgroup sum over the active matched scalar quotient model. -/
theorem matched_scalar_model_weighted_sum {T V : Type*} [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (χ : T →* (ZMod p)ˣ) (hc : p.Coprime (Nat.card T)) (w : ℕ → ℕ) :
    let D := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
    let π : D →* T := SemidirectProduct.rightHom
    let σ := (scalarActionOfUnits (V := ZMod p) χ).comp π
    let E := Multiplicative (ZMod p) ⋊[linearActionMulAut σ] D
    ∀ [Fintype (Subgroup D)] [Fintype (Subgroup E)],
      (∑ K : Subgroup E, w (Nat.card K)) =
        ∑ J : Subgroup D, (w (p * Nat.card J) +
          ((if ∃ j : J, χ (π j.val) ≠ 1 then p else 1) * p ^ (Nat.card J).factorization p) *
            w (Nat.card J)) := by
  classical
  let D := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
  let π : D →* T := SemidirectProduct.rightHom
  let σ := (scalarActionOfUnits (V := ZMod p) χ).comp π
  let φ := linearActionMulAut σ
  let E := Multiplicative (ZMod p) ⋊[φ] D
  dsimp only
  intro _ _
  let : Finite D := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let R := SemidirectProduct.toGroupExtension φ
  let s := SemidirectProduct.inr_splitting φ
  let : Fintype {K : Subgroup E // (⊥ : Subgroup E) ≤ K} := Fintype.ofFinite _
  let : Fintype {J : Subgroup D // (⊥ : Subgroup E).map R.rightHom ≤ J} := Fintype.ofFinite _
  have hex := scalar_weighted_interval_sum R (⊥ : Subgroup E) disjoint_bot_left w
  have hcoc (J : Subgroup D) : Nat.card (ExtensionFiber R ⊥ J) =
      (if ∃ j : J, χ (π j.val) ≠ 1 then p else 1) * p ^ (Nat.card J).factorization p + 1 := by
    have ha : linearizeZModAction p ((quotientConjAction R).comp J.subtype) = σ.comp J.subtype := by
      change linearizeZModAction p ((quotientConjAction (SemidirectProduct.toGroupExtension φ)).comp
        J.subtype) = _
      rw [semidirect_quotientConjAction]
      ext j x
      rfl
    rw [split_scalar_fiber_card_of_bot R s J, ha]
    rw [MonoidHom.comp_assoc, scalar_cocycles_card_unit_subgroup χ hc J, mul_comm]
  simp only [hcoc, Nat.add_sub_cancel] at hex
  let eE : Subgroup E ≃ {K : Subgroup E // (⊥ : Subgroup E) ≤ K} :=
    (Equiv.subtypeUnivEquiv fun _ => bot_le).symm
  let eD : Subgroup D ≃ {J : Subgroup D // (⊥ : Subgroup E).map R.rightHom ≤ J} :=
    (Equiv.subtypeUnivEquiv fun _ => by rw [Subgroup.map_bot]; exact bot_le).symm
  rw [← Equiv.sum_comp eE, ← Equiv.sum_comp eD] at hex
  have eE_val (K : Subgroup E) : (eE K).val = K := rfl
  have eD_val (J : Subgroup D) : (eD J).val = J := rfl
  have eD_act (J : Subgroup D) : (∃ j : (eD J).val, χ (π j.val) ≠ 1) ↔
      (∃ j : J, χ (π j.val) ≠ 1) := Iff.rfl
  simpa only [Function.comp_apply, eE_val, eD_val, eD_act, Subgroup.map_bot,
    Subgroup.relIndex_bot_left] using hex

open Classical in
/-- The active model realizes the rank-only upper weight when squares of
the acting character's image primes are absent from the acting group order. -/
theorem matched_scalar_model_rank_weight_sum {T V : Type*} [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (χ : T →* (ZMod p)ˣ) (hc : p.Coprime (Nat.card T))
    (hs : ∀ r : ℕ, r.Prime → r ∣ Nat.card χ.range → ¬ r ^ 2 ∣ Nat.card T)
    (w : ℕ → ℕ) :
    let D := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
    let π : D →* T := SemidirectProduct.rightHom
    let σ := (scalarActionOfUnits (V := ZMod p) χ).comp π
    let E := Multiplicative (ZMod p) ⋊[linearActionMulAut σ] D
    ∀ [Fintype (Subgroup D)] [Fintype (Subgroup E)],
      (∑ K : Subgroup E, w (Nat.card K)) =
        ∑ J : Subgroup D, scalarPrimePartRankWeight p (Nat.card χ.range) w (Nat.card J) := by
  classical
  let D := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
  let π : D →* T := SemidirectProduct.rightHom
  dsimp only
  intro _ _
  rw [matched_scalar_model_weighted_sum χ hc w]
  apply Finset.sum_congr rfl
  intro J _
  let L := J.map π
  obtain ⟨W, e, _⟩ := matched_scalar_subgroup_split χ hc J
  let : Fintype W := Fintype.ofFinite _
  have hcard : Nat.card J = p ^ Module.finrank (ZMod p) W * Nat.card L := by
    rw [Nat.card_congr e.symm.toEquiv, Nat.card_congr SemidirectProduct.equivProd,
      Nat.card_prod]
    change Nat.card W * Nat.card L = _
    rw [Nat.card_eq_fintype_card (α := W), Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  let : Finite χ.range := Finite.of_surjective χ.rangeRestrict χ.rangeRestrict_surjective
  have hcyc : IsCyclic χ.range := isCyclic_of_injective χ.range.subtype Subtype.coe_injective
  have hdetect := cyclic_image_detects_relIndex_of_image_primes hcyc χ.rangeRestrict
    χ.rangeRestrict_surjective (⊥ : Subgroup T) L bot_le bot_le
    (by simpa only [Subgroup.index_bot] using hs)
  rw [Subgroup.relIndex_bot_left] at hdetect
  have hunit : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]
  have himg := Subgroup.card_dvd_of_le (show χ.range ≤ ⊤ from le_top)
  rw [Subgroup.card_top, hunit] at himg
  have hpart (r : ℕ) (hr : r.Prime) (hd : r ∣ Nat.card χ.range) :
      r ∣ Nat.card J ↔ r ∣ Nat.card L := by
    have hp : p.Prime := Fact.out
    have hne : r ≠ p := by
      intro he
      have hh := (he ▸ hd).trans himg
      have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
      exact (not_le_of_gt (Nat.sub_lt hp.pos Nat.one_pos)) (Nat.le_of_dvd hpos hh)
    rw [hcard, hr.dvd_mul]
    refine or_iff_right ?_
    intro h
    rcases (Nat.dvd_prime hp).mp (hr.dvd_of_dvd_pow h) with h | h
    · exact hr.ne_one h
    · exact hne h
  have hact : (∃ j : J, χ (π j.val) ≠ 1) ↔ ∃ l ∈ L, χ.rangeRestrict l ≠ 1 := by
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨π j.val, ⟨j.val, j.property, rfl⟩, fun he => hj (congrArg Subtype.val he)⟩
    · rintro ⟨l, ⟨j, hj, rfl⟩, hl⟩
      exact ⟨⟨j, hj⟩, fun he => hl (Subtype.ext he)⟩
  have hcond : (∃ j : J, χ (π j.val) ≠ 1) ↔
      ∃ s : ℕ, s.Prime ∧ s ∣ Nat.card χ.range ∧ s ∣ Nat.card J := by
    rw [hact, hdetect]
    exact ⟨fun ⟨r, hr, hd, he⟩ => ⟨r, hr, hd, (hpart r hr hd).mpr he⟩,
      fun ⟨r, hr, hd, he⟩ => ⟨r, hr, hd, (hpart r hr hd).mp he⟩⟩
  unfold scalarPrimePartRankWeight
  by_cases ha : ∃ j : J, χ (π j.val) ≠ 1
  · rw [if_pos ha, if_pos (hcond.mp ha)]
  · rw [if_neg ha, if_neg (fun he => ha (hcond.mpr he))]

end LeftToSolve.MO242299
