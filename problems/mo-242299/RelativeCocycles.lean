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

private abbrev RelativeCocycles {G F V : Type*}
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


/-- For a cyclic image trivial on the bottom, activity over a squarefree
relative interval is exactly detection of a prime dividing the image order. -/
theorem cyclic_image_detects_relIndex {G C : Type*} [Group G] [Group C] [Finite C]
    (hcyc : IsCyclic C) (χ : G →* C) (hχ : Function.Surjective χ)
    (H J : Subgroup G) (hHJ : H ≤ J) (hH : H ≤ χ.ker)
    (hs : Squarefree H.index) :
    (∃ j ∈ J, χ j ≠ 1) ↔
      ∃ s : ℕ, s.Prime ∧ s ∣ Nat.card C ∧ s ∣ H.relIndex J := by
  constructor
  · rintro ⟨j, hj, hj'⟩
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
  · rintro ⟨s, hp, hC, hJ⟩
    let : Fact s.Prime := ⟨hp⟩
    let e := (zmodCyclicMulEquiv hcyc).symm
    let r : Multiplicative (ZMod (Nat.card C)) →* Multiplicative (ZMod s) :=
      (ZMod.castHom hC (ZMod s)).toAddMonoidHom.toMultiplicative
    have hr : Function.Surjective r := ZMod.castHom_surjective hC
    let ψ : G →* Multiplicative (ZMod s) := r.comp (e.toMonoidHom.comp χ)
    have hψ : Function.Surjective ψ := hr.comp (e.surjective.comp hχ)
    have hb : H ≤ ψ.ker := by
      intro h hh
      have he : χ h = 1 := hH hh
      change r (e (χ h)) = 1
      rw [he, map_one, map_one]
    have hcard : Nat.card (Multiplicative (ZMod s)) = s := by
      change Nat.card (ZMod s) = s
      rw [Nat.card_eq_fintype_card, ZMod.card]
    have hsq : ¬ s ^ 2 ∣ H.index := by
      intro he
      exact hp.ne_one (Nat.isUnit_iff.mp (hs s (by simpa [pow_two] using he)))
    obtain ⟨j, hj, hj'⟩ :=
      (character_detects_relIndex hp hcard ψ hψ H J hHJ hb hsq).mpr hJ
    exact ⟨j, hj, fun he => hj' (by change r (e (χ j)) = 1; rw [he, map_one, map_one])⟩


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
  let : Finite ρ.range := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  have hcyc : IsCyclic ρ.range :=
    isCyclic_of_injective ((scalarUnit F).comp ρ.range.subtype)
      ((scalarUnit_injective F).comp Subtype.coe_injective)
  have hker : H ≤ ρ.rangeRestrict.ker := by
    intro x hx
    apply Subtype.ext
    exact hH x hx
  apply Finset.sum_congr rfl
  intro J _
  have he := cyclic_image_detects_relIndex hcyc ρ.rangeRestrict ρ.rangeRestrict_surjective
    H J.val J.property hker hs
  have hcond : (∃ g ∈ J.val, ρ g ≠ 1) ↔ (∃ g ∈ J.val, ρ.rangeRestrict g ≠ 1) := by
    constructor
    · rintro ⟨g, hg, hneq⟩
      exact ⟨g, hg, fun h => hneq (congrArg Subtype.val h)⟩
    · rintro ⟨g, hg, hneq⟩
      exact ⟨g, hg, fun h => hneq (Subtype.ext h)⟩
  have hcases := (and_iff_right hH).trans (hcond.trans he)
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

end LeftToSolve.MO242299
