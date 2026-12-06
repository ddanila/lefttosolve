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


private theorem scalar_fixed_eq_zero {F : Type*} [Field F] {e : F ≃ₗ[F] F}
    (hne : e ≠ 1) {v : F} (hv : e v = v) : v = 0 := by
  have hw (x : F) : e x = x * e 1 := by
    calc
      e x = e (x • (1 : F)) := by simp
      _ = x * e 1 := e.map_smul x 1
  by_contra hv0
  have h1 : e 1 = 1 := mul_left_cancel₀ hv0
    ((hw v).symm.trans (hv.trans (mul_one v).symm))
  apply hne
  ext x
  change e x = x
  rw [hw, h1, mul_one]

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

end LeftToSolve.MO242299
