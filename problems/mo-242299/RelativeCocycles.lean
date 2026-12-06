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

end LeftToSolve.MO242299
