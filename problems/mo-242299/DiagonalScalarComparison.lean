import ScalarCocycleFiberComparison
import SolvableIndexPrimes

namespace LeftToSolve.MO242299

/-- An invariant submodule of two distinct scalar blocks splits along
their coordinate subspaces. One separating group element suffices. -/
noncomputable def diagonalSubmoduleEquiv
    {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (S : Submodule F (V × W)) (a b : F) (hab : a ≠ b)
    (hinv : ∀ v w, (v, w) ∈ S → (a • v, b • w) ∈ S) :
    S ≃ₗ[F] (S.comap (LinearMap.inl F V W)) × (S.comap (LinearMap.inr F V W)) := by
  let U := S.comap (LinearMap.inl F V W)
  let Z := S.comap (LinearMap.inr F V W)
  have hu (x : S) : x.val.1 ∈ U := by
    have hh := S.sub_mem (hinv x.val.1 x.val.2 x.property) (S.smul_mem b x.property)
    have hdiff : (a - b) • (x.val.1, (0 : W)) ∈ S := by
      convert hh using 1
      apply Prod.ext
      · exact sub_smul a b x.val.1
      · simp
    have hleft := S.smul_mem (a - b)⁻¹ hdiff
    rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hab), one_smul] at hleft
    exact hleft
  have hz (x : S) : x.val.2 ∈ Z := by
    have hh := S.sub_mem x.property (show (x.val.1, (0 : W)) ∈ S from hu x)
    change ((0 : V), x.val.2) ∈ S
    convert hh using 1
    apply Prod.ext <;> simp
  refine
    { toFun := fun x => (⟨x.val.1, hu x⟩, ⟨x.val.2, hz x⟩)
      invFun := fun x => ⟨(x.1.val, x.2.val), ?_⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  convert S.add_mem x.1.property x.2.property using 1
  apply Prod.ext <;> simp

@[simp] theorem diagonalSubmoduleEquiv_val
    {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (S : Submodule F (V × W)) (a b : F) (hab : a ≠ b)
    (hinv : ∀ v w, (v, w) ∈ S → (a • v, b • w) ∈ S) (x : S) :
    ((diagonalSubmoduleEquiv S a b hab hinv x).1.val, (diagonalSubmoduleEquiv S a b hab hinv x).2.val) =
      x.val := rfl

/-- Equivariant scalar forms are invariant under a linear equivalence
intertwining the two actions on the domain. -/
def equivariantScalarFormsCongr
    {T F V W : Type*} [Group T] [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (ρ : T →* V ≃ₗ[F] V) (η : T →* W ≃ₗ[F] W) (τ : T →* F ≃ₗ[F] F)
    (e : V ≃ₗ[F] W) (he : ∀ t v, e (ρ t v) = η t (e v)) :
    {L : V →ₗ[F] F // ∀ t v, L (ρ t v) = τ t (L v)} ≃
      {L : W →ₗ[F] F // ∀ t w, L (η t w) = τ t (L w)} where
  toFun L := ⟨L.val.comp e.symm.toLinearMap, fun t w => by
    change L.val (e.symm (η t w)) = τ t (L.val (e.symm w))
    have h := he t (e.symm w)
    rw [e.apply_symm_apply] at h
    rw [← h, e.symm_apply_apply, L.property]⟩
  invFun L := ⟨L.val.comp e.toLinearMap, fun t v => by
    change L.val (e (ρ t v)) = τ t (L.val (e v))
    rw [he, L.property]⟩
  left_inv L := Subtype.ext (LinearMap.ext fun v => congrArg L.val (e.symm_apply_apply v))
  right_inv L := Subtype.ext (LinearMap.ext fun w => congrArg L.val (e.apply_symm_apply w))

open Classical in
/-- A scalar block contributes its entire dual exactly when its action
equals the coefficient character. -/
theorem equivariant_scalar_forms_card
    {T V : Type*} [Group T] [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (χ θ : T →* (ZMod p)ˣ) :
    Nat.card {L : V →ₗ[ZMod p] ZMod p // ∀ t v,
      L (scalarActionOfUnits χ t v) = scalarActionOfUnits θ t (L v)} =
      if χ = θ then Nat.card V else 1 := by
  let D := {L : V →ₗ[ZMod p] ZMod p // ∀ t v,
    L (scalarActionOfUnits χ t v) = scalarActionOfUnits θ t (L v)}
  by_cases h : χ = θ
  · subst θ
    rw [if_pos rfl]
    refine (Nat.card_congr (Equiv.subtypeUnivEquiv fun L t v => ?_)).trans elementary_dual_card
    change L ((χ t : ZMod p) • v) = (χ t : ZMod p) • L v
    exact L.map_smul _ _
  · rw [if_neg h]
    have hne : ∃ t, χ t ≠ θ t := by
      by_contra hn
      push Not at hn
      exact h (MonoidHom.ext hn)
    obtain ⟨t, ht⟩ := hne
    have hz (x : D) (v : V) : x.val v = 0 := by
      have he := x.property t v
      change x.val ((χ t : ZMod p) • v) = (θ t : ZMod p) * x.val v at he
      rw [map_smul, smul_eq_mul] at he
      have hzero : ((χ t : ZMod p) - (θ t : ZMod p)) * x.val v = 0 := by
        rw [sub_mul, he, sub_self]
      exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr fun hval => ht (Units.ext hval))
    let : Unique D := ⟨⟨⟨0, fun _ _ => (map_zero _).symm⟩⟩, fun x =>
      Subtype.ext (LinearMap.ext fun v => hz x v)⟩
    exact Nat.card_unique


open Classical in
/-- The diagonal kernel contributes exactly the dimensions on which the
coefficient character agrees with the acting character. When the two
blocks have the same restricted character, the invariant subspace can
mix the coordinates and is counted as a whole. -/
theorem diagonal_equivariant_scalar_forms_card
    {T V W : Type*} [Group T] [AddCommGroup V] [Finite V] [AddCommGroup W] [Finite W]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Module (ZMod p) W]
    (χ ψ θ : T →* (ZMod p)ˣ) (S : Submodule (ZMod p) (V × W))
    (ρ : T →* S ≃ₗ[ZMod p] S)
    (hρ : ∀ t x, (ρ t x).val = ((χ t : ZMod p) • x.val.1, (ψ t : ZMod p) • x.val.2)) :
    Nat.card {L : S →ₗ[ZMod p] ZMod p // ∀ t x, L (ρ t x) = scalarActionOfUnits θ t (L x)} =
      if χ = ψ then (if χ = θ then Nat.card S else 1)
      else (if χ = θ then Nat.card (S.comap (LinearMap.inl (ZMod p) V W)) else 1) *
        (if ψ = θ then Nat.card (S.comap (LinearMap.inr (ZMod p) V W)) else 1) := by
  by_cases h : χ = ψ
  · subst ψ
    rw [if_pos rfl]
    have he : ρ = scalarActionOfUnits (V := S) χ := by
      apply MonoidHom.ext
      intro t
      apply LinearEquiv.ext
      intro x
      exact Subtype.ext (hρ t x)
    rw [he, equivariant_scalar_forms_card]
  · rw [if_neg h]
    have ht : ∃ t, χ t ≠ ψ t := by
      by_contra hn
      push Not at hn
      exact h (MonoidHom.ext hn)
    obtain ⟨t, ht⟩ := ht
    let F := ZMod p
    let U := S.comap (LinearMap.inl F V W)
    let Z := S.comap (LinearMap.inr F V W)
    let a : F := χ t
    let b : F := ψ t
    have hab : a ≠ b := fun he => ht (Units.ext he)
    have hS (v : V) (w : W) (hw : (v, w) ∈ S) : (a • v, b • w) ∈ S := by
      rw [← hρ t (⟨(v, w), hw⟩ : S)]
      exact (ρ t ⟨(v, w), hw⟩).property
    let e := diagonalSubmoduleEquiv S a b hab hS
    let α := scalarActionOfUnits (V := U) χ
    let β := scalarActionOfUnits (V := Z) ψ
    let τ := scalarActionOfUnits (V := F) θ
    have he (r : T) (x : S) : e (ρ r x) = prodLinearAction α β r (e x) := by
      apply Prod.ext
      · apply Subtype.ext
        exact congrArg Prod.fst (hρ r x)
      · apply Subtype.ext
        exact congrArg Prod.snd (hρ r x)
    rw [Nat.card_congr (equivariantScalarFormsCongr ρ (prodLinearAction α β) τ e he),
      Nat.card_congr (equivariantScalarFormsProd α β τ), Nat.card_prod,
      equivariant_scalar_forms_card, equivariant_scalar_forms_card]


open Classical in
/-- Over a group of order prime to p, the only scalar cocycle parameter
is the principal one, present exactly for a nontrivial character. -/
theorem scalar_cocycles_card_coprime_action {T : Type*} [Group T] [Finite T]
    {p : ℕ} [Fact p.Prime] (θ : T →* (ZMod p)ˣ) (hc : p.Coprime (Nat.card T)) :
    Nat.card (RelativeCocycles (⊥ : Subgroup T) (scalarActionOfUnits (V := ZMod p) θ)) =
      if ∃ t : T, θ t ≠ 1 then p else 1 := by
  let τ := scalarActionOfUnits (V := ZMod p) θ
  have hi : ((⊥ : Subgroup T).index : ZMod p) ≠ 0 := by
    rw [Subgroup.index_bot]
    exact fun h => ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hc)
      ((CharP.cast_eq_zero_iff (ZMod p) p _).mp h)
  have he := scalar_full_projection_card (⊥ : Subgroup T) τ Fact.out (Nat.card_zmod p) hi
  rw [scalar_full_projection_card_add_one] at he
  have hb : ∀ t ∈ (⊥ : Subgroup T), τ t = 1 := by
    intro t ht
    rw [Subgroup.mem_bot.mp ht, map_one]
  have hθ (t : T) : τ t = 1 ↔ θ t = 1 := by
    constructor
    · intro ht
      apply Units.ext
      have hx := DFunLike.congr_fun ht (1 : ZMod p)
      change (θ t : ZMod p) * 1 = 1 at hx
      simpa only [mul_one, Units.val_one] using hx
    · intro ht
      ext v
      change (θ t : ZMod p) * v = v
      rw [ht, Units.val_one, one_mul]
  change Nat.card (RelativeCocycles (⊥ : Subgroup T) τ) = _
  by_cases ha : ∃ t : T, θ t ≠ 1
  · obtain ⟨t, ht⟩ := ha
    rw [if_pos ⟨t, ht⟩]
    rw [if_pos ⟨hb, ⟨t, fun hx => ht ((hθ t).mp hx)⟩⟩] at he
    omega
  · rw [if_neg ha]
    rw [if_neg (fun h => ha (h.2.imp fun t hx h => hx ((hθ t).mpr h)))] at he
    omega

open Classical in
/-- The cocycle count on every subgroup of the diagonal two-character
model is determined by its actual elementary intersection and the
restrictions of all three characters to its projected acting group. -/
theorem scalar_cocycles_card_diagonal_subgroup
    {T V W : Type*} [Group T] [Finite T] [AddCommGroup V] [Finite V] [AddCommGroup W] [Finite W]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Module (ZMod p) W]
    (χ ψ θ : T →* (ZMod p)ˣ) (hc : p.Coprime (Nat.card T)) :
    let ρ := prodLinearAction (scalarActionOfUnits (V := V) χ) (scalarActionOfUnits (V := W) ψ)
    let D := Multiplicative (V × W) ⋊[linearActionMulAut ρ] T
    let π : D →* T := SemidirectProduct.rightHom
    ∀ J : Subgroup D,
      let L := J.map π
      let S := AddSubgroup.toZModSubmodule p (show AddSubgroup (V × W) from
        (J.comap SemidirectProduct.inl).toAddSubgroup)
      let α := χ.comp L.subtype
      let β := ψ.comp L.subtype
      let γ := θ.comp L.subtype
      Nat.card (RelativeCocycles (⊥ : Subgroup J)
        ((scalarActionOfUnits (V := ZMod p) θ).comp (π.comp J.subtype))) =
        (if α = β then (if α = γ then Nat.card S else 1)
          else (if α = γ then Nat.card (S.comap (LinearMap.inl (ZMod p) V W)) else 1) *
            (if β = γ then Nat.card (S.comap (LinearMap.inr (ZMod p) V W)) else 1)) *
        (if ∃ t : L, γ t ≠ 1 then p else 1) := by
  let ρ := prodLinearAction (scalarActionOfUnits (V := V) χ) (scalarActionOfUnits (V := W) ψ)
  let D := Multiplicative (V × W) ⋊[linearActionMulAut ρ] T
  let π : D →* T := SemidirectProduct.rightHom
  dsimp only
  intro J
  let L := J.map π
  let S := AddSubgroup.toZModSubmodule p (show AddSubgroup (V × W) from
        (J.comap SemidirectProduct.inl).toAddSubgroup)
  let α := χ.comp L.subtype
  let β := ψ.comp L.subtype
  let γ := θ.comp L.subtype
  let τ := scalarActionOfUnits (V := ZMod p) γ
  let σ := (scalarActionOfUnits (V := ZMod p) θ).comp (π.comp J.subtype)
  obtain ⟨η, hη, e, he⟩ := elementary_semidirect_subgroup_split ρ hc J
  let r : (Multiplicative S ⋊[linearActionMulAut η] L) →* L := SemidirectProduct.rightHom
  have hcomp : σ.comp e.toMonoidHom = τ.comp r := by
    ext x z
    change (θ (π (e x).val) : ZMod p) * z = (θ x.right.val : ZMod p) * z
    rw [he x]
  have hL : Nat.card L ∣ Nat.card T := by
    simpa only [Subgroup.card_top] using Subgroup.card_dvd_of_le (show L ≤ ⊤ from le_top)
  have hh := Nat.card_congr (relative_cocycles_equiv_mulEquiv_bot e σ)
  rw [hcomp] at hh
  change Nat.card (RelativeCocycles (⊥ : Subgroup J) σ) = _
  rw [hh, Nat.card_congr (scalar_cocycles_equiv_semidirect η τ), Nat.card_prod,
    diagonal_equivariant_scalar_forms_card α β γ S η hη,
    scalar_cocycles_card_coprime_action γ (hc.coprime_dvd_right hL)]


/-- Two cocycles whose restrictions to the kernel agree differ by a
cocycle pulled back from the quotient. Any finite encoding of the
possible restrictions therefore bounds the number of quotient fibers. -/
theorem relative_cocycles_card_le_quotient_mul_encoding
    {G Q F V A : Type*} [Group G] [Finite G] [Group Q] [Finite Q]
    [Field F] [AddCommGroup V] [Finite V] [Module F V] [Finite A]
    (H : Subgroup G) (f : G →* Q) (hf : Function.Surjective f) (τ : Q →* V ≃ₗ[F] V)
    (encode : RelativeCocycles H (τ.comp f) → A)
    (hencode : ∀ c d, encode c = encode d → ∀ x ∈ f.ker, c.val x = d.val x) :
    Nat.card (RelativeCocycles H (τ.comp f)) ≤
      Nat.card A * Nat.card (RelativeCocycles (H.map f) τ) := by
  classical
  let : Fintype A := Fintype.ofFinite _
  let B := H ⊔ f.ker
  have hmap : B.map f = H.map f := by
    change (H ⊔ f.ker).map f = _
    have hk : f.ker.map f = ⊥ := by
      apply le_antisymm _ bot_le
      rintro _ ⟨x, hx, rfl⟩
      exact Subgroup.mem_bot.mpr hx
    rw [Subgroup.map_sup, hk, sup_bot_eq]
  have hb (a : A) : Nat.card {c // encode c = a} ≤ Nat.card (RelativeCocycles (H.map f) τ) := by
    let U := {c // encode c = a}
    change Nat.card U ≤ _
    rcases isEmpty_or_nonempty U with hu | hu
    · rw [Finite.card_eq_zero_iff.mpr hu]
      exact Nat.zero_le _
    obtain ⟨c₀⟩ := hu
    let z (c : U) (x : G) := c.val.val x - c₀.val.val x
    have hz (c : U) (x y : G) : z c (x * y) = z c x + (τ.comp f) x (z c y) := by
      dsimp only [z]
      rw [c.val.property.1, c₀.val.property.1, map_sub]
      abel
    have hzH (c : U) (x : G) (hx : x ∈ H) : z c x = 0 := by
      change c.val.val x - c₀.val.val x = 0
      rw [c.val.property.2 x hx, c₀.val.property.2 x hx, sub_self]
    have hzB (c : U) (x : G) (hx : x ∈ B) : z c x = 0 := by
      let C : Subgroup G :=
        { carrier := {x | z c x = 0}
          one_mem' := hzH c 1 H.one_mem
          mul_mem' := fun {x y} hx hy => by
            change z c (x * y) = 0
            rw [hz, show z c x = 0 from hx, show z c y = 0 from hy, map_zero, zero_add]
          inv_mem' := fun {x} hx => by
            change z c x⁻¹ = 0
            have he := hz c x x⁻¹
            rw [mul_inv_cancel, hzH c 1 H.one_mem, show z c x = 0 from hx, zero_add] at he
            exact ((τ.comp f) x).injective (he.symm.trans (map_zero _).symm) }
      have hHC : H ≤ C := fun y hy => hzH c y hy
      have hkC : f.ker ≤ C := fun y hy =>
        sub_eq_zero.mpr (hencode c.val c₀.val (c.property.trans c₀.property.symm) y hy)
      exact sup_le hHC hkC hx
    let d (c : U) : RelativeCocycles B (τ.comp f) := ⟨z c, hz c, hzB c⟩
    have hd : Function.Injective d := by
      intro c c' h
      apply Subtype.ext
      apply Subtype.ext
      funext x
      exact sub_left_inj.mp (congrArg (fun v : RelativeCocycles B (τ.comp f) => v.val x) h)
    refine (Nat.card_le_card_of_injective d hd).trans_eq ?_
    rw [relative_cocycles_card_eq_of_surjective_of_kernel_le B f hf le_sup_right, hmap]
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv encode), Nat.card_sigma]
  calc
    _ ≤ ∑ _ : A, Nat.card (RelativeCocycles (H.map f) τ) := Finset.sum_le_sum (fun a _ => hb a)
    _ = _ := by simp [Nat.card_eq_fintype_card]


/-- If every relative cocycle vanishes on the kernel of a surjective
map, pullback preserves the relative cocycle count exactly. -/
theorem relative_cocycles_card_eq_of_vanish_on_kernel
    {G Q F V : Type*} [Group G] [Finite G] [Group Q] [Finite Q]
    [Field F] [AddCommGroup V] [Finite V] [Module F V]
    (H : Subgroup G) (f : G →* Q) (hf : Function.Surjective f) (τ : Q →* V ≃ₗ[F] V)
    (hker : ∀ c : RelativeCocycles H (τ.comp f), ∀ x ∈ f.ker, c.val x = 0) :
    Nat.card (RelativeCocycles H (τ.comp f)) = Nat.card (RelativeCocycles (H.map f) τ) := by
  have hu := relative_cocycles_card_le_quotient_mul_encoding H f hf τ
    (fun _ => ()) (fun c d _ x hx => (hker c x hx).trans (hker d x hx).symm)
  rw [show Nat.card Unit = 1 from Nat.card_unique, one_mul] at hu
  refine le_antisymm hu ?_
  let g (c : RelativeCocycles (H.map f) τ) : RelativeCocycles H (τ.comp f) :=
    ⟨c.val ∘ f, ⟨by
      intro x y
      change c.val (f (x * y)) = _
      rw [map_mul, c.property.1]
      rfl, fun x hx => c.property.2 _ ⟨x, hx, rfl⟩⟩⟩
  apply Nat.card_le_card_of_injective g
  intro c d h
  apply Subtype.ext
  funext t
  obtain ⟨x, rfl⟩ := hf t
  exact congrArg (fun z : RelativeCocycles H (τ.comp f) => z.val x) h

/-- A kernel whose order is invertible in the coefficient field
contributes no cocycles for an action pulled back from the quotient. -/
theorem relative_cocycles_card_eq_of_invertible_kernel_order
    {G Q F V : Type*} [Group G] [Finite G] [Group Q] [Finite Q]
    [Field F] [AddCommGroup V] [Finite V] [Module F V]
    (H : Subgroup G) (f : G →* Q) (hf : Function.Surjective f) (τ : Q →* V ≃ₗ[F] V)
    (hi : (Nat.card f.ker : F) ≠ 0) :
    Nat.card (RelativeCocycles H (τ.comp f)) = Nat.card (RelativeCocycles (H.map f) τ) := by
  apply relative_cocycles_card_eq_of_vanish_on_kernel H f hf τ
  intro c x hx
  let z (g : f.ker) := c.val g.val
  let ρ : f.ker →* V ≃ₗ[F] V := 1
  have hz (u v : f.ker) : z (u * v) = z u + ρ u (z v) := by
    change c.val (u.val * v.val) = c.val u.val + c.val v.val
    rw [c.property.1]
    change c.val u.val + τ (f u.val) (c.val v.val) = _
    rw [show f u.val = 1 from u.property, map_one]
    rfl
  have hb (g : f.ker) (hg : g ∈ (⊥ : Subgroup f.ker)) : z g = 0 := by
    rw [Subgroup.mem_bot.mp hg]
    exact c.property.2 1 H.one_mem
  have hidx : ((⊥ : Subgroup f.ker).index : F) ≠ 0 := by rwa [Subgroup.index_bot]
  obtain ⟨v, _, hv⟩ := relative_cocycle_principal ⊥ ρ hidx z hz hb
  exact (hv ⟨x, hx⟩).trans (sub_self v)

/-- The coprime-characteristic descent applies on each overgroup as
well: the restricted kernel has order dividing the original one. -/
theorem relative_cocycles_card_eq_subgroupMap_of_coprime_kernel
    {G Q : Type*} [Group G] [Finite G] [Group Q] [Finite Q] {p : ℕ} [Fact p.Prime]
    (H K : Subgroup G) (hHK : H ≤ K) (f : G →* Q)
    (τ : Q →* ZMod p ≃ₗ[ZMod p] ZMod p) (hcop : ¬ p ∣ Nat.card f.ker) :
    let J := K.map f
    Nat.card (RelativeCocycles (H.subgroupOf K) (τ.comp (f.comp K.subtype))) =
      Nat.card (RelativeCocycles ((H.map f).subgroupOf J) (τ.comp J.subtype)) := by
  let J := K.map f
  let g := f.subgroupMap K
  have hmap : (H.subgroupOf K).map g = (H.map f).subgroupOf J := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.val, hy, rfl⟩
    · rintro ⟨y, hy, he⟩
      exact ⟨⟨y, hHK hy⟩, hy, Subtype.ext he⟩
  let k : g.ker →* f.ker :=
    { toFun := fun x => ⟨x.val.val, congrArg Subtype.val (show g x.val = 1 from x.property)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hk : Function.Injective k := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : f.ker => z.val) h))
  have hi : (Nat.card g.ker : ZMod p) ≠ 0 := fun h =>
    hcop (((CharP.cast_eq_zero_iff (ZMod p) p _).mp h).trans (Subgroup.card_dvd_of_injective k hk))
  have he := relative_cocycles_card_eq_of_invertible_kernel_order (H.subgroupOf K) g
    (f.subgroupMap_surjective K) (τ.comp J.subtype) hi
  rw [hmap] at he
  exact he

/-- Restricting a cocycle to a cyclic prime kernel gives a linear
form on the prime field. -/
def scalarCocycleKernelForm {E G : Type*} [Group E] [Group G]
    {p : ℕ} [Fact p.Prime] (S : GroupExtension (Multiplicative (ZMod p)) E G)
    (H : Subgroup E) (τ : G →* ZMod p ≃ₗ[ZMod p] ZMod p)
    (c : RelativeCocycles H (τ.comp S.rightHom)) : ZMod p →ₗ[ZMod p] ZMod p :=
  AddMonoidHom.toZModLinearMap p
    { toFun := fun v => c.val (S.inl (Multiplicative.ofAdd v))
      map_zero' := by
        change c.val (S.inl 1) = 0
        rw [map_one]
        exact c.property.2 1 H.one_mem
      map_add' := fun x y => by
        change c.val (S.inl (Multiplicative.ofAdd x * Multiplicative.ofAdd y)) = _
        rw [map_mul, c.property.1]
        change c.val (S.inl (Multiplicative.ofAdd x)) +
          τ (S.rightHom (S.inl (Multiplicative.ofAdd x))) (c.val (S.inl (Multiplicative.ofAdd y))) = _
        rw [S.rightHom_inl, map_one]
        rfl }

/-- The kernel form intertwines conjugation on the prime kernel and the
coefficient action, including when the extension does not split. -/
theorem scalarCocycleKernelForm_equivariant {E G : Type*} [Group E] [Group G]
    {p : ℕ} [Fact p.Prime] (S : GroupExtension (Multiplicative (ZMod p)) E G)
    (H : Subgroup E) (τ : G →* ZMod p ≃ₗ[ZMod p] ZMod p)
    (c : RelativeCocycles H (τ.comp S.rightHom)) (t : G) (v : ZMod p) :
    scalarCocycleKernelForm S H τ c (linearizeZModAction p (quotientConjAction S) t v) =
      τ t (scalarCocycleKernelForm S H τ c v) := by
  obtain ⟨g, rfl⟩ := S.rightHom_surjective t
  let n := Multiplicative.ofAdd v
  have ha : quotientConjAction S (S.rightHom g) = S.conjAct g := by
    simp [quotientConjAction]
  let z := S.inl (S.conjAct g n)
  have he : z * g = g * S.inl n := by
    change S.inl (S.conjAct g n) * g = _
    rw [S.inl_conjAct_comm, inv_mul_cancel_right]
  have hz : S.rightHom z = 1 := S.rightHom_inl _
  have h := congrArg c.val he
  rw [c.property.1, c.property.1] at h
  change c.val z + τ (S.rightHom z) (c.val g) =
    c.val g + τ (S.rightHom g) (c.val (S.inl n)) at h
  rw [hz, map_one] at h
  change c.val z + c.val g = c.val g + τ (S.rightHom g) (c.val (S.inl n)) at h
  change c.val (S.inl (quotientConjAction S (S.rightHom g) n)) = _
  rw [ha]
  exact add_right_cancel (h.trans (add_comm _ _))

/-- If the coefficient character differs from the kernel character,
all relative cocycles vanish on the kernel and descend through it. -/
theorem relative_cocycles_card_eq_of_different_prime_character
    {E G : Type*} [Group E] [Finite E] [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (S : GroupExtension (Multiplicative (ZMod p)) E G)
    (H : Subgroup E) (τ : G →* ZMod p ≃ₗ[ZMod p] ZMod p)
    (hτ : linearizeZModAction p (quotientConjAction S) ≠ τ) :
    Nat.card (RelativeCocycles H (τ.comp S.rightHom)) =
      Nat.card (RelativeCocycles (H.map S.rightHom) τ) := by
  classical
  let ρ := linearizeZModAction p (quotientConjAction S)
  have hz (c : RelativeCocycles H (τ.comp S.rightHom)) (v : ZMod p) :
      scalarCocycleKernelForm S H τ c v = 0 := by
    let L := scalarCocycleKernelForm S H τ c
    have hL (w : ZMod p) : L w = w * L 1 := by
      simpa only [smul_eq_mul, mul_one] using L.map_smul w (1 : ZMod p)
    by_contra hn
    have hne : L 1 ≠ 0 := fun h => hn (by rw [hL, h, mul_zero])
    apply hτ
    apply MonoidHom.ext
    intro t
    apply LinearEquiv.ext
    intro w
    have h := scalarCocycleKernelForm_equivariant S H τ c t w
    change L (ρ t w) = τ t (L w) at h
    rw [hL (ρ t w), hL w] at h
    have hmul := (τ t).map_smul (L 1) w
    change τ t (L 1 * w) = L 1 * τ t w at hmul
    rw [mul_comm (L 1) w, mul_comm (L 1) (τ t w)] at hmul
    exact mul_right_cancel₀ hne (h.trans hmul)
  have hker (c : RelativeCocycles H (τ.comp S.rightHom)) (x : E) (hx : x ∈ S.rightHom.ker) :
      c.val x = 0 := by
    rw [← S.range_inl_eq_ker_rightHom] at hx
    obtain ⟨n, rfl⟩ := hx
    exact hz c (Multiplicative.toAdd n)
  exact relative_cocycles_card_eq_of_vanish_on_kernel H S.rightHom S.rightHom_surjective τ hker


open Classical in
/-- A prime kernel contributes at most one scalar parameter. It can
contribute only for its own character and only when it avoids the bottom. -/
theorem relative_cocycles_card_le_prime_character_factor
    {E G : Type*} [Group E] [Finite E] [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (S : GroupExtension (Multiplicative (ZMod p)) E G)
    (H : Subgroup E) (τ : G →* ZMod p ≃ₗ[ZMod p] ZMod p) :
    Nat.card (RelativeCocycles H (τ.comp S.rightHom)) ≤
      (if linearizeZModAction p (quotientConjAction S) = τ ∧ ¬ S.rightHom.ker ≤ H then p else 1) *
        Nat.card (RelativeCocycles (H.map S.rightHom) τ) := by
  by_cases h : linearizeZModAction p (quotientConjAction S) = τ ∧ ¬ S.rightHom.ker ≤ H
  · rw [if_pos h]
    have hb : Nat.card (RelativeCocycles H (τ.comp S.rightHom)) ≤
        Nat.card (ZMod p) * Nat.card (RelativeCocycles (H.map S.rightHom) τ) := by
      refine relative_cocycles_card_le_quotient_mul_encoding H S.rightHom S.rightHom_surjective τ
        (fun c => scalarCocycleKernelForm S H τ c 1) ?_
      intro c d hcd x hx
      rw [← S.range_inl_eq_ker_rightHom] at hx
      obtain ⟨n, rfl⟩ := hx
      let L := scalarCocycleKernelForm S H τ c
      let M := scalarCocycleKernelForm S H τ d
      let v := Multiplicative.toAdd n
      change L v = M v
      have hL : L v = v * L 1 := by
        simpa only [smul_eq_mul, mul_one] using L.map_smul v (1 : ZMod p)
      have hM : M v = v * M 1 := by
        simpa only [smul_eq_mul, mul_one] using M.map_smul v (1 : ZMod p)
      rw [hL, hM, show L 1 = M 1 from hcd]
    simpa only [Nat.card_zmod] using hb
  · rw [if_neg h, one_mul]
    by_cases hker : S.rightHom.ker ≤ H
    · exact (relative_cocycles_card_eq_of_surjective_of_kernel_le H S.rightHom S.rightHom_surjective hker τ).le
    · exact (relative_cocycles_card_eq_of_different_prime_character S H τ (fun he => h ⟨he, hker⟩)).le

open Classical in
/-- A split prime layer realizes the corresponding character factor
exactly for the trivial bottom, over an arbitrary acting group. -/
theorem scalar_cocycles_card_split_prime_character
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (ρ τ : G →* ZMod p ≃ₗ[ZMod p] ZMod p) :
    let E := Multiplicative (ZMod p) ⋊[linearActionMulAut ρ] G
    let r : E →* G := SemidirectProduct.rightHom
    Nat.card (RelativeCocycles (⊥ : Subgroup E) (τ.comp r)) =
      (if ρ = τ then p else 1) * Nat.card (RelativeCocycles (⊥ : Subgroup G) τ) := by
  dsimp only
  by_cases h : ρ = τ
  · subst τ
    rw [if_pos rfl]
    have hρ (g : G) (v : ZMod p) : ρ g v = (ρ g 1) • v := by
      have hv := (ρ g).map_smul v (1 : ZMod p)
      rw [smul_eq_mul, smul_eq_mul, mul_one] at hv
      exact hv.trans (mul_comm _ _)
    rw [Nat.card_congr (scalar_cocycles_equiv_matched_semidirect ρ ρ hρ), Nat.card_prod,
      elementary_dual_card, Nat.card_zmod]
  · rw [if_neg h, one_mul]
    let E := Multiplicative (ZMod p) ⋊[linearActionMulAut ρ] G
    let S := SemidirectProduct.toGroupExtension (linearActionMulAut ρ)
    let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
    have hρ : linearizeZModAction p (quotientConjAction S) = ρ := by
      change linearizeZModAction p
        (quotientConjAction (SemidirectProduct.toGroupExtension (linearActionMulAut ρ))) = _
      rw [semidirect_quotientConjAction]
      ext x v
      rfl
    change Nat.card (RelativeCocycles (⊥ : Subgroup E) (τ.comp S.rightHom)) = _
    rw [relative_cocycles_card_eq_of_different_prime_character S ⊥ τ (fun he => h (hρ.symm.trans he)), Subgroup.map_bot]


open Classical in
/-- In a split prime layer, a subgroup avoiding the kernel has the
same cocycles as its projection. A subgroup containing the kernel gains
the extra parameter exactly where its restricted characters agree. -/
theorem scalar_cocycles_card_subgroup_split_prime_character
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (ρ τ : G →* ZMod p ≃ₗ[ZMod p] ZMod p) :
    let E := Multiplicative (ZMod p) ⋊[linearActionMulAut ρ] G
    let r : E →* G := SemidirectProduct.rightHom
    ∀ K : Subgroup E,
      let J := K.map r
      let α := ρ.comp J.subtype
      let β := τ.comp J.subtype
      Nat.card (RelativeCocycles (⊥ : Subgroup K) (τ.comp (r.comp K.subtype))) =
        (if r.ker ≤ K ∧ α = β then p else 1) *
          Nat.card (RelativeCocycles (⊥ : Subgroup J) β) := by
  let C := Multiplicative (ZMod p)
  let E := C ⋊[linearActionMulAut ρ] G
  let r : E →* G := SemidirectProduct.rightHom
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  dsimp only
  intro K
  let J := K.map r
  let α := ρ.comp J.subtype
  let β := τ.comp J.subtype
  let σ := τ.comp (r.comp K.subtype)
  change Nat.card (RelativeCocycles (⊥ : Subgroup K) σ) =
    (if r.ker ≤ K ∧ α = β then p else 1) * Nat.card (RelativeCocycles (⊥ : Subgroup J) β)
  by_cases h : r.ker ≤ K
  · have hJ : J.comap r = K := by
      change (K.map r).comap r = K
      rw [Subgroup.comap_map_eq, sup_eq_left.mpr h]
    let D := C ⋊[linearActionMulAut α] J
    let e : D ≃* K :=
      { toFun := fun x => ⟨⟨x.left, x.right.val⟩, hJ ▸ x.right.property⟩
        invFun := fun x => ⟨x.val.left, ⟨x.val.right, ⟨x.val, x.property, rfl⟩⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    have hcomp : σ.comp e.toMonoidHom = β.comp (SemidirectProduct.rightHom : D →* J) := rfl
    have hc := Nat.card_congr (relative_cocycles_equiv_mulEquiv_bot e σ)
    rw [hcomp, scalar_cocycles_card_split_prime_character α β] at hc
    simpa only [h, true_and] using hc
  · rw [if_neg (fun he => h he.1), one_mul]
    let m : r.ker ≃ C :=
      { toFun := fun x => x.val.left
        invFun := fun c => ⟨SemidirectProduct.inl c, rfl⟩
        left_inv := fun x => Subtype.ext (SemidirectProduct.ext rfl (show 1 = x.val.right from x.property.symm))
        right_inv := fun _ => rfl }
    have hm : Nat.card r.ker = p := (Nat.card_congr m).trans (Nat.card_zmod p)
    have hdis := disjoint_avoided_prime_kernel K r.ker Fact.out hm h
    let f := r.subgroupMap K
    have hf : Function.Injective f := by
      apply f.ker_eq_bot_iff.mp
      apply le_antisymm _ bot_le
      intro x hx
      have he : x.val ∈ r.ker := congrArg Subtype.val (show f x = 1 from hx)
      exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.disjoint_def.mp hdis x.property he))
    let e := MulEquiv.ofBijective f ⟨hf, r.subgroupMap_surjective K⟩
    have hcomp : σ.comp e.symm.toMonoidHom = β := by
      ext x : 1
      exact congrArg β (e.apply_symm_apply x)
    exact (Nat.card_congr (relative_cocycles_equiv_mulEquiv_bot e.symm σ)).trans
      (congrArg (fun δ => Nat.card (RelativeCocycles (⊥ : Subgroup J) δ)) hcomp)


open Classical in
/-- The character-sensitive upper bound applies to each overgroup in
the original interval, whether it contains or avoids the prime kernel. -/
theorem relative_cocycles_card_overgroup_le_prime_character
    {E G : Type*} [Group E] [Finite E] [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (S : GroupExtension (Multiplicative (ZMod p)) E G)
    (H K : Subgroup E) (hHK : H ≤ K) (τ : G →* ZMod p ≃ₗ[ZMod p] ZMod p) :
    let q := S.rightHom
    let J := K.map q
    let ρ := linearizeZModAction p (quotientConjAction S)
    let α := ρ.comp J.subtype
    let β := τ.comp J.subtype
    Nat.card (RelativeCocycles (H.subgroupOf K) (τ.comp (q.comp K.subtype))) ≤
      (if q.ker ≤ K ∧ ¬ q.ker ≤ H ∧ α = β then p else 1) *
        Nat.card (RelativeCocycles ((H.map q).subgroupOf J) β) := by
  let q := S.rightHom
  let J := K.map q
  let ρ := linearizeZModAction p (quotientConjAction S)
  let α := ρ.comp J.subtype
  let β := τ.comp J.subtype
  let f := q.subgroupMap K
  have hf : Function.Surjective f := q.subgroupMap_surjective K
  have hB : (H.subgroupOf K).map f = (H.map q).subgroupOf J := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.val, hy, rfl⟩
    · rintro ⟨y, hy, he⟩
      exact ⟨⟨y, hHK hy⟩, hy, Subtype.ext he⟩
  have hker : f.ker = q.ker.subgroupOf K := by
    ext x
    constructor
    · exact fun hx => congrArg Subtype.val (show f x = 1 from hx)
    · exact fun hx => Subtype.ext (show q x.val = 1 from hx)
  change Nat.card (RelativeCocycles (H.subgroupOf K) (β.comp f)) ≤
    (if q.ker ≤ K ∧ ¬ q.ker ≤ H ∧ α = β then p else 1) *
      Nat.card (RelativeCocycles ((H.map q).subgroupOf J) β)
  by_cases h : q.ker ≤ K
  · let R : GroupExtension (Multiplicative (ZMod p)) K J :=
      { inl := S.inl.codRestrict K (fun n => h (S.rightHom_inl n))
        rightHom := f
        inl_injective := fun _ _ he => S.inl_injective (congrArg Subtype.val he)
        range_inl_eq_ker_rightHom := by
          ext x
          constructor
          · rintro ⟨n, rfl⟩
            exact Subtype.ext (S.rightHom_inl n)
          · intro hx
            have he : x.val ∈ q.ker := congrArg Subtype.val hx
            rw [← S.range_inl_eq_ker_rightHom] at he
            obtain ⟨n, hn⟩ := he
            exact ⟨n, Subtype.ext hn⟩
        rightHom_surjective := hf }
    have ha : linearizeZModAction p (quotientConjAction R) = α := by
      ext t v
      obtain ⟨x, rfl⟩ := hf t
      have hR : quotientConjAction R (R.rightHom x) = R.conjAct x := by simp [quotientConjAction]
      have hS : quotientConjAction S (q x.val) = S.conjAct x.val := by simp [q, quotientConjAction]
      let n := Multiplicative.ofAdd v
      change Multiplicative.toAdd (quotientConjAction R (R.rightHom x) n) =
        Multiplicative.toAdd (quotientConjAction S (q x.val) n)
      rw [hR, hS]
      apply congrArg Multiplicative.toAdd
      apply S.inl_injective
      rw [S.inl_conjAct_comm]
      exact congrArg Subtype.val (R.inl_conjAct_comm (e := x) (n := n))
    have hb : f.ker ≤ H.subgroupOf K ↔ q.ker ≤ H := by
      rw [hker]
      exact ⟨fun hle x hx => @hle ⟨x, h hx⟩ hx, fun hle x hx => hle hx⟩
    have hh := relative_cocycles_card_le_prime_character_factor R (H.subgroupOf K) β
    change _ ≤ (if linearizeZModAction p (quotientConjAction R) = β ∧ ¬ f.ker ≤ H.subgroupOf K
      then p else 1) * Nat.card (RelativeCocycles ((H.subgroupOf K).map f) β) at hh
    simpa only [ha, hb, hB, h, true_and, and_comm] using hh
  · rw [if_neg (fun ha => h ha.1), one_mul]
    have hn : Nat.card q.ker = p := by
      rw [← S.range_inl_eq_ker_rightHom]
      exact (Nat.card_congr (MonoidHom.ofInjective S.inl_injective).toEquiv).symm.trans (Nat.card_zmod p)
    have hd := disjoint_avoided_prime_kernel K q.ker Fact.out hn h
    have hk : f.ker ≤ H.subgroupOf K := by
      rw [hker]
      intro x hx
      have he : x.val = 1 := Subgroup.disjoint_def.mp hd x.property hx
      change x.val ∈ H
      rw [he]
      exact H.one_mem
    exact (relative_cocycles_card_eq_of_surjective_of_kernel_le (H.subgroupOf K) f hf hk β).le.trans_eq
      (congrArg (fun B => Nat.card (RelativeCocycles B β)) hB)


private theorem restricted_characters_eq_iff {G A U : Type*} [Group G] [Group A] [Monoid U]
    (J : Subgroup G) (f : G →* A) (χ τ : A →* U) :
    (χ.comp f).comp J.subtype = (τ.comp f).comp J.subtype ↔ ∀ a ∈ J.map f, χ a = τ a := by
  constructor
  · intro h a ha
    obtain ⟨x, hx, rfl⟩ := ha
    exact DFunLike.congr_fun h (⟨x, hx⟩ : J)
  · intro h
    apply MonoidHom.ext
    intro x
    exact h (f x.val) ⟨x.val, x.property, rfl⟩

/-- A split comparison lifts all cocycle bounds if it matches each
avoiding fiber and preserves every equality that permits a new
kernel parameter in the source. -/
theorem lift_prime_embedding_of_cocycle_bounds
    {G D A : Type} [Group G] [Finite G] [Group D] [Finite D] [Group A]
    {p : ℕ} [Fact p.Prime] (H N : Subgroup G) [N.Normal]
    (hN : Nat.card N = p) (havoid : ¬ N ≤ H)
    (φ : (G ⧸ N) →* A) (ψ : D →* A) (σ : D →* ZMod p ≃ₗ[ZMod p] ZMod p)
    (hi : Nat.card D = (H.map (QuotientGroup.mk' N)).index)
    (e : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J} ↪ Subgroup D)
    (he : ∀ J, Nat.card (e J) = (H.map (QuotientGroup.mk' N)).relIndex J.val)
    (hmark : ∀ J, (e J).map ψ = J.val.map φ)
    (hcap : ∀ J (τ : A →* ZMod p ≃ₗ[ZMod p] ZMod p),
      Nat.card (RelativeCocycles ((H.map (QuotientGroup.mk' N)).subgroupOf J.val)
        ((τ.comp φ).comp J.val.subtype)) ≤
        Nat.card (RelativeCocycles (⊥ : Subgroup (e J)) ((τ.comp ψ).comp (e J).subtype)))
    (hfib : ∀ J, Nat.card {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J.val ∧ ¬ N ≤ K} ≤
      Nat.card (RelativeCocycles (⊥ : Subgroup (e J)) (σ.comp (e J).subtype)))
    (hchar : ∀ J (τ : A →* ZMod p ≃ₗ[ZMod p] ZMod p),
      (linearizeZModAction p (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN))).comp J.val.subtype =
        (τ.comp φ).comp J.val.subtype →
      σ.comp (e J).subtype = (τ.comp ψ).comp (e J).subtype) :
    let q := QuotientGroup.mk' N
    let E := Multiplicative (ZMod p) ⋊[linearActionMulAut σ] D
    let r : E →* D := SemidirectProduct.rightHom
    Nat.card E = H.index ∧
      ∃ i : {K : Subgroup G // H ≤ K} ↪ Subgroup E,
        ∀ K, Nat.card (i K) = H.relIndex K.val ∧
          (i K).map (ψ.comp r) = K.val.map (φ.comp q) ∧
          (i K).map r = e ⟨K.val.map q, Subgroup.map_mono K.property⟩ ∧
          ∀ τ : A →* ZMod p ≃ₗ[ZMod p] ZMod p,
            Nat.card (RelativeCocycles (H.subgroupOf K.val) ((τ.comp (φ.comp q)).comp K.val.subtype)) ≤
              Nat.card (RelativeCocycles (⊥ : Subgroup (i K)) ((τ.comp (ψ.comp r)).comp (i K).subtype)) := by
  classical
  let q := QuotientGroup.mk' N
  let B := H.map q
  let C := Multiplicative (ZMod p)
  let E := C ⋊[linearActionMulAut σ] D
  let r : E →* D := SemidirectProduct.rightHom
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let M := r.ker
  let u := QuotientGroup.quotientKerEquivOfSurjective r SemidirectProduct.rightHom_surjective
  let m : M ≃ C :=
    { toFun := fun x => x.val.left
      invFun := fun c => ⟨SemidirectProduct.inl c, rfl⟩
      left_inv := fun x => Subtype.ext (SemidirectProduct.ext rfl (show 1 = x.val.right from x.property.symm))
      right_inv := fun _ => rfl }
  have hM : Nat.card M = p := (Nat.card_congr m).trans (Nat.card_zmod p)
  let k := e.trans u.symm.mapSubgroup.toEmbedding
  have hk (J) : Nat.card (k J) = B.relIndex J.val :=
    (Nat.card_congr ((e J).equivMapOfInjective u.symm.toMonoidHom u.symm.injective).toEquiv).symm.trans (he J)
  obtain ⟨hE, i, hf⟩ := lift_prime_embedding_of_avoiding_fiber_comparison H N M Fact.out hN hM havoid
    ((Nat.card_congr u.toEquiv).trans hi) k hk
    (fun J => (hfib J).trans (semidirect_avoiding_fiber_card_ge_cocycles σ (e J)))
  have hu : u.toMonoidHom.comp u.symm.toMonoidHom = MonoidHom.id D := by
    ext x : 1
    exact u.apply_symm_apply x
  refine ⟨hE, i, ?_⟩
  intro K
  let J : {J : Subgroup (G ⧸ N) // B ≤ J} := ⟨K.val.map q, Subgroup.map_mono K.property⟩
  have hpJ : (i K).map r = e J := by
    have hh := congrArg (Subgroup.map u.toMonoidHom) (hf K).1
    rw [Subgroup.map_map] at hh
    change (i K).map r = ((e J).map u.symm.toMonoidHom).map u.toMonoidHom at hh
    rw [Subgroup.map_map, hu, Subgroup.map_id] at hh
    exact hh
  refine ⟨(hf K).2.2, ?_, hpJ, ?_⟩
  · change (i K).map (ψ.comp r) = K.val.map (φ.comp q)
    rw [← Subgroup.map_map, hpJ, hmark J, Subgroup.map_map]
  · intro τ
    let ρ := linearizeZModAction p (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN))
    have hsrc := relative_cocycles_card_overgroup_le_prime_character
      (primeCyclicQuotientExtension N Fact.out hN) H K.val K.property (τ.comp φ)
    have htarget := scalar_cocycles_card_subgroup_split_prime_character σ (τ.comp ψ) (i K)
    change Nat.card (RelativeCocycles (H.subgroupOf K.val) ((τ.comp φ).comp (q.comp K.val.subtype))) ≤
      Nat.card (RelativeCocycles (⊥ : Subgroup (i K)) ((τ.comp ψ).comp (r.comp (i K).subtype)))
    rw [htarget, hpJ, (hf K).2.1]
    have hs :
        Nat.card (RelativeCocycles (H.subgroupOf K.val) ((τ.comp φ).comp (q.comp K.val.subtype))) ≤
          (if N ≤ K.val ∧ ρ.comp J.val.subtype = (τ.comp φ).comp J.val.subtype then p else 1) *
            Nat.card (RelativeCocycles (B.subgroupOf J.val) ((τ.comp φ).comp J.val.subtype)) := by
      dsimp only at hsrc
      change Nat.card (RelativeCocycles (H.subgroupOf K.val) ((τ.comp φ).comp (q.comp K.val.subtype))) ≤
        (if q.ker ≤ K.val ∧ ¬ q.ker ≤ H ∧
          (linearizeZModAction p (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN))).comp J.val.subtype =
            (τ.comp φ).comp J.val.subtype then p else 1) *
          Nat.card (RelativeCocycles (B.subgroupOf J.val) ((τ.comp φ).comp J.val.subtype)) at hsrc
      rw [show q.ker = N from QuotientGroup.ker_mk' N] at hsrc
      simpa only [havoid, not_false_eq_true, true_and] using hsrc
    refine hs.trans (Nat.mul_le_mul ?_ (hcap J τ))
    split
    · rename_i h
      rw [if_pos ⟨h.1, hchar J τ h.2⟩]
    · split
      · exact (Fact.out : p.Prime).one_lt.le
      · rfl


/-- A split comparison simultaneously preserves the cocycle bounds for
every character of a shared acting quotient. Different layers can use
different characters of that quotient. -/
theorem lift_prime_embedding_of_cocycle_comparison
    {G D A : Type} [Group G] [Finite G] [Group D] [Finite D] [Group A]
    {p : ℕ} [Fact p.Prime] (H N : Subgroup G) [N.Normal]
    (hN : Nat.card N = p) (havoid : ¬ N ≤ H)
    (φ : (G ⧸ N) →* A) (ψ : D →* A) (χ : A →* ZMod p ≃ₗ[ZMod p] ZMod p)
    (hχ : linearizeZModAction p (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN)) =
      χ.comp φ)
    (hi : Nat.card D = (H.map (QuotientGroup.mk' N)).index)
    (e : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J} ↪ Subgroup D)
    (he : ∀ J, Nat.card (e J) = (H.map (QuotientGroup.mk' N)).relIndex J.val)
    (hmark : ∀ J, (e J).map ψ = J.val.map φ)
    (hcap : ∀ J (τ : A →* ZMod p ≃ₗ[ZMod p] ZMod p),
      Nat.card (RelativeCocycles ((H.map (QuotientGroup.mk' N)).subgroupOf J.val)
        ((τ.comp φ).comp J.val.subtype)) ≤
        Nat.card (RelativeCocycles (⊥ : Subgroup (e J)) ((τ.comp ψ).comp (e J).subtype))) :
    let q := QuotientGroup.mk' N
    let E := Multiplicative (ZMod p) ⋊[linearActionMulAut (χ.comp ψ)] D
    let r : E →* D := SemidirectProduct.rightHom
    Nat.card E = H.index ∧
      ∃ i : {K : Subgroup G // H ≤ K} ↪ Subgroup E,
        ∀ K, Nat.card (i K) = H.relIndex K.val ∧
          (i K).map (ψ.comp r) = K.val.map (φ.comp q) ∧
          ∀ τ : A →* ZMod p ≃ₗ[ZMod p] ZMod p,
            Nat.card (RelativeCocycles (H.subgroupOf K.val) ((τ.comp (φ.comp q)).comp K.val.subtype)) ≤
              Nat.card (RelativeCocycles (⊥ : Subgroup (i K)) ((τ.comp (ψ.comp r)).comp (i K).subtype)) := by
  obtain ⟨hc, i, hi⟩ := lift_prime_embedding_of_cocycle_bounds H N hN havoid φ ψ (χ.comp ψ)
    hi e he hmark hcap
    (by
      intro J
      refine (prime_avoiding_fiber_card_le_scalar_cocycles H N hN J.val J.property).trans ?_
      rw [hχ]
      exact hcap J χ)
    (by
      intro J τ h
      rw [hχ, restricted_characters_eq_iff] at h
      rw [restricted_characters_eq_iff, hmark J]
      exact h)
  exact ⟨hc, i, fun K => ⟨(hi K).1, (hi K).2.1, (hi K).2.2.2⟩⟩

/-- A comparison retaining the image in a shared acting group and
cocycle bounds for all its scalar characters. -/
def HasScalarCocycleComparison
    {G A : Type} [Group G] [Finite G] [Group A] {p : ℕ} [Fact p.Prime]
    (H : Subgroup G) (φ : G →* A) : Prop :=
  ∃ (D : Type) (_ : Group D) (_ : Finite D) (ψ : D →* A),
    Nat.card D = H.index ∧
      ∃ e : {K : Subgroup G // H ≤ K} ↪ Subgroup D,
        ∀ K, Nat.card (e K) = H.relIndex K.val ∧
          (e K).map ψ = K.val.map φ ∧
          ∀ τ : A →* ZMod p ≃ₗ[ZMod p] ZMod p,
            Nat.card (RelativeCocycles (H.subgroupOf K.val) ((τ.comp φ).comp K.val.subtype)) ≤
              Nat.card (RelativeCocycles (⊥ : Subgroup (e K)) ((τ.comp ψ).comp (e K).subtype))

/-- The acting map of a comparison kills the bottom: its image must
match the subgroup of order one assigned to the bottom. -/
theorem HasScalarCocycleComparison.bottom_le_ker
    {G A : Type} [Group G] [Finite G] [Group A] {p : ℕ} [Fact p.Prime]
    {H : Subgroup G} {φ : G →* A} (hm : HasScalarCocycleComparison (p := p) H φ) :
    H ≤ φ.ker := by
  obtain ⟨D, _, _, ψ, _, e, he⟩ := hm
  let K : {K : Subgroup G // H ≤ K} := ⟨H, le_rfl⟩
  have hc : Nat.card (e K) = 1 := (he K).1.trans (Subgroup.relIndex_eq_one.mpr le_rfl)
  have hh := (he K).2.1
  rw [Subgroup.card_eq_one.mp hc, Subgroup.map_bot] at hh
  intro x hx
  exact Subgroup.mem_bot.mp (hh.symm ▸ (show φ x ∈ H.map φ from ⟨x, hx, rfl⟩))

/-- The quotient by a normal bottom realizes the initial comparison
whenever the acting map kills that bottom. -/
theorem scalar_cocycle_comparison_of_normal
    {G A : Type} [Group G] [Finite G] [Group A] {p : ℕ} [Fact p.Prime]
    (H : Subgroup G) [H.Normal] (φ : G →* A) (hφ : H ≤ φ.ker) :
    HasScalarCocycleComparison (p := p) H φ := by
  let q := QuotientGroup.mk' H
  let ψ := QuotientGroup.lift H φ hφ
  let e : {K : Subgroup G // H ≤ K} ↪ Subgroup (G ⧸ H) :=
    ⟨fun K => K.val.map q, by
      intro K L h
      have hh := congrArg (Subgroup.comap q) h
      apply Subtype.ext
      simpa only [q, QuotientGroup.comap_map_mk', sup_eq_right.mpr K.property,
        sup_eq_right.mpr L.property] using hh⟩
  refine ⟨G ⧸ H, inferInstance, inferInstance, ψ, rfl, e, ?_⟩
  intro K
  refine ⟨?_, ?_, ?_⟩
  · change Nat.card (K.val.map q) = _
    rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
  · change (K.val.map q).map ψ = _
    rw [Subgroup.map_map]
    rfl
  · intro τ
    exact (relative_cocycles_card_eq_of_normal_bottom H K.val (τ.comp ψ)).le

/-- A kernel lying in the bottom can be removed without changing any
of the cocycle bounds or acting images. -/
theorem scalar_cocycle_comparison_of_contained_kernel
    {G A : Type} [Group G] [Finite G] [Group A] {p : ℕ} [Fact p.Prime]
    (H N : Subgroup G) [N.Normal] (hN : N ≤ H) (φ : (G ⧸ N) →* A)
    (hm : HasScalarCocycleComparison (p := p) (H.map (QuotientGroup.mk' N)) φ) :
    HasScalarCocycleComparison (p := p) H (φ.comp (QuotientGroup.mk' N)) := by
  let q := QuotientGroup.mk' N
  let B := H.map q
  obtain ⟨D, _, _, ψ, hD, e, he⟩ := hm
  let k : {K : Subgroup G // H ≤ K} ↪ {J : Subgroup (G ⧸ N) // B ≤ J} :=
    ⟨fun K => ⟨K.val.map q, Subgroup.map_mono K.property⟩, by
      intro K L h
      have hh := congrArg (fun J : {J : Subgroup (G ⧸ N) // B ≤ J} => J.val.comap q) h
      change Subgroup.comap q (K.val.map q) = Subgroup.comap q (L.val.map q) at hh
      apply Subtype.ext
      simpa only [q, QuotientGroup.comap_map_mk', sup_eq_right.mpr (hN.trans K.property),
        sup_eq_right.mpr (hN.trans L.property)] using hh⟩
  have hk : q.ker ≤ H := by rw [show q.ker = N from QuotientGroup.ker_mk' N]; exact hN
  refine ⟨D, inferInstance, inferInstance, ψ, hD.trans (H.index_map_eq (QuotientGroup.mk'_surjective N) hk),
    k.trans e, ?_⟩
  intro K
  refine ⟨(he (k K)).1.trans ?_, (he (k K)).2.1.trans (Subgroup.map_map _ _ _), ?_⟩
  · change B.relIndex (K.val.map q) = _
    rw [Subgroup.relIndex_map_map, sup_eq_left.mpr hk, sup_eq_left.mpr (hk.trans K.property)]
  · intro τ
    let J := (k K).val
    let f : K.val →* J := q.subgroupMap K.val
    have hker : f.ker ≤ H.subgroupOf K.val := fun x hx =>
      hk (show q x.val = 1 from congrArg Subtype.val (show f x = 1 from hx))
    have hmap : (H.subgroupOf K.val).map f = B.subgroupOf J := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.val, hx, rfl⟩
      · rintro ⟨x, hx, heq⟩
        exact ⟨⟨x, K.property hx⟩, hx, Subtype.ext heq⟩
    have hh := relative_cocycles_card_eq_of_surjective_of_kernel_le (H.subgroupOf K.val)
      f (q.subgroupMap_surjective K.val) hker ((τ.comp φ).comp J.subtype)
    rw [hmap] at hh
    exact hh.le.trans ((he (k K)).2.2 τ)

/-- An avoided prime layer with character coming from the shared acting
group lifts a simultaneous comparison. -/
theorem scalar_cocycle_comparison_lift_prime_layer
    {G A : Type} [Group G] [Finite G] [Group A] {p : ℕ} [Fact p.Prime]
    (H N : Subgroup G) [N.Normal] (hN : Nat.card N = p)
    (φ : (G ⧸ N) →* A) (χ : A →* ZMod p ≃ₗ[ZMod p] ZMod p)
    (hχ : linearizeZModAction p (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN)) =
      χ.comp φ)
    (hm : HasScalarCocycleComparison (p := p) (H.map (QuotientGroup.mk' N)) φ) :
    HasScalarCocycleComparison (p := p) H (φ.comp (QuotientGroup.mk' N)) := by
  by_cases h : N ≤ H
  · exact scalar_cocycle_comparison_of_contained_kernel H N h φ hm
  obtain ⟨D, _, _, ψ, hD, e, he⟩ := hm
  obtain ⟨hE, i, hi⟩ := lift_prime_embedding_of_cocycle_comparison H N hN h φ ψ χ hχ hD e
    (fun J => (he J).1) (fun J => (he J).2.1) (fun J => (he J).2.2)
  let E := Multiplicative (ZMod p) ⋊[linearActionMulAut (χ.comp ψ)] D
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  exact ⟨E, inferInstance, inferInstance, ψ.comp SemidirectProduct.rightHom, hE, i, hi⟩

/-- When the projected bottom acts nontrivially, none of the
characters of the comparison can gain a new source kernel parameter.
If each avoiding fiber has at most one subgroup, a central line
therefore preserves all the existing cocycle bounds. -/
theorem scalar_cocycle_comparison_lift_active_unit_fibers
    {G A : Type} [Group G] [Finite G] [Group A] {p : ℕ} [Fact p.Prime]
    (H N : Subgroup G) [N.Normal] (hN : Nat.card N = p)
    (φ : (G ⧸ N) →* A)
    (hm : HasScalarCocycleComparison (p := p) (H.map (QuotientGroup.mk' N)) φ)
    (hactive :
      let ρ := linearizeZModAction p (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN))
      ∃ b ∈ H.map (QuotientGroup.mk' N), ρ b ≠ 1)
    (hfib : ∀ J : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J},
      Nat.card {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J.val ∧ ¬ N ≤ K} ≤ 1) :
    HasScalarCocycleComparison (p := p) H (φ.comp (QuotientGroup.mk' N)) := by
  by_cases h : N ≤ H
  · exact scalar_cocycle_comparison_of_contained_kernel H N h φ hm
  have hkill := hm.bottom_le_ker
  obtain ⟨D, _, _, ψ, hD, e, he⟩ := hm
  let σ : D →* ZMod p ≃ₗ[ZMod p] ZMod p := 1
  have hbound (J) : Nat.card {K : Subgroup G //
      H ≤ K ∧ K.map (QuotientGroup.mk' N) = J.val ∧ ¬ N ≤ K} ≤
      Nat.card (RelativeCocycles (⊥ : Subgroup (e J)) (σ.comp (e J).subtype)) := by
    refine (hfib J).trans ?_
    apply Nat.one_le_iff_ne_zero.mpr
    apply ne_of_gt
    apply Finite.card_pos_iff.mpr
    exact ⟨⟨fun _ => 0, fun _ _ => by simp, fun _ _ => rfl⟩⟩
  obtain ⟨hE, i, hi⟩ := lift_prime_embedding_of_cocycle_bounds H N hN h φ ψ σ hD e
    (fun J => (he J).1) (fun J => (he J).2.1) (fun J => (he J).2.2) hbound (by
      intro J τ hτ
      obtain ⟨x, hx, hρ⟩ := hactive
      have hh := DFunLike.congr_fun hτ (⟨x, J.property hx⟩ : J.val)
      change _ = τ (φ x) at hh
      rw [show φ x = 1 from hkill hx, map_one] at hh
      exact (hρ hh).elim)
  let E := Multiplicative (ZMod p) ⋊[linearActionMulAut σ] D
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  exact ⟨E, inferInstance, inferInstance, ψ.comp SemidirectProduct.rightHom, hE, i,
    fun K => ⟨(hi K).1, (hi K).2.1, (hi K).2.2.2⟩⟩

/-- A nontrivially acting layer with repeated primes lifts the
simultaneous comparison if the quotient model realizes the full
prime-part homomorphism count on each matched subgroup. -/
theorem scalar_cocycle_comparison_lift_active_of_prime_rank
    {G D A : Type} [Group G] [Finite G] [Group D] [Finite D] [Group A]
    {p : ℕ} [Fact p.Prime] (H N : Subgroup G) [N.Normal]
    (hN : Nat.card N = p) (havoid : ¬ N ≤ H)
    (φ : (G ⧸ N) →* A) (ψ : D →* A) (hφ : H.map (QuotientGroup.mk' N) ≤ φ.ker)
    (hactive :
      let ρ := linearizeZModAction p (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN))
      ∃ b ∈ H.map (QuotientGroup.mk' N), ρ b ≠ 1)
    (hD : Nat.card D = (H.map (QuotientGroup.mk' N)).index)
    (e : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J} ↪ Subgroup D)
    (he : ∀ J, Nat.card (e J) = (H.map (QuotientGroup.mk' N)).relIndex J.val)
    (hmark : ∀ J, (e J).map ψ = J.val.map φ)
    (hcap : ∀ J (τ : A →* ZMod p ≃ₗ[ZMod p] ZMod p),
      Nat.card (RelativeCocycles ((H.map (QuotientGroup.mk' N)).subgroupOf J.val)
        ((τ.comp φ).comp J.val.subtype)) ≤
        Nat.card (RelativeCocycles (⊥ : Subgroup (e J)) ((τ.comp ψ).comp (e J).subtype)))
    (hrank : ∀ J, p ^ ((H.map (QuotientGroup.mk' N)).relIndex J.val).factorization p ≤
      Nat.card (e J →* Multiplicative (ZMod p))) :
    HasScalarCocycleComparison (p := p) H (φ.comp (QuotientGroup.mk' N)) := by
  let σ : D →* ZMod p ≃ₗ[ZMod p] ZMod p := 1
  have hfib (J) : Nat.card {K : Subgroup G //
      H ≤ K ∧ K.map (QuotientGroup.mk' N) = J.val ∧ ¬ N ≤ K} ≤
      Nat.card (RelativeCocycles (⊥ : Subgroup (e J)) (σ.comp (e J).subtype)) := by
    refine (prime_avoiding_fiber_card_le_prime_part_of_active H N hN J.val J.property hactive).trans ?_
    have hσ : σ.comp (e J).subtype = 1 := rfl
    rw [hσ, Nat.card_congr trivial_scalar_cocycles_equiv_hom]
    exact hrank J
  obtain ⟨hE, i, hi⟩ :=
    lift_prime_embedding_of_cocycle_bounds H N hN havoid φ ψ σ hD e he hmark hcap hfib (by
      intro J τ hτ
      obtain ⟨x, hx, hρ⟩ := hactive
      have hh := DFunLike.congr_fun hτ (⟨x, J.property hx⟩ : J.val)
      change _ = τ (φ x) at hh
      rw [show φ x = 1 from hφ hx, map_one] at hh
      exact (hρ hh).elim)
  let E := Multiplicative (ZMod p) ⋊[linearActionMulAut σ] D
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  exact ⟨E, inferInstance, inferInstance, ψ.comp SemidirectProduct.rightHom, hE, i,
    fun K => ⟨(hi K).1, (hi K).2.1, (hi K).2.2.2⟩⟩

/-- An elementary direct factor realizes the prime-rank capacity
needed to interleave a nontrivially acting layer with later layers. -/
theorem scalar_cocycle_comparison_lift_active_elementary_factor
    {G V T A : Type} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    [Group T] [Finite T] [Group A] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (H N : Subgroup G) [N.Normal] (hN : Nat.card N = p) (havoid : ¬ N ≤ H)
    (φ : (G ⧸ N) →* A) (ψ : Multiplicative V × T →* A)
    (hφ : H.map (QuotientGroup.mk' N) ≤ φ.ker) (hc : p.Coprime (Nat.card T))
    (hactive :
      let ρ := linearizeZModAction p (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN))
      ∃ b ∈ H.map (QuotientGroup.mk' N), ρ b ≠ 1)
    (hD : Nat.card (Multiplicative V × T) = (H.map (QuotientGroup.mk' N)).index)
    (e : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J} ↪
      Subgroup (Multiplicative V × T))
    (he : ∀ J, Nat.card (e J) = (H.map (QuotientGroup.mk' N)).relIndex J.val)
    (hmark : ∀ J, (e J).map ψ = J.val.map φ)
    (hcap : ∀ J (τ : A →* ZMod p ≃ₗ[ZMod p] ZMod p),
      Nat.card (RelativeCocycles ((H.map (QuotientGroup.mk' N)).subgroupOf J.val)
        ((τ.comp φ).comp J.val.subtype)) ≤
        Nat.card (RelativeCocycles (⊥ : Subgroup (e J)) ((τ.comp ψ).comp (e J).subtype))) :
    HasScalarCocycleComparison (p := p) H (φ.comp (QuotientGroup.mk' N)) :=
  scalar_cocycle_comparison_lift_active_of_prime_rank H N hN havoid φ ψ hφ hactive hD e he hmark hcap
    (fun J => he J ▸ elementary_factor_hom_card_ge hc (e J))

/-- The maps to a common acting group descend at every step. Each prime
layer outside the bottom may use its own character of that group. -/
def HasScalarCocycleComparisonTower {A : Type} [Group A] (p : ℕ) [Fact p.Prime]
    {G : Type} [Group G] [Finite G] : ℕ → Subgroup G → (G →* A) → Prop
  | 0, H, φ => H.Normal ∧ H ≤ φ.ker
  | n + 1, H, φ => ∃ (N : Subgroup G) (_ : N.Normal) (ψ : (G ⧸ N) →* A),
      ψ.comp (QuotientGroup.mk' N) = φ ∧
        (N ≤ H ∨ ∃ (hN : Nat.card N = p) (χ : A →* ZMod p ≃ₗ[ZMod p] ZMod p),
          linearizeZModAction p (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN)) =
            χ.comp ψ) ∧
        HasScalarCocycleComparisonTower p n (H.map (QuotientGroup.mk' N)) ψ

theorem scalar_cocycle_comparison_of_tower {A : Type} [Group A] {p : ℕ} [Fact p.Prime] (n : ℕ)
    {G : Type} [Group G] [Finite G] (H : Subgroup G) (φ : G →* A)
    (ht : HasScalarCocycleComparisonTower p n H φ) : HasScalarCocycleComparison (p := p) H φ := by
  induction n generalizing G with
  | zero =>
    let : H.Normal := ht.1
    exact scalar_cocycle_comparison_of_normal H φ ht.2
  | succ n ih =>
    obtain ⟨N, _, ψ, rfl, hstep, hrest⟩ := ht
    have hm := ih (H.map (QuotientGroup.mk' N)) ψ hrest
    rcases hstep with hN | ⟨hN, χ, hχ⟩
    · exact scalar_cocycle_comparison_of_contained_kernel H N hN ψ hm
    · exact scalar_cocycle_comparison_lift_prime_layer H N hN ψ χ hχ hm

theorem scalar_cocycle_tower_subgroup_comparison {A : Type} [Group A] {p : ℕ} [Fact p.Prime] (n : ℕ)
    {G : Type} [Group G] [Finite G] (H : Subgroup G) (φ : G →* A)
    (ht : HasScalarCocycleComparisonTower p n H φ) :
    ∃ (D : Type) (_ : Group D), Nat.card D = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup D) := by
  obtain ⟨D, _, _, _, hcard, e, _⟩ := scalar_cocycle_comparison_of_tower n H φ ht
  exact ⟨D, inferInstance, hcard, Finite.card_le_of_embedding e⟩


/-- Prime-field scalar characters kill subgroups of order equal to the
field characteristic. -/
theorem prime_subgroup_le_scalar_ker
    {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (N : Subgroup G)
    (hN : Nat.card N = p) (φ : G →* ZMod p ≃ₗ[ZMod p] ZMod p) :
    N ≤ φ.ker := by
  let θ := φ.comp N.subtype
  have hp : p.Prime := Fact.out
  have hd : Nat.card θ.range ∣ p := by
    calc
      _ ∣ Nat.card N := by rw [← Subgroup.index_ker]; exact θ.ker.index_dvd_card
      _ ∣ p := hN.dvd
  have hcard : Nat.card θ.range = 1 := by
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · exact h
    · have hdiv := prime_scalar_image_dvd_units θ
      rw [h] at hdiv
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdiv
      exact (not_le_of_gt (Nat.sub_lt hp.pos Nat.one_pos) hle).elim
  have hs := (Nat.card_eq_one_iff_unique.mp hcard).1
  intro x hx
  exact congrArg Subtype.val (hs.elim (θ.rangeRestrict ⟨x, hx⟩) 1)

/-- A prime tower whose successive projected bottoms act trivially on
each avoided kernel. The characters may differ at every layer. -/
def HasBottomTrivialPrimeTower (p : ℕ) [Fact p.Prime]
    {G : Type} [Group G] [Finite G] : ℕ → Subgroup G → Prop
  | 0, H => H.Normal
  | n + 1, H => ∃ (N : Subgroup G) (_ : N.Normal),
      (N ≤ H ∨ ∃ hN : Nat.card N = p, H.map (QuotientGroup.mk' N) ≤
        (linearizeZModAction p (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN))).ker) ∧
        HasBottomTrivialPrimeTower p n (H.map (QuotientGroup.mk' N))

/-- A tower can mix layers whose bottom acts trivially with
nontrivially acting layers whose avoiding fibers contain at most one subgroup. -/
def HasMixedScalarPrimeTower (p : ℕ) [Fact p.Prime]
    {G : Type} [Group G] [Finite G] : ℕ → Subgroup G → Prop
  | 0, H => H.Normal
  | n + 1, H => ∃ (N : Subgroup G) (_ : N.Normal),
      (N ≤ H ∨ ∃ hN : Nat.card N = p,
        let q := QuotientGroup.mk' N
        let B := H.map q
        let ρ := linearizeZModAction p (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN))
        B ≤ ρ.ker ∨ (∃ b ∈ B, ρ b ≠ 1) ∧
          (∀ J : {J : Subgroup (G ⧸ N) // B ≤ J},
            Nat.card {K : Subgroup G // H ≤ K ∧ K.map q = J.val ∧ ¬ N ≤ K} ≤ 1)) ∧
        HasMixedScalarPrimeTower p n (H.map (QuotientGroup.mk' N))

theorem mixed_scalar_prime_tower_of_bottom_trivial
    {p : ℕ} [Fact p.Prime] (n : ℕ) {G : Type} [Group G] [Finite G] (H : Subgroup G)
    (ht : HasBottomTrivialPrimeTower p n H) : HasMixedScalarPrimeTower p n H := by
  induction n generalizing G with
  | zero => exact ht
  | succ n ih =>
    obtain ⟨N, _, hstep, hrest⟩ := ht
    refine ⟨N, inferInstance, ?_, ih _ hrest⟩
    rcases hstep with hN | ⟨hN, hρ⟩
    · exact Or.inl hN
    · exact Or.inr ⟨hN, Or.inl hρ⟩

/-- The terminal quotient supplies a common acting group automatically.
Every scalar character killing the bottom descends to it, and every
layer of the tower preserves the resulting simultaneous comparison. -/
theorem scalar_cocycle_comparison_of_mixed_prime_tower
    {p : ℕ} [Fact p.Prime] (n : ℕ) {G : Type} [Group G] [Finite G] (H : Subgroup G)
    (ht : HasMixedScalarPrimeTower p n H) :
    ∃ (A : Type) (_ : Group A) (φ : G →* A), HasScalarCocycleComparison (p := p) H φ ∧
      ∀ ρ : G →* ZMod p ≃ₗ[ZMod p] ZMod p, H ≤ ρ.ker →
        ∃ χ : A →* ZMod p ≃ₗ[ZMod p] ZMod p, ρ = χ.comp φ := by
  induction n generalizing G with
  | zero =>
    let : H.Normal := ht
    let q := QuotientGroup.mk' H
    exact ⟨G ⧸ H, inferInstance, q, scalar_cocycle_comparison_of_normal H q
      (QuotientGroup.ker_mk' H).ge, fun ρ hρ => ⟨QuotientGroup.lift H ρ hρ, rfl⟩⟩
  | succ n ih =>
    obtain ⟨N, _, hstep, hrest⟩ := ht
    let q := QuotientGroup.mk' N
    let B := H.map q
    obtain ⟨A, _, ψ, hm, huniv⟩ := ih B hrest
    refine ⟨A, inferInstance, ψ.comp q, ?_, ?_⟩
    · rcases hstep with hN | ⟨hN, hρ | ⟨ha, hfib⟩⟩
      · exact scalar_cocycle_comparison_of_contained_kernel H N hN ψ hm
      · obtain ⟨χ, hχ⟩ := huniv _ hρ
        exact scalar_cocycle_comparison_lift_prime_layer H N hN ψ χ hχ hm
      · exact scalar_cocycle_comparison_lift_active_unit_fibers H N hN ψ hm ha hfib
    · intro ρ hρ
      have hker : N ≤ ρ.ker := by
        rcases hstep with hN | ⟨hN, _⟩
        · exact hN.trans hρ
        · exact prime_subgroup_le_scalar_ker N hN ρ
      let τ := QuotientGroup.lift N ρ hker
      have hτ : B ≤ τ.ker := by
        rintro _ ⟨x, hx, rfl⟩
        exact hρ hx
      obtain ⟨χ, hχ⟩ := huniv τ hτ
      refine ⟨χ, ?_⟩
      change ρ = (χ.comp ψ).comp q
      rw [← hχ]
      rfl

/-- The terminal quotient supplies a common acting group automatically.
Every scalar character killing the bottom descends to it, and every
layer of the tower preserves the resulting simultaneous comparison. -/
theorem scalar_cocycle_comparison_of_bottom_trivial_tower
    {p : ℕ} [Fact p.Prime] (n : ℕ) {G : Type} [Group G] [Finite G] (H : Subgroup G)
    (ht : HasBottomTrivialPrimeTower p n H) :
    ∃ (A : Type) (_ : Group A) (φ : G →* A), HasScalarCocycleComparison (p := p) H φ ∧
      ∀ ρ : G →* ZMod p ≃ₗ[ZMod p] ZMod p, H ≤ ρ.ker →
        ∃ χ : A →* ZMod p ≃ₗ[ZMod p] ZMod p, ρ = χ.comp φ :=
  scalar_cocycle_comparison_of_mixed_prime_tower n H (mixed_scalar_prime_tower_of_bottom_trivial n H ht)

theorem mixed_scalar_prime_tower_subgroup_comparison
    {p : ℕ} [Fact p.Prime] (n : ℕ) {G : Type} [Group G] [Finite G] (H : Subgroup G)
    (ht : HasMixedScalarPrimeTower p n H) :
    ∃ (D : Type) (_ : Group D), Nat.card D = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup D) := by
  obtain ⟨_, _, _, ⟨D, _, _, _, hcard, e, _⟩, _⟩ := scalar_cocycle_comparison_of_mixed_prime_tower n H ht
  exact ⟨D, inferInstance, hcard, Finite.card_le_of_embedding e⟩

theorem bottom_trivial_prime_tower_subgroup_comparison
    {p : ℕ} [Fact p.Prime] (n : ℕ) {G : Type} [Group G] [Finite G] (H : Subgroup G)
    (ht : HasBottomTrivialPrimeTower p n H) :
    ∃ (D : Type) (_ : Group D), Nat.card D = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup D) :=
  mixed_scalar_prime_tower_subgroup_comparison n H (mixed_scalar_prime_tower_of_bottom_trivial n H ht)


/-- For a minimally transitive interval, a scalar image of squarefree
order is trivial on the bottom. A nontrivial image of the bottom would
admit a proper complement, whose preimage would act transitively. -/
theorem minimally_transitive_bottom_le_squarefree_scalar_ker
    {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (H : Subgroup G)
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ t ∈ P, ∃ h ∈ H, t * h = g) → P = ⊤)
    (ρ : G →* ZMod p ≃ₗ[ZMod p] ZMod p) (hs : Squarefree (Nat.card ρ.range)) :
    H ≤ ρ.ker := by
  let f := ρ.rangeRestrict
  let : IsCyclic ρ.range := prime_scalar_image_isCyclic ρ
  let : CommGroup ρ.range := IsCyclic.commGroup
  let B := H.map f
  have hc : (Nat.card B).Coprime B.index := by
    have hh : Squarefree (B.index * Nat.card B) := B.index_mul_card.symm ▸ hs
    exact (Nat.coprime_of_squarefree_mul hh).symm
  obtain ⟨P, hP⟩ := Subgroup.exists_right_complement'_of_coprime hc
  have htop : P = ⊤ := by
    apply minimally_transitive_map_of_surjective H f ρ.rangeRestrict_surjective hmin
    intro x
    have hx : x ∈ P ⊔ B := by rw [sup_comm, hP.sup_eq_top]; exact Subgroup.mem_top x
    exact Subgroup.mem_sup_of_normal_left.mp hx
  have hb : B = ⊥ := disjoint_top.mp (htop ▸ hP.disjoint)
  intro x hx
  have hv : f x ∈ B := ⟨x, hx, rfl⟩
  rw [hb] at hv
  exact congrArg Subtype.val (Subgroup.mem_bot.mp hv)

/-- A sequence of contained-kernel or prime-order quotients with a
normal terminal bottom. No action hypothesis is imposed. -/
def HasPrimeTowerToNormal (p : ℕ) {G : Type} [Group G] : ℕ → Subgroup G → Prop
  | 0, H => H.Normal
  | n + 1, H => ∃ (N : Subgroup G) (_ : N.Normal), (N ≤ H ∨ Nat.card N = p) ∧
      HasPrimeTowerToNormal p n (H.map (QuotientGroup.mk' N))

/-- If the field's unit order is squarefree, minimal transitivity
supplies all the bottom-triviality hypotheses throughout the tower. -/
theorem bottom_trivial_prime_tower_of_minimally_transitive
    {p : ℕ} [Fact p.Prime] (hs : Squarefree (p - 1)) (n : ℕ)
    {G : Type} [Group G] [Finite G] (H : Subgroup G)
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ t ∈ P, ∃ h ∈ H, t * h = g) → P = ⊤)
    (ht : HasPrimeTowerToNormal p n H) : HasBottomTrivialPrimeTower p n H := by
  induction n generalizing G with
  | zero => exact ht
  | succ n ih =>
    obtain ⟨N, _, hstep, hrest⟩ := ht
    let q := QuotientGroup.mk' N
    let B := H.map q
    have hminB := minimally_transitive_map_of_surjective H q (QuotientGroup.mk'_surjective N) hmin
    refine ⟨N, inferInstance, ?_, ih B hminB hrest⟩
    rcases hstep with hN | hN
    · exact Or.inl hN
    · let ρ := linearizeZModAction p
        (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN))
      exact Or.inr ⟨hN, minimally_transitive_bottom_le_squarefree_scalar_ker B hminB ρ
        (hs.squarefree_of_dvd (prime_scalar_image_dvd_units ρ))⟩

theorem minimally_transitive_prime_tower_subgroup_comparison
    {p : ℕ} [Fact p.Prime] (hs : Squarefree (p - 1)) (n : ℕ)
    {G : Type} [Group G] [Finite G] (H : Subgroup G)
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ t ∈ P, ∃ h ∈ H, t * h = g) → P = ⊤)
    (ht : HasPrimeTowerToNormal p n H) :
    ∃ (D : Type) (_ : Group D), Nat.card D = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup D) :=
  bottom_trivial_prime_tower_subgroup_comparison n H
    (bottom_trivial_prime_tower_of_minimally_transitive hs n H hmin ht)


/-- In a minimally transitive solvable interval, only primes dividing
the relative index can occur in the scalar image. Thus squarefreeness
of the scalar image can be checked using just those primes. -/
theorem squarefree_scalar_image_of_index
    {G : Type} [Group G] [Finite G] [Group.IsSolvable G] {p : ℕ} [Fact p.Prime]
    (H : Subgroup G)
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ t ∈ P, ∃ h ∈ H, t * h = g) → P = ⊤)
    (hindex : ∀ r : ℕ, r.Prime → r ∣ H.index → ¬ r * r ∣ p - 1)
    (ρ : G →* ZMod p ≃ₗ[ZMod p] ZMod p) :
    Squarefree (Nat.card ρ.range) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro r hr hd
  have hrG : r ∣ Nat.card G :=
    ((dvd_mul_right r r).trans hd).trans (Subgroup.index_ker ρ ▸ ρ.ker.index_dvd_card)
  exact hindex r hr (prime_dvd_index_of_minimally_transitive_solvable H hmin hr hrG)
    (hd.trans (prime_scalar_image_dvd_units ρ))

/-- The same-prime comparison of solvable minimally transitive towers
only needs squarefreeness at primes that divide the interval index. -/
theorem bottom_trivial_prime_tower_of_solvable_index
    {p : ℕ} [Fact p.Prime] (n : ℕ)
    {G : Type} [Group G] [Finite G] [Group.IsSolvable G] (H : Subgroup G)
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ t ∈ P, ∃ h ∈ H, t * h = g) → P = ⊤)
    (hindex : ∀ r : ℕ, r.Prime → r ∣ H.index → ¬ r * r ∣ p - 1)
    (ht : HasPrimeTowerToNormal p n H) : HasBottomTrivialPrimeTower p n H := by
  induction n generalizing G with
  | zero => exact ht
  | succ n ih =>
    obtain ⟨N, _, hstep, hrest⟩ := ht
    let q := QuotientGroup.mk' N
    let B := H.map q
    have hq := QuotientGroup.mk'_surjective N
    have hminB := minimally_transitive_map_of_surjective H q hq hmin
    have hindexB (r : ℕ) (hr : r.Prime) (hd : r ∣ B.index) : ¬ r * r ∣ p - 1 :=
      hindex r hr (hd.trans (H.index_map_dvd hq))
    refine ⟨N, inferInstance, ?_, ih B hminB hindexB hrest⟩
    rcases hstep with hN | hN
    · exact Or.inl hN
    · let ρ := linearizeZModAction p
        (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN))
      exact Or.inr ⟨hN, minimally_transitive_bottom_le_squarefree_scalar_ker B hminB ρ
        (squarefree_scalar_image_of_index B hminB hindexB ρ)⟩

/-- At index p^a q^b the preceding criterion depends only on whether
q squared divides p minus one. The field characteristic cannot divide
its own unit order. -/
theorem solvable_two_prime_tower_subgroup_comparison
    {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (hs : ¬ q * q ∣ p - 1) (n : ℕ)
    {G : Type} [Group G] [Finite G] [Group.IsSolvable G] (H : Subgroup G)
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ t ∈ P, ∃ h ∈ H, t * h = g) → P = ⊤)
    {a b : ℕ} (hindex : H.index = p ^ a * q ^ b) (ht : HasPrimeTowerToNormal p n H) :
    ∃ (D : Type) (_ : Group D), Nat.card D = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup D) := by
  have hp : p.Prime := Fact.out
  apply bottom_trivial_prime_tower_subgroup_comparison (p := p) n H
  refine bottom_trivial_prime_tower_of_solvable_index n H hmin ?_ ht
  intro r hr hd
  rw [hindex] at hd
  rcases hr.dvd_mul.mp hd with hd | hd
  · have he := Nat.prime_eq_prime_of_dvd_pow hr hp hd
    subst r
    intro h
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) ((dvd_mul_right p p).trans h)
    exact (not_le_of_gt (Nat.sub_lt hp.pos Nat.one_pos)) hle
  · have he := Nat.prime_eq_prime_of_dvd_pow hr hq hd
    subst r
    exact hs


end LeftToSolve.MO242299
