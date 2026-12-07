import MixedCoprimeMovingRankComparison

open scoped BigOperators
open Module

namespace LeftToSolve.MO242299

/-- Graphs whose domains vary over fixed subspaces give extra choices for each
nonzero fixed subspace. The domain is recovered from the first projection. -/
theorem sum_fixed_projection_graph_counts_le_card_submodules
    {A V : Type*} [AddCommGroup A] [Finite A] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) A] [Module (ZMod p) V]
    [Fintype (Submodule (ZMod p) A)]
    {k l : ℕ} (hd : Module.finrank (ZMod p) A + k + l ≤ Module.finrank (ZMod p) V) :
    (∑ U : Submodule (ZMod p) A, p ^ ((Module.finrank (ZMod p) U + k) * l)) ≤
      Nat.card (Submodule (ZMod p) V) := by
  let F := ZMod p
  let X := Fin k → F
  let Z := Fin l → F
  let C := (A × X) × Z
  let S := Σ U : Submodule F A, (U × X) →ₗ[F] Z
  let inclusion (U : Submodule F A) : (U × X) × Z →ₗ[F] C :=
    (U.subtype.prodMap LinearMap.id).prodMap LinearMap.id
  let g (s : S) : Submodule F C := s.2.graph.map (inclusion s.1)
  have hmem (U : Submodule F A) (f : (U × X) →ₗ[F] Z) (a : A) (x : X) (z : Z) :
      ((a, x), z) ∈ g ⟨U, f⟩ ↔ ∃ ha : a ∈ U, z = f (⟨a, ha⟩, x) := by
    constructor
    · rintro ⟨⟨⟨u, y⟩, w⟩, hw, h⟩
      change ((u.val, y), w) = ((a, x), z) at h
      cases h
      exact ⟨u.property, hw⟩
    · rintro ⟨ha, hf⟩
      exact ⟨((⟨a, ha⟩, x), z), hf, rfl⟩
  have hg : Function.Injective g := by
    rintro ⟨U, f⟩ ⟨T, t⟩ h
    have hu : U = T := by
      ext a
      constructor
      · intro ha
        have hx := (hmem U f a 0 (f (⟨a, ha⟩, 0))).mpr ⟨ha, rfl⟩
        rw [h] at hx
        exact ((hmem T t a 0 _).mp hx).choose
      · intro ha
        have hx := (hmem T t a 0 (t (⟨a, ha⟩, 0))).mpr ⟨ha, rfl⟩
        rw [← h] at hx
        exact ((hmem U f a 0 _).mp hx).choose
    subst T
    congr 1
    apply LinearMap.ext
    rintro ⟨u, x⟩
    have hx := (hmem U f u.val x (f (u, x))).mpr ⟨u.property, rfl⟩
    rw [h] at hx
    obtain ⟨_, he⟩ := (hmem U t u.val x _).mp hx
    exact he
  have hx : Module.finrank F X = k := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hz : Module.finrank F Z = l := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hs (U : Submodule F A) :
      Nat.card ((U × X) →ₗ[F] Z) = p ^ ((Module.finrank F U + k) * l) := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod, Module.finrank_linearMap,
      Module.finrank_prod, hx, hz]
  let (U : Submodule F A) : Finite ((U × X) →ₗ[F] Z) :=
    Finite.of_injective (fun f => (f : U × X → Z)) DFunLike.coe_injective
  have hcard := Nat.card_le_card_of_injective g hg
  rw [Nat.card_sigma] at hcard
  simp only [hs] at hcard
  have hdim : Module.finrank F C ≤ Module.finrank F V := by
    change Module.finrank F ((A × X) × Z) ≤ _
    rwa [Module.finrank_prod, Module.finrank_prod, hx, hz]
  obtain ⟨f, hf⟩ := (finrank_le_iff_exists_linearMap (R := F) (M := C) (M' := V)).mp hdim
  exact hcard.trans (Nat.card_le_card_of_injective (Submodule.map f)
    (Submodule.map_injective_of_injective hf))

open Classical in
/-- Each nonzero fixed subspace adds at least one full graph parameter. -/
theorem card_fixed_submodules_mul_le_of_graph_bound
    {A V : Type*} [AddCommGroup A] [Finite A] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) A] [Module (ZMod p) V]
    {k l w : ℕ} (hA : 0 < Module.finrank (ZMod p) A)
    (hd : Module.finrank (ZMod p) A + k + l ≤ Module.finrank (ZMod p) V)
    (hw : 2 * w ≤ p ^ (k * l) + p ^ ((1 + k) * l)) :
    Nat.card (Submodule (ZMod p) A) * w ≤ Nat.card (Submodule (ZMod p) V) := by
  let F := ZMod p
  let B := Submodule F A
  let : Fintype B := Fintype.ofFinite _
  let N := Nat.card B
  let x := p ^ (k * l)
  let y := p ^ ((1 + k) * l)
  have hxy : x ≤ y := Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (Nat.mul_le_mul_right l (Nat.le_add_left k 1))
  have hbot : (⊥ : B) ≠ ⊤ := by
    intro he
    have hz := congrArg (fun U : B => Module.finrank F U) he
    rw [finrank_bot, finrank_top] at hz
    exact (Nat.ne_of_gt hA) hz.symm
  have hN : 2 ≤ N := by
    let f : Bool → B := fun b => if b then ⊤ else ⊥
    have hf : Function.Injective f := by
      intro a b h
      cases a <;> cases b <;> simp [f, hbot, Ne.symm hbot] at h ⊢
    simpa [N] using Nat.card_le_card_of_injective f hf
  let s := (Finset.univ : Finset B).erase ⊥
  let weight (U : B) := p ^ ((Module.finrank F U + k) * l)
  have hnonzero (U : B) (hU : U ∈ s) : y ≤ weight U := by
    have hpos : 1 ≤ Module.finrank F U := Nat.pos_of_ne_zero (fun he =>
      (Finset.mem_erase.mp hU).1 (Submodule.finrank_eq_zero.mp he))
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hpos _))
  have hs : s.card = N - 1 := by
    simp [s, N, Nat.card_eq_fintype_card, Finset.card_erase_of_mem]
  have hcount : x + (N - 1) * y ≤ ∑ U : B, weight U := by
    have hsum : (∑ U ∈ s, weight U) + x = ∑ U : B, weight U := by
      have hzero : weight ⊥ = x := by
        change p ^ ((Module.finrank F (⊥ : Submodule F A) + k) * l) = _
        rw [finrank_bot, zero_add]
      rw [← hzero]
      exact Finset.sum_erase_add (Finset.univ : Finset B) weight (Finset.mem_univ ⊥)
    rw [← hsum, add_comm x, ← hs, ← Finset.sum_const_nat (fun _ _ => rfl)]
    exact Nat.add_le_add_right (Finset.sum_le_sum hnonzero) _
  have hmul : N * w ≤ x + (N - 1) * y := by
    change 2 * w ≤ x + y at hw
    have hN' : N - 2 + 2 = N := by omega
    have hN'' : N - 2 + 1 = N - 1 := by omega
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc
      2 * (N * w) = N * (2 * w) := by ac_rfl
      _ ≤ N * (x + y) := Nat.mul_le_mul_left _ hw
      _ = (N - 2) * x + (N - 2) * y + 2 * (x + y) := by
        nth_rw 1 [← hN']
        ring
      _ ≤ (N - 2) * y + (N - 2) * y + 2 * (x + y) :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hxy) _) _
      _ = 2 * (x + (N - 1) * y) := by rw [← hN'']; ring
  exact hmul.trans (hcount.trans (sum_fixed_projection_graph_counts_le_card_submodules hd))

private def middleRankWeight (p n c : ℕ) : ℕ :=
  if n = 4 then p ^ 4 + c * p ^ 2 + 1 else if n = 5 then p ^ 5 + p ^ 3 + p ^ 2 + 1
  else p ^ 8 + 6 * p ^ 6 + p ^ 4 + 1

private def middleRankTerm (p n c j : ℕ) : ℕ :=
  if j = 0 then p ^ n else
  if j = n then 1 else
  if j = 1 ∨ j + 1 = n then 0 else
  if n = 5 then p ^ (n - j) else
  if j = 2 then (if n = 4 then c else p ^ 4 + p ^ 2 + 1) * p ^ (n - j)
  else if j = 4 then (2 * p ^ 4) * p ^ 2
  else (2 ^ (j / 2) * p ^ ((n - j) * (j / 2))) * p ^ (n - j)

private theorem sum_middleRankTerm_le {p n c : ℕ} (h₄ : 4 ≤ n) (h₆ : n ≤ 6) :
    (∑ j : Fin (n + 1), middleRankTerm p n c j.val) ≤ middleRankWeight p n c := by
  interval_cases n <;> norm_num [Fin.sum_univ_succ, middleRankTerm, middleRankWeight] <;> ring_nf <;> exact Nat.le_refl _

private theorem card_invariant_rank_five_middle_le_one {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Fintype (⊤ : Subgroup G)]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (ρ : G →* V ≃ₗ[ZMod p] V) {j : ℕ} (_hj : j = 2 ∨ j = 3)
    (hw : Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup G) ρ).ker = 5) :
    let W := (subgroup_average (⊤ : Subgroup G) ρ).ker
    Nat.card {D : Submodule (ZMod p) V //
      D ≤ W ∧ Module.finrank (ZMod p) D = j ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D} ≤ 1 := by
  let F := ZMod p
  let W := (subgroup_average (⊤ : Subgroup G) ρ).ker
  let J := {D : Submodule F V // D ≤ W ∧ Module.finrank F D = j ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D}
  change Nat.card J ≤ 1
  have hw' : Module.finrank F W = 5 := hw
  have hWinv (g : G) (v : V) (hv : v ∈ W) : ρ g v ∈ W := by
    change subgroup_average (⊤ : Subgroup G) ρ (ρ g v) = 0
    rw [← subgroup_average_commutes, show subgroup_average (⊤ : Subgroup G) ρ v = 0 from hv, map_zero]
  have hbot : ∀ g, ∀ v ∈ (⊥ : Submodule F V), ρ g v ∈ (⊥ : Submodule F V) :=
    fun g v hv => by simpa only [Submodule.mem_bot, map_zero] using congrArg (ρ g) hv
  have he (D E : J) : D = E := by
    by_contra hne
    let A := D.val ⊓ E.val
    let B := D.val ⊔ E.val
    have hA (g : G) (v : V) (hv : v ∈ A) : ρ g v ∈ A :=
      ⟨D.property.2.2 g v hv.1, E.property.2.2 g v hv.2⟩
    have hB (g : G) (v : V) (hv : v ∈ B) : ρ g v ∈ B := by
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
      rw [map_add]
      exact Submodule.mem_sup.mpr ⟨_, D.property.2.2 g u hu, _, E.property.2.2 g w hw, rfl⟩
    have hBW : B ≤ W := sup_le D.property.1 E.property.1
    have hlt : Module.finrank F A < j := by
      apply lt_of_le_of_ne ((Submodule.finrank_mono (inf_le_left : A ≤ D.val)).trans_eq D.property.2.1)
      intro he
      have ha := Submodule.eq_of_le_of_finrank_le (inf_le_left : A ≤ D.val)
        (D.property.2.1.trans he.symm).le
      have hb := Submodule.eq_of_le_of_finrank_le (inf_le_right : A ≤ E.val)
        (E.property.2.1.trans he.symm).le
      exact hne (Subtype.ext (ha.symm.trans hb))
    have hg₁ := finrank_invariant_moving_section_ne_one hc hu ρ A D.val inf_le_left
      D.property.1 hA D.property.2.2
    have hg₂ := finrank_invariant_moving_section_ne_one hc hu ρ ⊥ A bot_le
      (inf_le_left.trans D.property.1) hbot hA
    have hg₃ := finrank_invariant_moving_section_ne_one hc hu ρ B W hBW le_rfl hB hWinv
    rw [D.property.2.1] at hg₁
    rw [finrank_bot, Nat.sub_zero] at hg₂
    change j - Module.finrank F A ≠ 1 at hg₁
    change Module.finrank F A ≠ 1 at hg₂
    change Module.finrank F W - Module.finrank F B ≠ 1 at hg₃
    rw [hw'] at hg₃
    have heq := Submodule.finrank_sup_add_finrank_inf_eq D.val E.val
    change Module.finrank F B + Module.finrank F A = _ at heq
    rw [D.property.2.1, E.property.2.1] at heq
    have hle := (Submodule.finrank_mono hBW).trans_eq hw'
    omega
  simpa using Nat.card_le_card_of_injective (fun _ : J => ()) (fun D E _ => he D E)

private theorem rank_two_count_le {p c n : ℕ} (hp : 2 ≤ p) (hn : n = 4 ∨ n = 6)
    (h : c * (p ^ 2 - 1) ≤ p ^ n) :
    c ≤ if n = 4 then p ^ 2 + 1 else p ^ 4 + p ^ 2 + 1 := by
  have hfour : 4 ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
  let a := if n = 4 then p ^ 2 + 1 else p ^ 4 + p ^ 2 + 1
  change c ≤ a
  have he : (a + 1) * p ^ 2 = p ^ n + (a + p ^ 2 - 1) := by
    have h₁ : p ^ 4 = p ^ 2 * p ^ 2 := by rw [show 4 = 2 + 2 by decide, pow_add]
    have h₂ : p ^ 6 = p ^ 4 * p ^ 2 := by rw [show 6 = 4 + 2 by decide, pow_add]
    rcases hn with rfl | rfl <;> dsimp [a]
    · rw [show p ^ 2 + 1 + p ^ 2 - 1 = p ^ 2 + p ^ 2 by omega, h₁]
      ring
    · rw [show p ^ 4 + p ^ 2 + 1 + p ^ 2 - 1 = p ^ 4 + p ^ 2 + p ^ 2 by omega, h₂, h₁]
      ring
  have he' : (a + 1) * (p ^ 2 - 1) + (a + 1) = (a + 1) * p ^ 2 := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p ^ 2)]
  by_contra! hbad
  have hle : (a + 1) * (p ^ 2 - 1) ≤ p ^ n :=
    (Nat.mul_le_mul_right (p ^ 2 - 1) (show a + 1 ≤ c from hbad)).trans h
  omega

private theorem rank_four_count_le {p c : ℕ} (hp : 2 ≤ p)
    (h : c * (p ^ 4 - p ^ 2) ^ 2 ≤ p ^ 12) : c ≤ 2 * p ^ 4 := by
  let x := p ^ 2
  let y := p ^ 4 - p ^ 2
  have hx : 4 ≤ x := Nat.pow_le_pow_left hp 2
  have hx₂ : p ^ 4 = x ^ 2 := by rw [← pow_mul]
  have hxy : 3 * p ^ 4 ≤ 4 * y := by
    have hmul := Nat.mul_le_mul_right x hx
    rw [← pow_two, ← hx₂] at hmul
    change 3 * p ^ 4 ≤ 4 * (p ^ 4 - x)
    omega
  have hs := Nat.pow_le_pow_left hxy 2
  rw [mul_pow, mul_pow, ← pow_mul] at hs
  have hy : p ^ 8 ≤ 2 * y ^ 2 := by
    change 9 * p ^ 8 ≤ 16 * y ^ 2 at hs
    omega
  have hmul := (Nat.mul_le_mul_left c hy).trans_eq (by ac_rfl : c * (2 * y ^ 2) = 2 * (c * y ^ 2))
  have hprod := hmul.trans (Nat.mul_le_mul_left 2 h)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < p) 8)
  rwa [mul_assoc, ← pow_add]

open Classical in
set_option maxHeartbeats 1500000 in
private theorem sum_middle_moving_weights_le {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Fintype (⊤ : Subgroup G)]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (ρ : G →* V ≃ₗ[ZMod p] V) {n c : ℕ} (h₄ : 4 ≤ n) (h₆ : n ≤ 6)
    (hw : Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup G) ρ).ker = n)
    (hcap : n = 4 →
      Nat.card {D : Submodule (ZMod p) V //
        D ≤ (subgroup_average (⊤ : Subgroup G) ρ).ker ∧ Module.finrank (ZMod p) D = 2 ∧
        ∀ g, ∀ v ∈ D, ρ g v ∈ D} ≤ c)
    [Fintype {D : Submodule (ZMod p) V //
      D ≤ (subgroup_average (⊤ : Subgroup G) ρ).ker ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D}] :
    let W := (subgroup_average (⊤ : Subgroup G) ρ).ker
    (∑ D : {D : Submodule (ZMod p) V // D ≤ W ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D},
      p ^ (n - Module.finrank (ZMod p) D.val)) ≤ middleRankWeight p n c := by
  let F := ZMod p
  let W := (subgroup_average (⊤ : Subgroup G) ρ).ker
  let I := {D : Submodule F V // D ≤ W ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D}
  let J (j : ℕ) := {D : Submodule F V // D ≤ W ∧ Module.finrank F D = j ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D}
  let r (D : I) : Fin (n + 1) := ⟨Module.finrank F D.val,
    Nat.lt_succ_of_le ((Submodule.finrank_mono D.property.1).trans_eq hw)⟩
  let S (i : Fin (n + 1)) := {D : I // r D = i}
  let (i : Fin (n + 1)) : Fintype (S i) := Fintype.ofFinite _
  let e (i : Fin (n + 1)) : S i ≃ J i.val :=
    { toFun := fun D => ⟨D.val.val, D.val.property.1,
        congrArg Fin.val D.property, D.val.property.2⟩
      invFun := fun D => ⟨⟨D.val, D.property.1, D.property.2.2⟩, Fin.ext D.property.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum : (∑ D : I, p ^ (n - Module.finrank F D.val)) =
      ∑ i : Fin (n + 1), Nat.card (J i.val) * p ^ (n - i.val) := by
    rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv r) (fun D : I => p ^ (n - Module.finrank F D.val)),
      Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    have heq (D : S i) : Module.finrank F D.val.val = i.val := congrArg Fin.val D.property
    change (∑ D : S i, p ^ (n - Module.finrank F D.val.val)) = _
    simp only [heq, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      ← Nat.card_eq_fintype_card, Nat.cast_id, Nat.card_congr (e i)]
  have hp := (Fact.out : p.Prime).two_le
  have hWinv (g : G) (v : V) (hv : v ∈ W) : ρ g v ∈ W := by
    change subgroup_average (⊤ : Subgroup G) ρ (ρ g v) = 0
    rw [← subgroup_average_commutes, show subgroup_average (⊤ : Subgroup G) ρ v = 0 from hv, map_zero]
  have hbot : ∀ g, ∀ v ∈ (⊥ : Submodule F V), ρ g v ∈ (⊥ : Submodule F V) :=
    fun g v hv => by simpa only [Submodule.mem_bot, map_zero] using congrArg (ρ g) hv
  have hterm (i : Fin (n + 1)) :
      Nat.card (J i.val) * p ^ (n - i.val) ≤ middleRankTerm p n c i.val := by
    let j := i.val
    have hj : j ≤ n := Nat.le_of_lt_succ i.isLt
    change Nat.card (J j) * p ^ (n - j) ≤ middleRankTerm p n c j
    by_cases hj₀ : j = 0
    · have hcard : Nat.card (J j) ≤ 1 := by
        simpa using Nat.card_le_card_of_injective (fun _ : J j => ()) (fun D E _ =>
          Subtype.ext ((Submodule.finrank_eq_zero.mp (D.property.2.1.trans hj₀)).trans
            (Submodule.finrank_eq_zero.mp (E.property.2.1.trans hj₀)).symm))
      simpa [middleRankTerm, hj₀] using Nat.mul_le_mul_right (p ^ n) hcard
    by_cases hjn : j = n
    · have he (D : J j) : D.val = W :=
        Submodule.eq_of_le_of_finrank_le D.property.1 (hw.trans (hjn.symm.trans D.property.2.1.symm)).le
      have hcard : Nat.card (J j) ≤ 1 := by
        simpa using Nat.card_le_card_of_injective (fun _ : J j => ()) (fun D E _ =>
          Subtype.ext ((he D).trans (he E).symm))
      simpa [middleRankTerm, hj₀, hjn, show n ≠ 0 by omega] using hcard
    rw [middleRankTerm, if_neg hj₀, if_neg hjn]
    by_cases hgap : j = 1 ∨ j + 1 = n
    · let he : IsEmpty (J j) := ⟨fun D => by
        rcases hgap with h | h
        · have hh := finrank_invariant_moving_section_ne_one hc hu ρ ⊥ D.val bot_le
            D.property.1 hbot D.property.2.2
          exact hh (by rw [finrank_bot, Nat.sub_zero, D.property.2.1, h])
        · have hh := finrank_invariant_moving_section_ne_one hc hu ρ D.val W D.property.1
            le_rfl D.property.2.2 hWinv
          exact hh (by rw [hw, D.property.2.1]; omega)⟩
      rw [Finite.card_eq_zero_iff.mpr he, zero_mul, if_pos hgap]
    rw [if_neg hgap]
    by_cases h₅ : n = 5
    · rw [if_pos h₅]
      have hcard : Nat.card (J j) ≤ 1 :=
        card_invariant_rank_five_middle_le_one hc hu ρ (by omega) (hw.trans h₅)
      simpa only [one_mul] using Nat.mul_le_mul_right (p ^ (n - j)) hcard
    rw [if_neg h₅]
    have hn : n = 4 ∨ n = 6 := by omega
    by_cases hj₂ : j = 2
    · rw [if_pos hj₂]
      have hh := card_invariant_moving_rank_tuple_bound hc hu ρ (j := j) hw
      change Nat.card (J j) * (p ^ j - p ^ (j - 2)) ^ (j / 2) ≤ p ^ (n * (j / 2)) at hh
      rw [hj₂] at hh
      norm_num at hh
      rw [hj₂]
      by_cases h₄' : n = 4
      · rw [if_pos h₄']
        exact Nat.mul_le_mul_right _ (hcap h₄')
      · rw [if_neg h₄']
        simpa [h₄'] using Nat.mul_le_mul_right (p ^ (n - 2)) (rank_two_count_le hp hn hh)
    rw [if_neg hj₂]
    by_cases hj₄ : j = 4
    · rw [if_pos hj₄]
      have hn₆ : n = 6 := by omega
      have hh := card_invariant_moving_rank_tuple_bound hc hu ρ (j := j) hw
      change Nat.card (J j) * (p ^ j - p ^ (j - 2)) ^ (j / 2) ≤ p ^ (n * (j / 2)) at hh
      rw [hj₄, hn₆] at hh
      norm_num at hh
      rw [show n - j = 2 by omega, hj₄]
      exact Nat.mul_le_mul_right _ (rank_four_count_le hp hh)
    rw [if_neg hj₄]
    exact Nat.mul_le_mul_right _ (card_invariant_moving_rank_le_two_pow_mul hc hu ρ hj hw)
  change (∑ D : I, _) ≤ _
  rw [hsum]
  exact (Finset.sum_le_sum (fun i _ => hterm i)).trans (sum_middleRankTerm_le h₄ h₆)

private theorem middleRankWeight_four_le {p : ℕ} (hp : 2 ≤ p) :
    middleRankWeight p 4 (p ^ 2 + 1) ≤ p ^ 6 := by
  have hp₀ : 0 < p := by omega
  have h₂₄ : p ^ 2 ≤ p ^ 4 := Nat.pow_le_pow_right hp₀ (by decide)
  have h₁₄ : 1 ≤ p ^ 4 := Nat.one_le_pow _ _ hp₀
  calc
    _ ≤ 4 * p ^ 4 := by
      change p ^ 4 + (p ^ 2 + 1) * p ^ 2 + 1 ≤ _
      have he : p ^ 4 = p ^ 2 * p ^ 2 := by rw [show 4 = 2 + 2 by decide, pow_add]
      rw [Nat.add_mul, one_mul, ← he]
      omega
    _ ≤ p ^ 6 := by
      rw [show 6 = 2 + 4 by decide, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp 2)

private theorem middleRankWeight_five_le {p : ℕ} (hp : 2 ≤ p) :
    middleRankWeight p 5 (p ^ 2 + 1) ≤ p ^ 6 := by
  have hp₀ : 0 < p := by omega
  have h₂₃ : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hp₀ (by decide)
  have h₁₃ : 1 ≤ p ^ 3 := Nat.one_le_pow _ _ hp₀
  have h₃₅ : 3 * p ^ 3 ≤ p ^ 5 := by
    rw [show 5 = 2 + 3 by decide, pow_add]
    exact Nat.mul_le_mul_right _ ((by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left hp 2))
  calc
    _ ≤ 2 * p ^ 5 := by
      change p ^ 5 + p ^ 3 + p ^ 2 + 1 ≤ _
      omega
    _ ≤ p ^ 6 := by
      rw [show 6 = 1 + 5 by decide, pow_add, pow_one]
      exact Nat.mul_le_mul_right _ hp

private theorem middleRankWeight_six_le {p : ℕ} (hp : 2 ≤ p) :
    middleRankWeight p 6 (p ^ 2 + 1) ≤ p ^ 8 + p ^ 9 := by
  have hp₀ : 0 < p := by omega
  have h₄₆ : p ^ 4 ≤ p ^ 6 := Nat.pow_le_pow_right hp₀ (by decide)
  have h₁₆ : 1 ≤ p ^ 6 := Nat.one_le_pow _ _ hp₀
  have h₆₉ : 8 * p ^ 6 ≤ p ^ 9 := by
    rw [show 9 = 3 + 6 by decide, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp 3)
  change p ^ 8 + 6 * p ^ 6 + p ^ 4 + 1 ≤ p ^ 8 + p ^ 9
  omega

private theorem middleRankWeight_le_graphs {p n : ℕ} (hp : 2 ≤ p) (h₄ : 4 ≤ n) (h₆ : n ≤ 6) :
    2 * middleRankWeight p n (p ^ 2 + 1) ≤ p ^ ((n / 2) * (n - n / 2)) +
      p ^ ((1 + n / 2) * (n - n / 2)) := by
  interval_cases n
  · norm_num [middleRankWeight]
    let x := p ^ 2
    have hx : 4 ≤ x := Nat.pow_le_pow_left hp 2
    rw [show p ^ 4 = x ^ 2 by rw [← pow_mul],
      show p ^ 6 = x ^ 3 by rw [← pow_mul]]
    change 2 * (x ^ 2 + (x + 1) * x + 1) ≤ x ^ 2 + x ^ 3
    have h₁ := Nat.mul_le_mul_right (x ^ 2) hx
    have h₂ := Nat.mul_le_mul_right x hx
    nlinarith only [hx, h₁, h₂]
  · change 2 * middleRankWeight p 5 (p ^ 2 + 1) ≤ p ^ 6 + p ^ 9
    have h : p ^ 6 ≤ p ^ 9 := Nat.pow_le_pow_right (by omega) (by decide)
    exact (Nat.mul_le_mul_left 2 (middleRankWeight_five_le hp)).trans
      (by rw [two_mul]; exact Nat.add_le_add_left h _)
  · change 2 * middleRankWeight p 6 (p ^ 2 + 1) ≤ p ^ 9 + p ^ 12
    have h : p ^ 8 ≤ p ^ 9 := Nat.pow_le_pow_right (by omega) (by decide)
    have h' : 4 * p ^ 9 ≤ p ^ 12 := by
      rw [show 12 = 3 + 9 by decide, pow_add]
      exact Nat.mul_le_mul_right _ ((by decide : 4 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hp 3))
    calc
      _ ≤ 2 * (p ^ 8 + p ^ 9) := Nat.mul_le_mul_left _ (middleRankWeight_six_le hp)
      _ ≤ 2 * (p ^ 9 + p ^ 9) := Nat.mul_le_mul_left _ (Nat.add_le_add_right h _)
      _ = 4 * p ^ 9 := by ring
      _ ≤ _ := h'.trans (Nat.le_add_left _ _)

private theorem card_fixed_submodules_mul_middleRankWeight_le
    {A V : Type*} [AddCommGroup A] [Finite A] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) A] [Module (ZMod p) V] {n : ℕ}
    (h₄ : 4 ≤ n) (h₆ : n ≤ 6) (h₅ : 5 ≤ Module.finrank (ZMod p) V)
    (hd : Module.finrank (ZMod p) A + n ≤ Module.finrank (ZMod p) V) :
    Nat.card (Submodule (ZMod p) A) * middleRankWeight p n (p ^ 2 + 1) ≤ Nat.card (Submodule (ZMod p) V) := by
  let F := ZMod p
  have hp := (Fact.out : p.Prime).two_le
  have hp₀ := (Fact.out : p.Prime).pos
  have hgraph := middleRankWeight_le_graphs hp h₄ h₆
  by_cases hA : 0 < Module.finrank F A
  · exact card_fixed_submodules_mul_le_of_graph_bound (k := n / 2) (l := n - n / 2)
      hA (by omega) hgraph
  have hcard : Nat.card (Submodule F A) ≤ 1 := by
    have he (U : Submodule F A) : U = ⊥ := Submodule.finrank_eq_zero.mp
      (Nat.eq_zero_of_le_zero ((Submodule.finrank_le U).trans (by omega)))
    simpa using Nat.card_le_card_of_injective (fun _ : Submodule F A => ()) (fun U T _ =>
      (he U).trans (he T).symm)
  refine (Nat.mul_le_mul_right _ hcard).trans ?_
  rw [one_mul]
  by_cases hn : n ≤ 5
  · have hsmall : middleRankWeight p n (p ^ 2 + 1) ≤ p ^ 6 := by
      interval_cases n
      · exact middleRankWeight_four_le hp
      · exact middleRankWeight_five_le hp
    have hg := prime_pow_mul_le_card_submodules_finrank (V := V) (p := p) (k := 2) (by omega)
    exact hsmall.trans ((Nat.pow_le_pow_right hp₀ (by omega)).trans
      (hg.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)))
  · have hn₆ : n = 6 := by omega
    have hdim : 6 ≤ Module.finrank F V := by
      change Module.finrank F A + n ≤ Module.finrank F V at hd
      omega
    rw [hn₆]
    have hg := two_graph_ranks_add_two_le_card_submodules (V := V) (p := p) (k := 2) (l := 3)
      (by decide) (by decide) (by omega)
    calc
      _ ≤ p ^ 8 + p ^ 9 := middleRankWeight_six_le hp
      _ ≤ p ^ (2 * (Module.finrank F V - 2)) + p ^ (3 * (Module.finrank F V - 3)) :=
        Nat.add_le_add (Nat.pow_le_pow_right hp₀ (by omega)) (Nat.pow_le_pow_right hp₀ (by omega))
      _ ≤ _ := (Nat.le_add_right _ _).trans hg

private theorem card_fixed_submodules_mul_four_weight_le
    {A V : Type*} [AddCommGroup A] [Finite A] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) A] [Module (ZMod p) V] {c : ℕ}
    (hd : Module.finrank (ZMod p) V = 4) (hA : Module.finrank (ZMod p) A = 0)
    (hc : c ≤ 2 ∨ p = 2 ∧ c ≤ p ^ 2 + 1) :
    Nat.card (Submodule (ZMod p) A) * middleRankWeight p 4 c ≤ Nat.card (Submodule (ZMod p) V) := by
  let F := ZMod p
  have hcard : Nat.card (Submodule F A) ≤ 1 := by
    have he (U : Submodule F A) : U = ⊥ := Submodule.finrank_eq_zero.mp
      (Nat.eq_zero_of_le_zero ((Submodule.finrank_le U).trans_eq hA))
    simpa using Nat.card_le_card_of_injective (fun _ : Submodule F A => ()) (fun U T _ =>
      (he U).trans (he T).symm)
  refine (Nat.mul_le_mul_right _ hcard).trans ?_
  rw [one_mul]
  change p ^ 4 + c * p ^ 2 + 1 ≤ _
  rcases hc with h | ⟨rfl, h⟩
  · have hg := two_graph_ranks_add_two_le_card_submodules (V := V) (p := p) (k := 1) (l := 2)
      (by decide) (by decide) (by rw [hd]; decide)
    rw [hd] at hg
    change p ^ 3 + p ^ 4 + 2 ≤ Nat.card (Submodule F V) at hg
    have h₁ := Nat.mul_le_mul_right (p ^ 2) h
    have h₂ : 2 * p ^ 2 ≤ p ^ 3 := by
      rw [show 3 = 1 + 2 by decide, pow_add, pow_one]
      exact Nat.mul_le_mul_right _ (Fact.out : p.Prime).two_le
    exact (show p ^ 4 + c * p ^ 2 + 1 ≤ p ^ 3 + p ^ 4 + 2 by omega).trans hg
  · have hg := char_two_two_block_weight_le_card_submodules hd
    exact (show 2 ^ 4 + c * 2 ^ 2 + 1 ≤ 2 ^ 4 + 1 + (2 ^ 2 + 1) * 2 ^ 2 by omega).trans hg

/-- Count invariant planes in the moving summand of a saturated projection. -/
noncomputable def saturatedMovingPlaneCount {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V) (J : Subgroup G)
    [Fintype (⊤ : Subgroup J)] : ℕ :=
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  Nat.card {D : Submodule (ZMod p) (V ⧸ M) //
    D ≤ W ∧ Module.finrank (ZMod p) D = 2 ∧ ∀ g, ∀ v ∈ D, τ g v ∈ D}

set_option maxHeartbeats 1500000 in
private theorem split_coprime_projection_fiber_le_middle_weight
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (Y J : Subgroup G) (hu : (Nat.card J).Coprime (p - 1))
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ Y, ∀ v ∈ L, ρ g v ∈ L) [Fintype (⊤ : Subgroup J)]
    (hrank :
      let n := Module.finrank (ZMod p)
        (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker
      4 ≤ n ∧ n ≤ 6)
    (c : ℕ) (hcap :
      Module.finrank (ZMod p)
        (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker = 4 →
        saturatedMovingPlaneCount ρ L J ≤ c) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let τ := saturatedProjectionAction ρ L J
    let A := linear_fixed_submodule ⊤ τ
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      Nat.card (Submodule (ZMod p) A) * middleRankWeight p
        (Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup J) τ).ker) c := by
  classical
  let F := ZMod p
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let A := linear_fixed_submodule ⊤ τ
  let I := {D : Submodule F (V ⧸ M) // D ≤ W ∧ ∀ g, ∀ v ∈ D, τ g v ∈ D}
  let Z := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype Z := Fintype.ofFinite _
  let : Fintype I := Fintype.ofFinite _
  let n := Module.finrank F W
  change 4 ≤ n ∧ n ≤ 6 at hrank
  have hcJ := hc.coprime_dvd_right
    ((Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd)
  have hzero (z : Z) (hz : z.val.val.2.map M.mkQ ⊓ W = ⊥) :
      splitCoordinateMultiplicity Y ρ L z.val ≤ p ^ n := by
    rcases z with ⟨⟨⟨J', D⟩, hD⟩, hj⟩
    change J' = J at hj
    subst J'
    have h := splitCoordinateMultiplicity_le_saturated_moving_codim_power_of_coprime_order
      hc Y ρ L (⟨(J, D), hD⟩ : SplitIntervalCoordinates Y ρ L)
    change _ ≤ p ^ (n - Module.finrank F (D.map M.mkQ ⊓ W : Submodule F (V ⧸ M))) at h
    change D.map M.mkQ ⊓ W = ⊥ at hz
    rwa [hz, finrank_bot, Nat.sub_zero] at h
  have hs := split_projection_coordinate_sum_le_of_coprime_moving_weights hc Y ρ L J
    n rfl (p ^ n) hzero
  have he (D : I) : (if D.val = ⊥ then p ^ n else p ^ (n - Module.finrank F D.val)) =
      p ^ (n - Module.finrank F D.val) := by
    by_cases h : D.val = ⊥
    · rw [if_pos h, show Module.finrank F D.val = 0 from Submodule.finrank_eq_zero.mpr h, Nat.sub_zero]
    · rw [if_neg h]
  change _ ≤ Nat.card (Submodule F A) * (∑ D : I,
    if D.val = ⊥ then p ^ n else p ^ (n - Module.finrank F D.val)) at hs
  rw [Finset.sum_congr rfl (fun D _ => he D)] at hs
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum_of_indices Y ρ L hL
    (coprime_relative_index_cast_ne_zero hc Y) J]
  exact hs.trans (Nat.mul_le_mul_left _
    (sum_middle_moving_weights_le hcJ hu τ hrank.1 hrank.2 rfl hcap))

set_option maxHeartbeats 1500000 in
/-- Saturated moving spaces of ranks four through six fit in the central coefficient model. -/
theorem split_coprime_projection_fiber_le_of_middle_moving_rank
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (Y J : Subgroup G) (hu : (Nat.card J).Coprime (p - 1))
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ Y, ∀ v ∈ L, ρ g v ∈ L) [Fintype (⊤ : Subgroup J)]
    (hd : 4 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hrank :
      let n := Module.finrank (ZMod p)
        (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker
      4 ≤ n ∧ n ≤ 6)
    (hplanes : Module.finrank (ZMod p) (V ⧸ L) = 4 →
      p = 2 ∨ saturatedMovingPlaneCount ρ L J ≤ 2) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  classical
  let F := ZMod p
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let A := linear_fixed_submodule ⊤ τ
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  let n := Module.finrank F W
  change 4 ≤ n ∧ n ≤ 6 at hrank
  have hcJ := hc.coprime_dvd_right
    ((Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd)
  have hr := top_card_cast_ne_zero_of_coprime hcJ
  have hdim : Module.finrank F A + n ≤ Module.finrank F (V ⧸ L) := by
    change Module.finrank F A + Module.finrank F W ≤ _
    rw [Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel ⊤ τ hr)]
    exact LinearMap.finrank_le_finrank_of_surjective (f := L.mapQ M LinearMap.id (le_invariantSpan _ _))
      (fun x => by obtain ⟨v, rfl⟩ := M.mkQ_surjective x; exact ⟨L.mkQ v, rfl⟩)
  let c := if Module.finrank F (V ⧸ L) = 4 ∧ p ≠ 2 then 2 else p ^ 2 + 1
  have hcap (h : n = 4) : saturatedMovingPlaneCount ρ L J ≤ c := by
    by_cases hdim' : Module.finrank F (V ⧸ L) = 4 ∧ p ≠ 2
    · simpa [c, hdim'] using ((hplanes hdim'.1).resolve_left hdim'.2)
    · have hh := card_invariant_moving_rank_tuple_bound hcJ hu τ (j := 2) (n := n) rfl
      norm_num at hh
      simpa [c, hdim', saturatedMovingPlaneCount, h] using
        rank_two_count_le (Fact.out : p.Prime).two_le (Or.inl h) hh
  refine (split_coprime_projection_fiber_le_middle_weight hc Y J hu ρ L hL hrank c hcap).trans ?_
  change Nat.card (Submodule F A) * middleRankWeight p n c ≤ _
  by_cases hdim' : Module.finrank F (V ⧸ L) = 4
  · have hn4 : n = 4 := by omega
    rw [hn4]
    apply card_fixed_submodules_mul_four_weight_le hdim' (show Module.finrank F A = 0 by omega)
    by_cases hp : p = 2
    · exact Or.inr ⟨hp, by simp [c, hp]⟩
    · exact Or.inl (by simp [c, hdim', hp])
  · have hd₅ : 5 ≤ Module.finrank F (V ⧸ L) := by
      change 4 ≤ Module.finrank F (V ⧸ L) at hd
      omega
    simpa [c, hdim'] using card_fixed_submodules_mul_middleRankWeight_le hrank.1 hrank.2 hd₅ hdim

/-- A rank-four moving projection has the weighted two-plane bound,
even when the invariant planes are equivariantly isomorphic. -/
theorem split_coprime_projection_fiber_le_of_full_moving_rank_four
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (Y J : Subgroup G) (hu : (Nat.card J).Coprime (p - 1))
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ Y, ∀ v ∈ L, ρ g v ∈ L) [Fintype (⊤ : Subgroup J)]
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 4)
    (hn : Module.finrank (ZMod p)
      (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker = 4) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      p ^ 4 + 1 + (p ^ 2 + 1) * p ^ 2 := by
  let F := ZMod p
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let A := linear_fixed_submodule ⊤ τ
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  change Module.finrank F W = 4 at hn
  have hcJ := hc.coprime_dvd_right
    ((Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd)
  have hr := top_card_cast_ne_zero_of_coprime hcJ
  have hdim : Module.finrank F A + Module.finrank F W ≤ Module.finrank F (V ⧸ L) := by
    rw [Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel ⊤ τ hr)]
    exact LinearMap.finrank_le_finrank_of_surjective (f := L.mapQ M LinearMap.id (le_invariantSpan _ _))
      (fun x => by obtain ⟨v, rfl⟩ := M.mkQ_surjective x; exact ⟨L.mkQ v, rfl⟩)
  have hA : Module.finrank F A = 0 := by
    change Module.finrank F (V ⧸ L) = 4 at hd
    omega
  have hcard : Nat.card (Submodule F A) ≤ 1 := by
    have he (U : Submodule F A) : U = ⊥ := Submodule.finrank_eq_zero.mp
      (Nat.eq_zero_of_le_zero ((Submodule.finrank_le U).trans_eq hA))
    simpa using Nat.card_le_card_of_injective (fun _ : Submodule F A => ()) (fun U T _ =>
      (he U).trans (he T).symm)
  have hcap : saturatedMovingPlaneCount ρ L J ≤ p ^ 2 + 1 := by
    have hh := card_invariant_moving_rank_tuple_bound hcJ hu τ (j := 2) hn
    norm_num at hh
    simpa [saturatedMovingPlaneCount] using
      rank_two_count_le (Fact.out : p.Prime).two_le (Or.inl rfl) hh
  refine (split_coprime_projection_fiber_le_middle_weight hc Y J hu ρ L hL
    (by change 4 ≤ Module.finrank F W ∧ Module.finrank F W ≤ 6; omega) (p ^ 2 + 1)
    (fun _ => hcap)).trans ?_
  change Nat.card (Submodule F A) * middleRankWeight p (Module.finrank F W) (p ^ 2 + 1) ≤ _
  rw [hn]
  refine (Nat.mul_le_mul_right _ hcard).trans ?_
  rw [one_mul]
  change p ^ 4 + (p ^ 2 + 1) * p ^ 2 + 1 ≤ _
  omega

/-- The central comparison in relative dimension at least four, provided an odd-characteristic dimension-four fiber has at most two invariant moving planes. -/
theorem split_coprime_comparison_of_relative_dimension_ge_four
    {G V T : Type*} [Group G] [Finite G] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ Y, ∀ v ∈ L, ρ g v ∈ L)
    (hd : 4 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hplanes : ∀ J : Subgroup G, Y ≤ J →
      let _ : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
      Module.finrank (ZMod p) (V ⧸ L) = 4 →
        p = 2 ∨ saturatedMovingPlaneCount ρ L J ≤ 2)
    (hi : Y.index = Nat.card T)
    (he : Nat.card {J : Subgroup G // Y ≤ J} ≤ Nat.card (Subgroup T)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let D := Multiplicative (V ⧸ L) × T
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  apply split_total_comparison_of_uniform_projection_bounds Y ρ L hL hi he
  intro J
  change Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤ _
  by_cases hYJ : Y ≤ J
  swap
  · have hempty : IsEmpty {K : {K : Subgroup E // B ≤ K} //
        K.val.map SemidirectProduct.rightHom = J} := ⟨fun K =>
      hYJ (K.property ▸ (splitIntervalCoordinates Y ρ L hL K.val).property.1)⟩
    rw [Finite.card_eq_zero_iff.mpr hempty]
    exact Nat.zero_le _
  let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
  let d := Module.finrank (ZMod p)
    (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker
  by_cases hsmall : d ≤ 3
  · exact split_coprime_projection_fiber_le_of_small_moving_space hc hu Y J ρ L hL hd hsmall
  have hdiv : Nat.card J ∣ Nat.card G :=
    (Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd
  have huJ := hu.coprime_dvd_left hdiv
  by_cases hlarge : 7 ≤ d
  · exact split_coprime_projection_fiber_le_of_large_moving_space hc Y J huJ ρ L hL hlarge
  exact split_coprime_projection_fiber_le_of_middle_moving_rank hc Y J huJ ρ L hL hd
    (show 4 ≤ d ∧ d ≤ 6 by omega) (hplanes J hYJ)

/-- All moving ranks fit the central comparison from relative dimension five onward. -/
theorem split_coprime_comparison_of_relative_dimension_ge_five
    {G V T : Type*} [Group G] [Finite G] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ Y, ∀ v ∈ L, ρ g v ∈ L)
    (hd : 5 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hi : Y.index = Nat.card T)
    (he : Nat.card {J : Subgroup G // Y ≤ J} ≤ Nat.card (Subgroup T)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let D := Multiplicative (V ⧸ L) × T
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  exact split_coprime_comparison_of_relative_dimension_ge_four hc hu Y ρ L hL
    ((by decide : 4 ≤ 5).trans hd) (fun _ _ h => by omega) hi he

/-- Transfer the fiber comparisons through a coprime transitive restriction. -/
theorem coprime_restricted_comparison_of_relative_dimension_ge_five
    {G E V T : Type*} [Group G] [Finite G] [Group E] [Finite E] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (P : Subgroup G) (hc : p.Coprime (Nat.card P)) (hu : (Nat.card P).Coprime (p - 1))
    (ht : ∀ g : G, ∃ t ∈ P, ∃ x ∈ B.map S.rightHom, t * x = g)
    (hi : ((B.map S.rightHom).subgroupOf P).index = Nat.card T)
    (he : Nat.card {J : Subgroup P // (B.map S.rightHom).subgroupOf P ≤ J} ≤ Nat.card (Subgroup T))
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      5 ≤ Module.finrank (ZMod p) (V ⧸ L)) :
    let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
    let D := Multiplicative (V ⧸ L) × T
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let Y := (B.map S.rightHom).subgroupOf P
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp P.subtype)
  let A := Multiplicative V ⋊[linearActionMulAut ρ] P
  let : Finite A := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hidx, f, _⟩ := coprime_restricted_linear_interval S B P hc ht
  obtain ⟨hcard, hcount⟩ := split_coprime_comparison_of_relative_dimension_ge_five hc hu Y ρ L hL hd hi he
  exact ⟨hcard.trans hidx, (Finite.card_le_of_embedding f).trans hcount⟩

end LeftToSolve.MO242299
