import CyclicImageComparison
import RepeatedPrimeComparison

namespace LeftToSolve.MO242299

/-- Pulling back over a surjective restriction transfers product subgroup
fibers while keeping the specified intersection with the first factor. -/
noncomputable def product_fiber_embedding_of_surjective_restriction {A Q R : Type*}
    [Group A] [Group Q] [Group R] (χ : Q →* R) (W : Subgroup Q)
    (hχ : Function.Surjective (χ.comp W.subtype)) (L : Subgroup A) :
    {K : Subgroup (A × R) // K ⊓ (MonoidHom.snd A R).ker = L.prod ⊥ ∧
        K.map (MonoidHom.snd A R) = ⊤} ↪
      {J : Subgroup (A × Q) // J ⊓ (MonoidHom.snd A Q).ker = L.prod ⊥ ∧
        J.map (MonoidHom.snd A Q) = W} := by
  let f := (MonoidHom.id A).prodMap χ
  let pull (K : Subgroup (A × R)) := K.comap f ⊓ (⊤ : Subgroup A).prod W
  have hint (K : Subgroup (A × R))
      (hK : K ⊓ (MonoidHom.snd A R).ker = L.prod ⊥) :
      pull K ⊓ (MonoidHom.snd A Q).ker = L.prod ⊥ := by
    ext x
    constructor
    · intro hx
      have hb : x.2 = 1 := hx.2
      have ha : (x.1, (1 : R)) ∈ K := by
        have h : (x.1, χ x.2) ∈ K := hx.1.1
        rwa [hb, map_one] at h
      have h : (x.1, (1 : R)) ∈ L.prod ⊥ := hK ▸
        (show (x.1, (1 : R)) ∈ K ⊓ (MonoidHom.snd A R).ker from ⟨ha, rfl⟩)
      exact ⟨h.1, Subgroup.mem_bot.mpr hb⟩
    · intro hx
      have hb : x.2 = 1 := Subgroup.mem_bot.mp hx.2
      have h : (x.1, (1 : R)) ∈ K ⊓ (MonoidHom.snd A R).ker :=
        hK.symm ▸ (show (x.1, (1 : R)) ∈ L.prod ⊥ from ⟨hx.1, Subgroup.one_mem _⟩)
      refine ⟨⟨?_, Subgroup.mem_top _, hb.symm ▸ W.one_mem⟩, hb⟩
      change (x.1, χ x.2) ∈ K
      rw [hb, map_one]
      exact h.1
  have hmap (K : Subgroup (A × R)) (hK : K.map (MonoidHom.snd A R) = ⊤) :
      (pull K).map (MonoidHom.snd A Q) = W := by
    apply le_antisymm
    · rintro w ⟨x, hx, rfl⟩
      exact hx.2.2
    · intro w hw
      have hm : χ w ∈ K.map (MonoidHom.snd A R) := hK.symm ▸ Subgroup.mem_top _
      obtain ⟨⟨a, y⟩, hy, he⟩ := Subgroup.mem_map.mp hm
      change y = χ w at he
      refine ⟨(a, w), ⟨?_, Subgroup.mem_top _, hw⟩, rfl⟩
      show (a, χ w) ∈ K
      exact he ▸ hy
  have himage (K : Subgroup (A × R)) : (pull K).map f = K := by
    apply le_antisymm
    · rintro z ⟨x, hx, rfl⟩
      exact hx.1
    · rintro ⟨a, r⟩ hr
      obtain ⟨w, hw⟩ := hχ r
      refine ⟨(a, w), ⟨?_, Subgroup.mem_top _, w.property⟩, Prod.ext rfl hw⟩
      show (a, χ w) ∈ K
      exact hw.symm ▸ hr
  refine ⟨fun K => ⟨pull K.val, hint K.val K.property.1, hmap K.val K.property.2⟩, ?_⟩
  intro K J he
  apply Subtype.ext
  exact (himage K.val).symm.trans
    ((congrArg (fun T => T.val.map f) he).trans (himage J.val))

/-- A subgroup supported on the first factor has the same relative index
in a projection kernel as it has in the first factor. -/
theorem prod_bot_relIndex_snd_ker {A Q : Type*} [Group A] [Group Q] (L : Subgroup A) :
    (L.prod (⊥ : Subgroup Q)).relIndex (MonoidHom.snd A Q).ker = L.index := by
  let i := MonoidHom.inl A Q
  have hi : Function.Injective i := fun _ _ h => congrArg Prod.fst h
  have hk : (⊤ : Subgroup A).map i = (MonoidHom.snd A Q).ker := by
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      rfl
    · intro hx
      exact ⟨x.1, Subgroup.mem_top _, Prod.ext rfl (show x.2 = 1 from hx).symm⟩
  have hL : L.map i = L.prod (⊥ : Subgroup Q) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, Subgroup.one_mem _⟩
    · intro hx
      exact ⟨x.1, hx.1, Prod.ext rfl (Subgroup.mem_bot.mp hx.2).symm⟩
  rw [← hL, ← hk, Subgroup.relIndex_map_map_of_injective L ⊤ hi, Subgroup.relIndex_top_right]

/-- Every subgroup of a direct product meets the projection kernel in a
subgroup supported on the first factor. -/
theorem inf_snd_ker_eq_prod_bot {A Q : Type*} [Group A] [Group Q] (J : Subgroup (A × Q)) :
    J ⊓ (MonoidHom.snd A Q).ker = (J.comap (MonoidHom.inl A Q)).prod ⊥ := by
  ext x
  constructor
  · intro hx
    have hh : x.2 = 1 := hx.2
    exact ⟨(Prod.ext rfl hh : x = (x.1, 1)) ▸ hx.1, Subgroup.mem_bot.mpr hh⟩
  · intro hx
    have hh := Subgroup.mem_bot.mp hx.2
    exact ⟨(Prod.ext rfl hh : x = (x.1, 1)).symm ▸ hx.1, hh⟩

/-- Subgroup order in a direct product is the order of the first-factor
intersection times the order of the second-factor projection. -/
theorem card_eq_card_first_intersection_mul_card_image {A Q : Type*} [Group A] [Group Q]
    (J : Subgroup (A × Q)) :
    Nat.card J = Nat.card (J.comap (MonoidHom.inl A Q)) *
      Nat.card (J.map (MonoidHom.snd A Q)) := by
  have h := relIndex_eq_kernel_rank_mul_image_card (MonoidHom.snd A Q) ⊥ J bot_le bot_le
  rw [Subgroup.relIndex_subgroupOf inf_le_right, Subgroup.relIndex_bot_left,
    Subgroup.relIndex_bot_left, inf_snd_ker_eq_prod_bot,
    Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Subgroup.card_bot, mul_one] at h
  exact h

open Classical in
/-- A nontrivial cyclic projection on the source can be compared over any
target projection admitting a surjective character of order `p`. -/
theorem product_fiber_card_le_of_surjective_prime_character
    {A Q W : Type*} [CommGroup A] [Group Q] [Group W] [Finite A] [Finite Q] [Finite W]
    {p : ℕ} [Fact p.Prime] (hexp : ∀ a : A, a ^ p = 1)
    (L : Subgroup A) (z : Q) (χ : W →* Multiplicative (ZMod p))
    (U : Subgroup W) (hχ : Function.Surjective (χ.comp U.subtype)) :
    Nat.card {J : Subgroup (A × Q) // J ⊓ (MonoidHom.snd A Q).ker = L.prod ⊥ ∧
        J.map (MonoidHom.snd A Q) = Subgroup.zpowers z} ≤
      Nat.card {J : Subgroup (A × W) // J ⊓ (MonoidHom.snd A W).ker = L.prod ⊥ ∧
        J.map (MonoidHom.snd A W) = U} := by
  let C := Multiplicative (ZMod p)
  let t : C := Multiplicative.ofAdd 1
  have hC : Nat.card C = p := by
    change Nat.card (ZMod p) = p
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have ht : t ≠ 1 := by
    intro he
    exact one_ne_zero (congrArg Multiplicative.toAdd he : (1 : ZMod p) = 0)
  have hz : Subgroup.zpowers t = ⊤ := zpowers_eq_top_of_prime_card hC ht
  have horder : orderOf t = p := (orderOf_eq_card_of_zpowers_eq_top hz).trans hC
  have hL : L.prod (⊥ : Subgroup C) ≤ (MonoidHom.snd A C).ker :=
    fun x hx => Subgroup.mem_bot.mp hx.2
  have upper := cyclic_image_fiber_card_le_relIndex (MonoidHom.snd A Q) (L.prod ⊥) z
  have exactC := elementary_product_cyclic_image_fiber_card hexp t horder.symm.dvd (L.prod ⊥) hL
  rw [hz, prod_bot_relIndex_snd_ker] at exactC
  rw [prod_bot_relIndex_snd_ker] at upper
  exact (upper.trans_eq exactC.symm).trans
    (Nat.card_le_card_of_injective _ (product_fiber_embedding_of_surjective_restriction χ U hχ L).injective)

open Classical in
/-- Finite cyclic subgroups are determined by their order. -/
theorem cyclic_subgroup_card_injective {Q : Type*} [CommGroup Q] [Finite Q] [IsCyclic Q] :
    Function.Injective (fun J : Subgroup Q => Nat.card J) := by
  classical
  let : Fintype Q := Fintype.ofFinite _
  intro J K h
  change Nat.card J = Nat.card K at h
  let n := Nat.card J
  let U := (powMonoidHom (α := Q) n).ker
  have hn : 0 < n := Nat.card_pos
  have hu : Nat.card U ≤ n := by
    change Nat.card {x : Q // x ^ n = 1} ≤ n
    let : Fintype {x : Q // x ^ n = 1} := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact IsCyclic.card_pow_eq_one_le (α := Q) hn
  have hj : J ≤ U := by
    intro x hx
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : J)))
  have hk : K ≤ U := by
    intro x hx
    have hh := congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : K)))
    change x ^ Nat.card K = 1 at hh
    change x ^ Nat.card J = 1
    rwa [← h] at hh
  exact (Subgroup.eq_of_le_of_card_ge hj hu).trans
    (Subgroup.eq_of_le_of_card_ge hk (hu.trans_eq h)).symm

/-- Extending a vector by zero after its first `k` coordinates embeds a
`k`-dimensional elementary abelian group into a `b`-dimensional one. -/
def elementary_initial_coordinates {p k b : ℕ} (_h : k ≤ b) :
    Multiplicative (Fin k → ZMod p) →* Multiplicative (Fin b → ZMod p) where
  toFun x := Multiplicative.ofAdd fun j =>
    if hj : j.val < k then (Multiplicative.toAdd x) ⟨j.val, hj⟩ else 0
  map_one' := by
    change (fun j : Fin b => if hj : j.val < k then (0 : ZMod p) else 0) = (fun _ => 0)
    funext j
    split <;> rfl
  map_mul' x y := by
    change (fun j : Fin b => if hj : j.val < k then (Multiplicative.toAdd x) ⟨j.val, hj⟩ +
      (Multiplicative.toAdd y) ⟨j.val, hj⟩ else 0) = _
    funext j
    change (if hj : j.val < k then (Multiplicative.toAdd x) ⟨j.val, hj⟩ +
      (Multiplicative.toAdd y) ⟨j.val, hj⟩ else 0) =
      (if hj : j.val < k then (Multiplicative.toAdd x) ⟨j.val, hj⟩ else 0) +
      (if hj : j.val < k then (Multiplicative.toAdd y) ⟨j.val, hj⟩ else 0)
    by_cases hj : j.val < k
    · simp [hj]
    · simp [hj]

theorem elementary_initial_coordinates_injective {p k b : ℕ} (h : k ≤ b) :
    Function.Injective (elementary_initial_coordinates (p := p) h) := by
  intro x y he
  apply Multiplicative.toAdd.injective
  funext j
  have hj := congrArg (fun z => (Multiplicative.toAdd z) (Fin.castLE h j)) he
  simpa [elementary_initial_coordinates, j.isLt] using hj

/-- Evaluation gives the character on an elementary coordinate group. -/
def elementary_coordinate {p b : ℕ} (j : Fin b) :
    Multiplicative (Fin b → ZMod p) →* Multiplicative (ZMod p) where
  toFun x := Multiplicative.ofAdd ((Multiplicative.toAdd x) j)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The order-`p^k` coordinate subgroup projects onto the first coordinate
whenever `k` is positive. -/
theorem elementary_initial_coordinates_eval_surjective {p k b : ℕ}
    (h : k ≤ b) (hk : 0 < k) :
    Function.Surjective
      ((elementary_coordinate (p := p) ⟨0, hk.trans_le h⟩).comp
        (elementary_initial_coordinates (p := p) h).range.subtype) := by
  intro x
  refine ⟨⟨elementary_initial_coordinates h (Multiplicative.ofAdd fun _ => Multiplicative.toAdd x),
    ⟨_, rfl⟩⟩, ?_⟩
  change Multiplicative.ofAdd (if hj : 0 < k then Multiplicative.toAdd x else 0) = x
  rw [dif_pos hk]
  rfl

open Classical in
/-- The subgroups of a cyclic group of order `p^b` embed in an elementary
coordinate flag with matching orders and a single character active on every
nontrivial member of the flag. -/
theorem exists_elementary_projection_flag {p b : ℕ} [Fact p.Prime] {Q : Type*}
    [CommGroup Q] [Finite Q] [IsCyclic Q] (hQ : Nat.card Q = p ^ b) :
    ∃ (χ : Multiplicative (Fin b → ZMod p) →* Multiplicative (ZMod p))
      (η : Subgroup Q ↪ Subgroup (Multiplicative (Fin b → ZMod p))),
      (∀ U, Nat.card (η U) = Nat.card U) ∧ η ⊥ = ⊥ ∧
        ∀ U, U ≠ ⊥ → Function.Surjective (χ.comp (η U).subtype) := by
  classical
  have hp : p.Prime := Fact.out
  have hd (U : Subgroup Q) : ∃ k ≤ b, Nat.card U = p ^ k :=
    (Nat.dvd_prime_pow hp).mp (hQ ▸ Subgroup.card_subgroup_dvd_card U)
  choose k hk hc using hd
  let V := Multiplicative (Fin b → ZMod p)
  let χ : V →* Multiplicative (ZMod p) :=
    if h : 0 < b then elementary_coordinate ⟨0, h⟩ else 1
  let F (U : Subgroup Q) : Subgroup V := (elementary_initial_coordinates (p := p) (hk U)).range
  have hF (U : Subgroup Q) : Nat.card (F U) = Nat.card U := by
    have h := Nat.card_congr (MonoidHom.ofInjective
      (elementary_initial_coordinates_injective (p := p) (hk U))).toEquiv
    change Nat.card (Multiplicative (Fin (k U) → ZMod p)) = Nat.card (F U) at h
    rw [← h, hc U]
    change Nat.card (Fin (k U) → ZMod p) = p ^ k U
    simp [Nat.card_eq_fintype_card, ZMod.card]
  have hFi : Function.Injective F := by
    intro U W he
    exact cyclic_subgroup_card_injective ((hF U).symm.trans
      ((congrArg (fun T : Subgroup V => Nat.card T) he).trans (hF W)))
  refine ⟨χ, ⟨F, hFi⟩, hF, Subgroup.card_eq_one.mp ((hF ⊥).trans Subgroup.card_bot), ?_⟩
  intro U hU
  have hkpos : 0 < k U := by
    by_contra! h
    exact hU (Subgroup.card_eq_one.mp (by rw [hc U, Nat.eq_zero_of_le_zero h, pow_zero]))
  have hbp : 0 < b := hkpos.trans_le (hk U)
  change Function.Surjective (χ.comp (F U).subtype)
  rw [show χ = elementary_coordinate ⟨0, hbp⟩ from dif_pos hbp]
  exact elementary_initial_coordinates_eval_surjective (hk U) hkpos

private theorem card_prod_bot {A T : Type*} [Group A] [Group T] (L : Subgroup A) :
    Nat.card (L.prod (⊥ : Subgroup T)) = Nat.card L := by
  rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Subgroup.card_bot, mul_one]

open Classical in
/-- Replacing the cyclic factor of an elementary product by a coordinate
space preserves subgroup orders and whether projection is nontrivial. -/
theorem elementary_replace_cyclic_projection {p b : ℕ} [Fact p.Prime] {A Q : Type*}
    [CommGroup A] [CommGroup Q] [Finite A] [Finite Q] [IsCyclic Q]
    (hexp : ∀ a : A, a ^ p = 1) (hQ : Nat.card Q = p ^ b) :
    ∃ (χ : Multiplicative (Fin b → ZMod p) →* Multiplicative (ZMod p))
      (e : Subgroup (A × Q) ↪ Subgroup (A × Multiplicative (Fin b → ZMod p))),
        ∀ J, Nat.card (e J) = Nat.card J ∧
          ((e J).map (χ.comp (MonoidHom.snd _ _)) = ⊥ ↔ J.map (MonoidHom.snd _ _) = ⊥) := by
  classical
  obtain ⟨χ, η, hη, hBot, hSurj⟩ := exists_elementary_projection_flag hQ
  let V := Multiplicative (Fin b → ZMod p)
  let f := MonoidHom.snd A Q
  let g := MonoidHom.snd A V
  let Ls := {L : Subgroup (A × Q) // (⊥ : Subgroup (A × Q)) ≤ L ∧ L ≤ f.ker}
  let l (L : Ls) := L.val.comap (MonoidHom.inl A Q)
  have hl (L : Ls) : (l L).prod (⊥ : Subgroup Q) = L.val :=
    (inf_snd_ker_eq_prod_bot L.val).symm.trans (inf_eq_left.mpr L.property.2)
  let k (L : Ls) : {M : Subgroup (A × V) // M ≤ g.ker} :=
    ⟨(l L).prod ⊥, fun _ hx => Subgroup.mem_bot.mp hx.2⟩
  have hki : Function.Injective k := by
    intro L M he
    have hh : (l L).prod (⊥ : Subgroup V) = (l M).prod ⊥ := congrArg Subtype.val he
    have hLM : l L = l M := by
      ext x
      have hh₁ (N : Ls) : (x, (1 : V)) ∈ (l N).prod (⊥ : Subgroup V) ↔ x ∈ l N :=
        ⟨fun h => h.1, fun h => ⟨h, Subgroup.one_mem _⟩⟩
      rw [← hh₁ L, ← hh₁ M, hh]
    exact Subtype.ext ((hl L).symm.trans ((congrArg (fun U : Subgroup A => U.prod (⊥ : Subgroup Q)) hLM).trans (hl M)))
  have hk (L : Ls) : Nat.card (k L).val = (⊥ : Subgroup (A × Q)).relIndex L.val := by
    rw [Subgroup.relIndex_bot_left, ← hl L]
    exact (card_prod_bot (T := V) (l L)).trans (card_prod_bot (T := Q) (l L)).symm
  have hcard (L : Ls) (U : Subgroup Q) :
      Nat.card {J : Subgroup (A × Q) // J ⊓ f.ker = L.val ∧ J.map f = U} ≤
        Nat.card {J : Subgroup (A × V) // J ⊓ g.ker = (k L).val ∧ J.map g = η U} := by
    by_cases h : U = ⊥
    · subst U
      rw [hBot, trivial_image_fiber_card f L.val L.property.2,
        trivial_image_fiber_card g (k L).val (k L).property]
    · obtain ⟨z, rfl⟩ := U.isCyclic_iff_exists_zpowers_eq_top.mp inferInstance
      have ht := product_fiber_card_le_of_surjective_prime_character
        hexp (l L) z χ (η (Subgroup.zpowers z)) (hSurj _ h)
      simpa only [hl L] using ht
  obtain ⟨emb, he⟩ := projection_fiber_embedding f g (⊥ : Subgroup (A × Q)) bot_le
    ⟨k, hki⟩ η hk hη hcard
  let eSub : Subgroup (A × Q) ↪ {J : Subgroup (A × Q) // (⊥ : Subgroup (A × Q)) ≤ J} :=
    (Equiv.subtypeUnivEquiv fun _ => bot_le).symm.toEmbedding
  refine ⟨χ, eSub.trans emb, ?_⟩
  intro J
  have hr := he (eSub J)
  refine ⟨hr.1.trans (Subgroup.relIndex_bot_left J), ?_⟩
  change (emb (eSub J)).map (χ.comp g) = ⊥ ↔ J.map f = ⊥
  rw [← Subgroup.map_map, hr.2]
  change (η (J.map f)).map χ = ⊥ ↔ J.map f = ⊥
  by_cases h : J.map f = ⊥
  · simp [h, hBot]
  · have hh := MonoidHom.range_eq_top.mpr (hSurj _ h)
    rw [MonoidHom.range_comp, Subgroup.range_subtype] at hh
    have hn : (⊤ : Subgroup (Multiplicative (ZMod p))) ≠ ⊥ := top_ne_bot
    rw [hh]
    exact iff_of_false hn h

/-- A nontrivial finite group of prime-power order contains a copy of the
additive prime field. -/
theorem exists_prime_line_embedding {p b : ℕ} [Fact p.Prime] {Q : Type*}
    [Group Q] [Finite Q] (hQ : Nat.card Q = p ^ b) (hb : b ≠ 0) :
    ∃ θ : Multiplicative (ZMod p) →* Q, Function.Injective θ := by
  have hd : p ∣ Nat.card Q := hQ.symm ▸ dvd_pow_self p hb
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hd
  let e : Multiplicative (ZMod p) ≃* Subgroup.zpowers z :=
    mulEquivOfPrimeCardEq ((Nat.card_eq_fintype_card (α := ZMod p)).trans (ZMod.card p))
      (by rw [Nat.card_zpowers, hz])
  exact ⟨(Subgroup.zpowers z).subtype.comp e.toMonoidHom, Subtype.coe_injective.comp e.injective⟩

open Classical in
/-- The coprime cyclic layer above a prime-power interval admits a comparison
with an elementary abelian acting group and one action for every rank weight. -/
theorem lift_coprime_prime_layer_over_elementary {E G : Type} [Group E] [Group G]
    [Finite E] [Finite G] {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (S : GroupExtension (Multiplicative (ZMod q)) E G) (B : Subgroup E)
    [Fintype {K : Subgroup E // B ≤ K}]
    (hd : Disjoint B S.rightHom.ker) {a : ℕ} (hi : (B.map S.rightHom).index = p ^ a) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Finite V) (_ : Module (ZMod p) V)
      (ψ : Multiplicative V →* MulAut (Multiplicative (ZMod q))),
      let Δ := Multiplicative (ZMod q) ⋊[ψ] Multiplicative V
      ∃ _ : Fintype (Subgroup Δ), Nat.card Δ = B.index ∧
        ∀ w : ℕ → ℕ, (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) ≤
          ∑ K : Subgroup Δ, w (Nat.card K) := by
  classical
  let H := B.map S.rightHom
  obtain ⟨Q, _, _, _, b, c, ι, hι, hQ, hsize, e, he⟩ :=
    exists_prime_power_scalar_projection S B hi
  let A := Multiplicative (Fin c → ZMod p)
  let W := Multiplicative (Fin b → ZMod p)
  let V := (Fin c → ZMod p) × (Fin b → ZMod p)
  have hexp (x : A) : x ^ p = 1 := by
    change p • (Multiplicative.toAdd x) = 0
    ext j
    change p • (Multiplicative.toAdd x) j = (0 : ZMod p)
    simp [nsmul_eq_mul]
  obtain ⟨χ, d, hD⟩ := elementary_replace_cyclic_projection hexp hQ
  have hθ : ∃ θ : Multiplicative (ZMod p) →* Q, b = 0 ∨ Function.Injective θ := by
    by_cases hb : b = 0
    · exact ⟨1, Or.inl hb⟩
    · obtain ⟨θ, hθ⟩ := exists_prime_line_embedding hQ hb
      exact ⟨θ, Or.inr hθ⟩
  obtain ⟨θ, ht⟩ := hθ
  let ψ := (ι.comp θ).comp (χ.comp (MonoidHom.snd A W))
  let en := e.trans d
  have hs : Nat.card (A × W) = H.index := by
    have hW : Nat.card W = p ^ b := by
      change Nat.card (Fin b → ZMod p) = p ^ b
      simp [Nat.card_eq_fintype_card, ZMod.card]
    rw [Nat.card_prod, hW, ← hQ, ← Nat.card_prod]
    exact hsize
  have ha (J : {J : Subgroup G // H ≤ J}) :
      ((∀ x ∈ H, quotientConjAction S x = 1) ∧ ∃ x ∈ J.val, quotientConjAction S x ≠ 1) ↔
        ∃ y ∈ en J, ψ y ≠ 1 := by
    rw [← (he J).2, ← subgroup_map_ne_bot_iff_exists]
    change (e J).map (MonoidHom.snd A Q) ≠ ⊥ ↔ (d (e J)).map ψ ≠ ⊥
    rcases ht with hb | ht
    · have htriv (U : Subgroup Q) : U = ⊥ := by
        have h1 : Nat.card Q = 1 := by rw [hQ, hb, pow_zero]
        exact Subgroup.card_eq_one.mp (Nat.dvd_one.mp (h1 ▸ Subgroup.card_subgroup_dvd_card U))
      rw [htriv ((e J).map (MonoidHom.snd A Q))]
      refine iff_of_false (fun h => h rfl) ?_
      apply not_not_intro
      rw [Subgroup.map_eq_bot_iff]
      intro x _
      have hθone (y : Multiplicative (ZMod p)) : θ y = 1 := by
        have hh : θ y ∈ Subgroup.zpowers (θ y) := Subgroup.mem_zpowers _
        rwa [htriv (Subgroup.zpowers (θ y)), Subgroup.mem_bot] at hh
      change ι (θ (χ x.2)) = 1
      rw [hθone, map_one]
    · rw [show (d (e J)).map ψ = ((d (e J)).map (χ.comp (MonoidHom.snd A W))).map (ι.comp θ)
        from (Subgroup.map_map _ _ _).symm]
      have hInjective : Function.Injective (ι.comp θ) := fun _ _ h => ht (hι h)
      exact not_congr (((Subgroup.map_eq_bot_iff_of_injective _ hInjective).trans
        (hD (e J)).2).symm)
  have hr (J : {J : Subgroup G // H ≤ J}) : Nat.card (en J) = H.relIndex J.val :=
    (hD (e J)).1.trans (he J).1
  have hcop : ¬ q ∣ H.index := by
    rw [hi]
    intro h
    rcases (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp h with ⟨k, _, hk⟩
    cases k with
    | zero => exact (Fact.out : q.Prime).ne_one (by simpa using hk)
    | succ k =>
      have hpdiv : p ∣ q := by rw [hk, pow_succ]; exact dvd_mul_left _ _
      exact hpq (((Nat.dvd_prime (Fact.out : q.Prime)).mp hpdiv).resolve_left (Fact.out : p.Prime).ne_one)
  exact ⟨V, inferInstance, inferInstance, inferInstance, ψ,
    lift_coprime_prime_layer_of_action_embedding S B hd hcop ψ en hs hr ha⟩

/-- A quotient tower with cyclic layers of order `p` and a prescribed
terminal case. A prime-index interval also terminates the tower. -/
def HasTwoPrimeLayerTowerEnding (p q : ℕ)
    (terminal : ∀ {G : Type u} [Group G], Subgroup G → Subgroup G → Prop)
    {G : Type u} [Group G] : ℕ → Subgroup G → Prop
  | 0, H => H.index = q
  | n + 1, H => ∃ (N : Subgroup G) (_ : N.Normal),
      ((N ≤ H ∨ Nat.card N = p) ∧ HasTwoPrimeLayerTowerEnding p q terminal n (H.map (QuotientGroup.mk' N))) ∨
        terminal H N

/-- A two-prime tower terminating at an avoided cyclic layer of order `q`. -/
abbrev HasTwoPrimeLayerTower (p q : ℕ) {G : Type*} [Group G] : ℕ → Subgroup G → Prop :=
  HasTwoPrimeLayerTowerEnding p q (fun H N => Nat.card N = q ∧ ¬ N ≤ H)

/-- Reduce a two-prime tower to its prime-index interval, contained
quotients, its avoided cyclic layers and the prescribed terminal case. -/
theorem two_prime_layer_tower_induction_ending {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q)
    (terminal : ∀ {G : Type} [Group G], Subgroup G → Subgroup G → Prop)
    (C : ∀ {G : Type} [Group G] [Finite G] (H : Subgroup G)
      [Fintype {K : Subgroup G // H ≤ K}], Prop)
    (base : ∀ {G : Type} [Group G] [Finite G] (H : Subgroup G)
      [Fintype {K : Subgroup G // H ≤ K}], H.index = q → C H)
    (contained : ∀ {G : Type} [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
      [Fintype {K : Subgroup G // H ≤ K}]
      [Fintype {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J}],
      N ≤ H → C (H.map (QuotientGroup.mk' N)) → C H)
    (liftP : ∀ {E G : Type} [Group E] [Group G] [Finite E] [Finite G]
      (S : GroupExtension (Multiplicative (ZMod p)) E G) (H : Subgroup E)
      [Fintype {K : Subgroup E // H ≤ K}] [Fintype {J : Subgroup G // H.map S.rightHom ≤ J}]
      (a : ℕ), Disjoint H S.rightHom.ker → (H.map S.rightHom).index = p ^ a * q →
        C (H.map S.rightHom) → C H)
    (finish : ∀ {G : Type} [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
      [Fintype {K : Subgroup G // H ≤ K}] (a : ℕ),
      H.index = p ^ a * q → terminal H N → C H)
    {G : Type} [Group G] [Finite G] (H : Subgroup G) [Fintype {K : Subgroup G // H ≤ K}]
    {a : ℕ} (hi : H.index = p ^ a * q) (n : ℕ) (ht : HasTwoPrimeLayerTowerEnding p q terminal n H) : C H := by
  classical
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  induction n generalizing G a with
  | zero => exact base H ht
  | succ n ih =>
    obtain ⟨N, hN, ht⟩ := ht
    let : N.Normal := hN
    let f := QuotientGroup.mk' N
    let L := H.map f
    let iL : Fintype {K : Subgroup (G ⧸ N) // L ≤ K} := Fintype.ofFinite _
    rcases ht with ⟨hN, hTower⟩ | hTerm
    · by_cases hNH : N ≤ H
      · have hk : f.ker ≤ H := (QuotientGroup.ker_mk' N).symm ▸ hNH
        have hIndex : L.index = H.index := H.index_map_eq (QuotientGroup.mk'_surjective N) hk
        exact contained H N hNH (ih L (hIndex.trans hi) hTower)
      · have hcard := hN.resolve_left hNH
        let S := primeCyclicQuotientExtension N hp hcard
        have hd : Disjoint H S.rightHom.ker := (QuotientGroup.ker_mk' N).symm ▸
          disjoint_avoided_prime_kernel H N hp hcard hNH
        let : Fintype {J : Subgroup (G ⧸ N) // H.map S.rightHom ≤ J} := iL
        have hIndex := extension_disjoint_bottom_index S H hd
        change H.index = L.index * Nat.card (ZMod p) at hIndex
        rw [hi, Nat.card_eq_fintype_card, ZMod.card] at hIndex
        cases a with
        | zero =>
          rw [pow_zero, one_mul] at hIndex
          have hpdiv : p ∣ q := hIndex.symm ▸ dvd_mul_left _ _
          exact (hpq (((Nat.dvd_prime hq).mp hpdiv).resolve_left hp.ne_one)).elim
        | succ a =>
          have hL : L.index = p ^ a * q := by
            apply Nat.eq_of_mul_eq_mul_right hp.pos
            simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hIndex.symm
          exact liftP S H a hd hL (ih L hL hTower)
    · exact finish H N a hi hTerm

/-- An avoided cyclic terminal layer has prime-power quotient index. -/
theorem two_prime_cyclic_terminal_extension {G : Type} [Group G] [Finite G]
    {p q : ℕ} [Fact q.Prime] (H N : Subgroup G) [N.Normal]
    {a : ℕ} (hi : H.index = p ^ a * q) (hN : Nat.card N = q) (havoid : ¬ N ≤ H) :
    ∃ S : GroupExtension (Multiplicative (ZMod q)) G (G ⧸ N),
      Disjoint H S.rightHom.ker ∧ (H.map S.rightHom).index = p ^ a := by
  have hq : q.Prime := Fact.out
  let L := H.map (QuotientGroup.mk' N)
  let S := primeCyclicQuotientExtension N hq hN
  have hd : Disjoint H S.rightHom.ker := (QuotientGroup.ker_mk' N).symm ▸
    disjoint_avoided_prime_kernel H N hq hN havoid
  have hIndex := extension_disjoint_bottom_index S H hd
  change H.index = L.index * Nat.card (ZMod q) at hIndex
  rw [hi, Nat.card_eq_fintype_card, ZMod.card] at hIndex
  exact ⟨S, hd, Nat.eq_of_mul_eq_mul_right hq.pos hIndex.symm⟩

/-- Reduce a two-prime tower to its prime-index interval, contained
quotients, and its two kinds of avoided cyclic extensions. -/
theorem two_prime_layer_tower_induction {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q)
    (C : ∀ {G : Type} [Group G] [Finite G] (H : Subgroup G)
      [Fintype {K : Subgroup G // H ≤ K}], Prop)
    (base : ∀ {G : Type} [Group G] [Finite G] (H : Subgroup G)
      [Fintype {K : Subgroup G // H ≤ K}], H.index = q → C H)
    (contained : ∀ {G : Type} [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
      [Fintype {K : Subgroup G // H ≤ K}]
      [Fintype {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J}],
      N ≤ H → C (H.map (QuotientGroup.mk' N)) → C H)
    (liftP : ∀ {E G : Type} [Group E] [Group G] [Finite E] [Finite G]
      (S : GroupExtension (Multiplicative (ZMod p)) E G) (H : Subgroup E)
      [Fintype {K : Subgroup E // H ≤ K}] [Fintype {J : Subgroup G // H.map S.rightHom ≤ J}]
      (a : ℕ), Disjoint H S.rightHom.ker → (H.map S.rightHom).index = p ^ a * q →
        C (H.map S.rightHom) → C H)
    (liftQ : ∀ {E G : Type} [Group E] [Group G] [Finite E] [Finite G]
      (S : GroupExtension (Multiplicative (ZMod q)) E G) (H : Subgroup E)
      [Fintype {K : Subgroup E // H ≤ K}]
      (a : ℕ), Disjoint H S.rightHom.ker → (H.map S.rightHom).index = p ^ a → C H)
    {G : Type} [Group G] [Finite G] (H : Subgroup G) [Fintype {K : Subgroup G // H ≤ K}]
    {a : ℕ} (hi : H.index = p ^ a * q) (n : ℕ) (ht : HasTwoPrimeLayerTower p q n H) : C H := by
  refine two_prime_layer_tower_induction_ending hpq (fun H N => Nat.card N = q ∧ ¬ N ≤ H)
    C base contained liftP ?_ H hi n ht
  intro G _ _ H N _ _ a hi hTerm
  obtain ⟨hN, havoid⟩ := hTerm
  obtain ⟨S, hd, hL⟩ := two_prime_cyclic_terminal_extension H N hi hN havoid
  exact liftQ S H a hd hL

open Classical in
/-- A comparison with one model for every relative-rank weight. -/
def TwoPrimeElementaryModel {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {G : Type} [Group G] (H : Subgroup G)
    [Fintype {K : Subgroup G // H ≤ K}] : Prop :=
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Finite V) (_ : Module (ZMod p) V)
      (ψ : Multiplicative V →* MulAut (Multiplicative (ZMod q))),
      let Δ := Multiplicative (ZMod q) ⋊[ψ] Multiplicative V
      ∃ _ : Fintype (Subgroup Δ), Nat.card Δ = H.index ∧
        ∀ w : ℕ → ℕ, (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) ≤
          ∑ K : Subgroup Δ, w (Nat.card K)

open Classical in
/-- When `q` cannot act on a prime line of order `p`, all cyclic layers in
the two-prime tower compare with a single q-by-elementary group. -/
theorem two_prime_tower_coprime_by_elementary_ending {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (hq : ¬ q ∣ p - 1)
    (terminal : ∀ {G : Type} [Group G], Subgroup G → Subgroup G → Prop)
    (finish : ∀ {G : Type} [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
      [Fintype {K : Subgroup G // H ≤ K}] (a : ℕ),
      H.index = p ^ a * q → terminal H N → TwoPrimeElementaryModel (p := p) (q := q) H) {G : Type} [Group G] [Finite G]
    (H : Subgroup G) [Fintype {K : Subgroup G // H ≤ K}]
    {a : ℕ} (hi : H.index = p ^ a * q) (n : ℕ) (ht : HasTwoPrimeLayerTowerEnding p q terminal n H) : TwoPrimeElementaryModel (p := p) (q := q) H := by
  classical
  refine two_prime_layer_tower_induction_ending hpq terminal (TwoPrimeElementaryModel (p := p) (q := q)) ?_ ?_ ?_ finish H hi n ht
  · intro G _ _ H _ hIdx
    let ψ : Multiplicative (PUnit : Type) →* MulAut (Multiplicative (ZMod q)) := 1
    let Δ := Multiplicative (ZMod q) ⋊[ψ] Multiplicative (PUnit : Type)
    let : Finite Δ := Finite.of_equiv _ SemidirectProduct.equivProd.symm
    let iΔ : Fintype (Subgroup Δ) := Fintype.ofFinite _
    have hsize : Nat.card Δ = H.index := by
      rw [hIdx, Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod,
        Nat.card_unique (α := Multiplicative (PUnit : Type)), mul_one]
      exact (Nat.card_eq_fintype_card (α := ZMod q)).trans (ZMod.card q)
    exact ⟨PUnit, inferInstance, inferInstance, inferInstance, ψ, iΔ, hsize,
      fun w => (prime_index_weighted_comparison H (by rw [hIdx]; exact Fact.out) hsize w).le⟩
  · intro G _ _ H N _ _ _ hNH h
    obtain ⟨V, _, _, _, ψ, i, hs, hw⟩ := h
    have hk : (QuotientGroup.mk' N).ker ≤ H := (QuotientGroup.ker_mk' N).symm ▸ hNH
    have hIndex := H.index_map_eq (QuotientGroup.mk'_surjective N) hk
    exact ⟨V, inferInstance, inferInstance, inferInstance, ψ, i, hs.trans hIndex,
      fun w => (weighted_relIndex_sum_map_of_ker_le H (QuotientGroup.mk' N)
        (QuotientGroup.mk'_surjective N) hk w).trans_le (hw w)⟩
  · intro E G _ _ _ _ S H _ _ a hd hL h
    obtain ⟨V, _, _, _, ψ, i, hs, hw⟩ := h
    obtain ⟨j, hsize, hall⟩ :=
      lift_repeated_prime_over_coprime_by_elementary hpq hq S H hd hL ψ hs hw
    exact ⟨ZMod p × V, inferInstance, inferInstance, inferInstance, _, j, hsize, hall⟩

open Classical in
/-- When `q` cannot act on a prime line of order `p`, all cyclic layers in
the two-prime tower compare with a single q-by-elementary group. -/
theorem two_prime_tower_coprime_by_elementary {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (hq : ¬ q ∣ p - 1) {G : Type} [Group G] [Finite G]
    (H : Subgroup G) [Fintype {K : Subgroup G // H ≤ K}]
    {a : ℕ} (hi : H.index = p ^ a * q) (n : ℕ) (ht : HasTwoPrimeLayerTower p q n H) : TwoPrimeElementaryModel (p := p) (q := q) H := by
  refine two_prime_tower_coprime_by_elementary_ending hpq hq (fun H N => Nat.card N = q ∧ ¬ N ≤ H) ?_ H hi n ht
  intro G _ _ H N _ _ a hi hTerm
  obtain ⟨hN, havoid⟩ := hTerm
  obtain ⟨S, hd, hL⟩ := two_prime_cyclic_terminal_extension H N hi hN havoid
  exact lift_coprime_prime_layer_over_elementary hpq S H hd hL

open Classical in
/-- If the repeated prime cannot act on the coprime line, the coprime layer
above a prime-power interval also admits any prescribed scalar complement
model on its elementary abelian part. -/
theorem lift_coprime_layer_to_prime_complement {E G : Type}
    [Group E] [Group G] [Finite E] [Finite G] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (hp : ¬ p ∣ q - 1)
    (S : GroupExtension (Multiplicative (ZMod q)) E G) (B : Subgroup E)
    [Fintype {K : Subgroup E // B ≤ K}]
    (hd : Disjoint B S.rightHom.ker) {a : ℕ} (hi : (B.map S.rightHom).index = p ^ a)
    (χ : Multiplicative (ZMod q) →* (ZMod p)ˣ) :
    let V := Fin a → ZMod p
    let Δ := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] Multiplicative (ZMod q)
    ∃ _ : Fintype (Subgroup Δ), Nat.card Δ = B.index ∧
      ∀ w : ℕ → ℕ, (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) ≤
        ∑ K : Subgroup Δ, w (Nat.card K) := by
  classical
  let H := B.map S.rightHom
  let : Fintype {J : Subgroup G // H ≤ J} := Fintype.ofFinite _
  let V := Fin a → ZMod p
  let A := Multiplicative V
  let T := Multiplicative (ZMod q)
  let Δ := A ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
  let : Finite Δ := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Fintype (Subgroup Δ) := Fintype.ofFinite _
  let iAT : Fintype (Subgroup (A × T)) := Fintype.ofFinite _
  let : Fintype (Subgroup A) := Fintype.ofFinite _
  let P := T × A
  let iP : Fintype (Subgroup P) := Fintype.ofFinite _
  have hT : Nat.card T = q := (Nat.card_eq_fintype_card (α := ZMod q)).trans (ZMod.card q)
  have hc : p.Coprime (Nat.card T) := hT.symm ▸ (Nat.coprime_primes Fact.out Fact.out).mpr hpq
  have hc' : ¬ q ∣ H.index := by
    rw [hi]
    exact (Fact.out : q.Prime).coprime_iff_not_dvd.mp ((hT ▸ hc).symm.pow_right a)
  have hsizeA : Nat.card A = H.index := by
    rw [hi]
    change Nat.card (Fin a → ZMod p) = p ^ a
    simp [Nat.card_eq_fintype_card, ZMod.card]
  have hprod : quotientConjAction S = 1 ∨ ∃ b ∈ H, quotientConjAction S b ≠ 1 := by
    by_cases h : ∃ b ∈ H, quotientConjAction S b ≠ 1
    · exact Or.inr h
    · left
      let ρ := linearizeZModAction q (quotientConjAction S)
      have hk : H ≤ ρ.rangeRestrict.ker := by
        intro x hx
        apply Subtype.ext
        exact (linearized_quotientConjAction_eq_one S x).mpr (by
          by_contra hn
          exact h ⟨x, hx, hn⟩)
      have hdiv := Subgroup.index_dvd_of_le hk
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr ρ.rangeRestrict_surjective,
        Subgroup.card_top, hi] at hdiv
      have hp' : p.Coprime (q - 1) := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp
      have hcard := Nat.eq_one_of_dvd_coprimes (hp'.pow_left a) hdiv (prime_scalar_image_dvd_units ρ)
      have he := MonoidHom.range_eq_bot_iff.mp (Subgroup.card_eq_one.mp hcard)
      ext x v
      have hh : ρ x = 1 := DFunLike.congr_fun he x
      rw [(linearized_quotientConjAction_eq_one S x).mp hh]
      rfl
  obtain ⟨e, he⟩ := prime_power_interval_rank_embedding H hi
  obtain ⟨d, hD⟩ := scalar_semidirect_subgroup_rank_embedding (V := V) χ hc
  have hsizeΔ : Nat.card Δ = B.index := by
    rw [extension_disjoint_bottom_index S B hd, Nat.card_congr SemidirectProduct.equivProd,
      Nat.card_prod, hsizeA]
  refine ⟨inferInstance, hsizeΔ, ?_⟩
  intro w
  let w' (r : ℕ) := w (q * r) + w r
  have hsum : (∑ J : {J : Subgroup G // H ≤ J}, w' (H.relIndex J.val)) ≤
      ∑ J : Subgroup A, w' (Nat.card J) := by
    have hh : (∑ J : {J : Subgroup G // H ≤ J}, w' (Nat.card (e J))) ≤
        ∑ J : Subgroup A, w' (Nat.card J) := by
      rw [← Finset.sum_map Finset.univ e (fun J : Subgroup A => w' (Nat.card J))]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    simpa only [he] using hh
  obtain ⟨j, _, hP⟩ := lift_scalar_rank_weight_product S B hd hprod hc' hsizeA w hsum
  have hu : @Finset.univ (Subgroup P) j = @Finset.univ (Subgroup P) iP := by
    ext K
    simp
  rw [hu] at hP
  have hΔ : (∑ K : Subgroup (A × T), w (Nat.card K)) ≤ ∑ K : Subgroup Δ, w (Nat.card K) := by
    have hh : (∑ K : Subgroup (A × T), w (Nat.card (d K))) ≤ ∑ K : Subgroup Δ, w (Nat.card K) := by
      rw [← Finset.sum_map Finset.univ d (fun K : Subgroup Δ => w (Nat.card K))]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    simpa only [hD] using hh
  have hswap := @weighted_subgroup_sum_mulEquiv P (A × T) _ _ iP iAT MulEquiv.prodComm w
  exact (hP.trans_eq hswap).trans hΔ

open Classical in
/-- A comparison with one model for every relative-rank weight. -/
def TwoPrimeScalarComplementModel {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (χ : Multiplicative (ZMod q) →* (ZMod p)ˣ) {G : Type} [Group G] (H : Subgroup G)
    [Fintype {K : Subgroup G // H ≤ K}] : Prop :=
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Finite V) (_ : Module (ZMod p) V),
      let Δ := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] Multiplicative (ZMod q)
      ∃ _ : Fintype (Subgroup Δ), Nat.card Δ = H.index ∧
        ∀ w : ℕ → ℕ, (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) ≤
          ∑ K : Subgroup Δ, w (Nat.card K)

open Classical in
/-- When the repeated prime cannot act on the coprime line, the entire
two-prime tower compares with one matched scalar complement model. -/
theorem two_prime_tower_prime_complement_ending {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (χ : Multiplicative (ZMod q) →* (ZMod p)ˣ)
    (hχ : Nat.card χ.range = if q ∣ p - 1 then q else 1)
    (terminal : ∀ {G : Type} [Group G], Subgroup G → Subgroup G → Prop)
    (finish : ∀ {G : Type} [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
      [Fintype {K : Subgroup G // H ≤ K}] (a : ℕ),
      H.index = p ^ a * q → terminal H N → TwoPrimeScalarComplementModel χ H) {G : Type} [Group G] [Finite G]
    (H : Subgroup G) [Fintype {K : Subgroup G // H ≤ K}]
    {a : ℕ} (hi : H.index = p ^ a * q) (n : ℕ) (ht : HasTwoPrimeLayerTowerEnding p q terminal n H) : TwoPrimeScalarComplementModel χ H := by
  classical
  refine two_prime_layer_tower_induction_ending hpq terminal (TwoPrimeScalarComplementModel χ) ?_ ?_ ?_ finish H hi n ht
  · intro G _ _ H _ hIdx
    obtain ⟨i, hs, hw⟩ := prime_index_scalar_model_base (V := (PUnit : Type)) H hIdx χ
    exact ⟨PUnit, inferInstance, inferInstance, inferInstance, i, hs, fun w => (hw w).le⟩
  · intro G _ _ H N _ _ _ hNH h
    obtain ⟨V, _, _, _, i, hs, hw⟩ := h
    have hk : (QuotientGroup.mk' N).ker ≤ H := (QuotientGroup.ker_mk' N).symm ▸ hNH
    have hIndex := H.index_map_eq (QuotientGroup.mk'_surjective N) hk
    exact ⟨V, inferInstance, inferInstance, inferInstance, i, hs.trans hIndex,
      fun w => (weighted_relIndex_sum_map_of_ker_le H (QuotientGroup.mk' N)
        (QuotientGroup.mk'_surjective N) hk w).trans_le (hw w)⟩
  · intro E G _ _ _ _ S H _ _ a hd hL h
    obtain ⟨V, _, _, _, i, hs, hw⟩ := h
    let Δ := Multiplicative (ZMod p × V) ⋊[linearActionMulAut (scalarActionOfUnits χ)] Multiplicative (ZMod q)
    let : Finite Δ := Finite.of_equiv _ SemidirectProduct.equivProd.symm
    let iΔ : Fintype (Subgroup Δ) := Fintype.ofFinite _
    have hLift (w : ℕ → ℕ) := lift_repeated_prime_layer_prime_complement
      (V := V) S H hd hL hpq χ hχ w hs (hw (scalarPrimePartRankWeight p (Nat.card χ.range) w))
    have hSize : Nat.card Δ = H.index := by
      obtain ⟨_, hs, _⟩ := hLift (fun _ => 0)
      exact hs
    refine ⟨ZMod p × V, inferInstance, inferInstance, inferInstance, iΔ, hSize, ?_⟩
    intro w
    obtain ⟨j, _, hj⟩ := hLift w
    have hu : @Finset.univ (Subgroup Δ) j = @Finset.univ (Subgroup Δ) iΔ := by
      ext K
      simp
    rwa [hu] at hj

open Classical in
/-- When the repeated prime cannot act on the coprime line, the entire
two-prime tower compares with one matched scalar complement model. -/
theorem two_prime_tower_prime_complement {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (hp : ¬ p ∣ q - 1) (χ : Multiplicative (ZMod q) →* (ZMod p)ˣ)
    (hχ : Nat.card χ.range = if q ∣ p - 1 then q else 1) {G : Type} [Group G] [Finite G]
    (H : Subgroup G) [Fintype {K : Subgroup G // H ≤ K}]
    {a : ℕ} (hi : H.index = p ^ a * q) (n : ℕ) (ht : HasTwoPrimeLayerTower p q n H) : TwoPrimeScalarComplementModel χ H := by
  refine two_prime_tower_prime_complement_ending hpq χ hχ (fun H N => Nat.card N = q ∧ ¬ N ≤ H) ?_ H hi n ht
  intro G _ _ H N _ _ a hi hTerm
  obtain ⟨hN, havoid⟩ := hTerm
  obtain ⟨S, hd, hL⟩ := two_prime_cyclic_terminal_extension H N hi hN havoid
  exact ⟨Fin a → ZMod p, inferInstance, inferInstance, inferInstance,
    lift_coprime_layer_to_prime_complement hpq hp S H hd hL χ⟩

/-- The two primes cannot both divide the other prime's predecessor. -/
theorem prime_not_dvd_pred_of_dvd_pred {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : q ∣ p - 1) : ¬ p ∣ q - 1 := by
  intro hd
  have hqp := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) h
  have hpq := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hd
  have h₁ : q < p := hqp.trans_lt (Nat.sub_lt hp.pos (by decide))
  have h₂ : p < q := hpq.trans_lt (Nat.sub_lt hq.pos (by decide))
  exact (not_lt_of_ge h₁.le) h₂

open Classical in
/-- Every two-prime cyclic-layer tower has one order-matched comparison
group that bounds every relative-rank weight. -/
theorem two_prime_layer_tower_weighted_comparison {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) {G : Type} [Group G] [Finite G]
    (H : Subgroup G) [Fintype {K : Subgroup G // H ≤ K}]
    {a : ℕ} (hi : H.index = p ^ a * q) (n : ℕ) (ht : HasTwoPrimeLayerTower p q n H) :
    ∃ (Δ : Type) (_ : Group Δ) (_ : Fintype (Subgroup Δ)), Nat.card Δ = H.index ∧
      ∀ w : ℕ → ℕ, (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) ≤
        ∑ K : Subgroup Δ, w (Nat.card K) := by
  classical
  by_cases h : q ∣ p - 1
  · have hp := prime_not_dvd_pred_of_dvd_pred Fact.out Fact.out h
    obtain ⟨χ, hχ⟩ := exists_prime_complement_character (p := p) (q := q)
    obtain ⟨V, _, _, _, ft, hs, hw⟩ := two_prime_tower_prime_complement hpq hp χ hχ H hi n ht
    exact ⟨_, inferInstance, ft, hs, hw⟩
  · obtain ⟨V, _, _, _, ψ, ft, hs, hw⟩ := two_prime_tower_coprime_by_elementary hpq h H hi n ht
    exact ⟨_, inferInstance, ft, hs, hw⟩

/-- A series of cyclic prime quotients ending in the trivial group. -/
def HasPrimeCyclicQuotientSeries (G : Type*) [Group G] : ℕ → Prop
  | 0 => Nat.card G = 1
  | n + 1 => ∃ (N : Subgroup G) (_ : N.Normal) (r : ℕ),
      r.Prime ∧ Nat.card N = r ∧ HasPrimeCyclicQuotientSeries (G ⧸ N) n

/-- A cyclic prime series supplies the two-prime tower for any interval of
index `p^a q`. Layers of other primes must lie in the current bottom. -/
theorem exists_two_prime_layer_tower_of_series {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    {a : ℕ} (hi : H.index = p ^ a * q) (n : ℕ) (ht : HasPrimeCyclicQuotientSeries G n) :
    ∃ k : ℕ, HasTwoPrimeLayerTower p q k H := by
  induction n generalizing G a with
  | zero =>
    have hcard : Nat.card G = 1 := ht
    have hIndex := H.index_dvd_card
    rw [hi, hcard] at hIndex
    exact (hq.not_dvd_one ((dvd_mul_left q (p ^ a)).trans hIndex)).elim
  | succ n ih =>
    by_cases hIdx : H.index = q
    · exact ⟨0, hIdx⟩
    obtain ⟨N, hN, r, hr, hcard, hseries⟩ := ht
    let : N.Normal := hN
    let f := QuotientGroup.mk' N
    let L := H.map f
    by_cases hNH : N ≤ H
    · have hk : f.ker ≤ H := (QuotientGroup.ker_mk' N).symm ▸ hNH
      have hInd : L.index = p ^ a * q := (H.index_map_eq (QuotientGroup.mk'_surjective N) hk).trans hi
      obtain ⟨k, hk⟩ := ih L hInd hseries
      exact ⟨k + 1, N, hN, Or.inl ⟨Or.inl hNH, hk⟩⟩
    · let S := primeCyclicQuotientExtension N hr hcard
      have hd : Disjoint H S.rightHom.ker := (QuotientGroup.ker_mk' N).symm ▸
        disjoint_avoided_prime_kernel H N hr hcard hNH
      have hInd := extension_disjoint_bottom_index S H hd
      change H.index = L.index * Nat.card (ZMod r) at hInd
      let : Fact r.Prime := ⟨hr⟩
      rw [hi, Nat.card_eq_fintype_card, ZMod.card] at hInd
      have hdiv : r ∣ p ^ a * q := hInd.symm ▸ dvd_mul_left _ _
      rcases hr.dvd_mul.mp hdiv with hP | hQ
      · have hrp := ((Nat.dvd_prime hp).mp (hr.dvd_of_dvd_pow hP)).resolve_left hr.ne_one
        rw [hrp] at hInd
        cases a with
        | zero => exact (hIdx (hi.trans (by simp))).elim
        | succ a =>
          have hL : L.index = p ^ a * q := by
            apply Nat.eq_of_mul_eq_mul_right hp.pos
            simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hInd.symm
          obtain ⟨k, hk⟩ := ih L hL hseries
          exact ⟨k + 1, N, hN, Or.inl ⟨Or.inr (hcard.trans hrp), hk⟩⟩
      · have hrq := ((Nat.dvd_prime hq).mp hQ).resolve_left hr.ne_one
        exact ⟨1, N, hN, Or.inr ⟨hcard.trans hrq, hNH⟩⟩

/-- A prime-cyclic series supplies the subgroup comparison at index `p^a q`. -/
theorem two_prime_interval_comparison_of_series {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) {G : Type} [Group G] [Finite G]
    (H : Subgroup G) {a : ℕ} (hi : H.index = p ^ a * q)
    (n : ℕ) (ht : HasPrimeCyclicQuotientSeries G n) :
    ∃ (Δ : Type) (_ : Group Δ), Nat.card Δ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Δ) := by
  classical
  let : Fintype {K : Subgroup G // H ≤ K} := Fintype.ofFinite _
  obtain ⟨k, hk⟩ := exists_two_prime_layer_tower_of_series Fact.out Fact.out H hi n ht
  obtain ⟨Δ, _, _, hs, hw⟩ := two_prime_layer_tower_weighted_comparison hpq H hi k hk
  refine ⟨Δ, inferInstance, hs, ?_⟩
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Nat.card_eq_fintype_card, Nat.cast_id] using hw (fun _ => 1)

end LeftToSolve.MO242299
