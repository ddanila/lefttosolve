import ScalarCoprimeDegree

namespace LeftToSolve.MO242299

universe u v

/-- The rank of a projection graph is the sum of its horizontal image
and vertical intersection ranks. -/
theorem finrank_submoduleProjectionGraph {F A W : Type*}
    [Field F] [AddCommGroup A] [Module F A] [AddCommGroup W] [Module F W]
    [Module.Finite F A] [Module.Finite F W]
    (D : Submodule F A) (Q : Submodule F W) (f : D →ₗ[F] W ⧸ Q) :
    Module.finrank F (submoduleProjectionGraph D Q f) = Module.finrank F D + Module.finrank F Q := by
  let S := submoduleProjectionGraph D Q f
  let g := (LinearMap.fst F A W).comp S.subtype
  have hr : g.range = D := by
    change ((LinearMap.fst F A W).comp S.subtype).range = D
    rw [LinearMap.range_comp, Submodule.range_subtype]
    exact submoduleProjectionGraph_map_fst D Q f
  have hk : g.ker.map S.subtype = Q.map (LinearMap.inr F A W) := by
    change (((LinearMap.fst F A W).comp S.subtype).ker).map S.subtype = _
    rw [LinearMap.ker_comp, Submodule.map_comap_eq, Submodule.range_subtype, LinearMap.ker_fst,
      ← submoduleProjectionGraph_comap_inr D Q f, Submodule.map_comap_eq, inf_comm]
  have hi : Function.Injective (LinearMap.inr F A W) := fun x y h => congrArg Prod.snd h
  have he := (Submodule.equivMapOfInjective S.subtype S.subtype_injective g.ker).finrank_eq
  rw [hk, ← (Submodule.equivMapOfInjective (LinearMap.inr F A W) hi Q).finrank_eq] at he
  have hh := LinearMap.finrank_range_add_finrank_ker g
  rw [hr, he] at hh
  exact hh.symm

open Classical in
/-- Each graph contributes the codimension weight of its image and
intersection, independently of the choice of graph map. -/
theorem sum_weighted_projection_graphs_le_scalar_weight {A W : Type*}
    [AddCommGroup A] [Finite A] [AddCommGroup W] [Finite W]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) A] [Module (ZMod p) W]
    [Fintype (Submodule (ZMod p) A)] [Fintype (Submodule (ZMod p) W)]
    [Fintype (Submodule (ZMod p) (A × W))] :
    (∑ D : Submodule (ZMod p) A, ∑ Q : Submodule (ZMod p) W,
      p ^ (Module.finrank (ZMod p) D * Module.finrank (ZMod p) (W ⧸ Q)) *
      (p ^ (Module.finrank (ZMod p) A - Module.finrank (ZMod p) D) *
       p ^ (Module.finrank (ZMod p) W - Module.finrank (ZMod p) Q))) ≤
      ∑ S : Submodule (ZMod p) (A × W), p ^ (Module.finrank (ZMod p) (A × W) - Module.finrank (ZMod p) S) := by
  let F := ZMod p
  let (Q : Submodule F W) : Finite (W ⧸ Q) := Finite.of_surjective Q.mkQ Q.mkQ_surjective
  let (D : Submodule F A) (Q : Submodule F W) : Finite (D →ₗ[F] W ⧸ Q) :=
    Finite.of_injective (fun f => (f : D → W ⧸ Q)) DFunLike.coe_injective
  let (D : Submodule F A) (Q : Submodule F W) : Fintype (D →ₗ[F] W ⧸ Q) := Fintype.ofFinite _
  let I := Σ D : Submodule F A, Σ Q : Submodule F W, D →ₗ[F] W ⧸ Q
  let g (t : I) := submoduleProjectionGraph t.1 t.2.1 t.2.2
  let w (S : Submodule F (A × W)) := p ^ (Module.finrank F (A × W) - Module.finrank F S)
  have hg : Function.Injective g := submoduleProjectionGraph_injective
  have hcard (D : Submodule F A) (Q : Submodule F W) :
      Nat.card (D →ₗ[F] W ⧸ Q) = p ^ (Module.finrank F D * Module.finrank F (W ⧸ Q)) := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod, Module.finrank_linearMap]
  have hweight (D : Submodule F A) (Q : Submodule F W) (f : D →ₗ[F] W ⧸ Q) :
      w (submoduleProjectionGraph D Q f) =
        p ^ (Module.finrank F A - Module.finrank F D) *
        p ^ (Module.finrank F W - Module.finrank F Q) := by
    dsimp [w]
    rw [Module.finrank_prod, finrank_submoduleProjectionGraph, ← pow_add]
    have hD : Module.finrank F D ≤ Module.finrank F A := Submodule.finrank_le _
    have hQ : Module.finrank F Q ≤ Module.finrank F W := Submodule.finrank_le _
    congr 1
    omega
  calc
    _ = ∑ t : I, w (g t) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro D _
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro Q _
      change _ = ∑ f : D →ₗ[F] W ⧸ Q, w (submoduleProjectionGraph D Q f)
      simp only [hweight, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        ← Nat.card_eq_fintype_card, hcard, Nat.cast_id]
      rfl
    _ = ∑ S ∈ Finset.univ.image g, w S := (Finset.sum_image hg.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

open Classical in
set_option maxHeartbeats 850000 in
/-- If the horizontal summand has rank at least three, its nonzero
subspaces carry at least three quarters of its scalar weight. -/
theorem three_mul_scalar_weight_le_four_mul_nonzero_weight {A : Type*}
    [AddCommGroup A] [Finite A] {p : ℕ} [Fact p.Prime] [Module (ZMod p) A]
    [Fintype (Submodule (ZMod p) A)] (hp : 3 ≤ p) (ha : 3 ≤ Module.finrank (ZMod p) A) :
    3 * (∑ D : Submodule (ZMod p) A, p ^ (Module.finrank (ZMod p) A - Module.finrank (ZMod p) D)) ≤
      4 * (∑ D : Submodule (ZMod p) A,
        if D = ⊥ then 0 else p ^ (Module.finrank (ZMod p) A - Module.finrank (ZMod p) D)) := by
  let F := ZMod p
  let a := Module.finrank F A
  change 3 ≤ a at ha
  let S : Finset (Submodule F A) := Finset.univ.filter (fun D => Module.finrank F D = 1)
  let w (D : Submodule F A) := p ^ (a - Module.finrank F D)
  let w' (D : Submodule F A) := if D = ⊥ then 0 else w D
  have hc : p ^ (a - 1) ≤ S.card := by
    have hg := prime_pow_mul_le_card_submodules_finrank (V := A) (p := p) (k := 1)
      (show 1 ≤ Module.finrank F A by omega)
    rw [one_mul] at hg
    simpa [S, Fintype.card_subtype, Nat.card_eq_fintype_card] using hg
  have hw (D : Submodule F A) (hD : D ∈ S) : w' D = p ^ (a - 1) := by
    have h := (Finset.mem_filter.mp hD).2
    have hb : D ≠ ⊥ := by
      intro he
      rw [he, finrank_bot] at h
      contradiction
    simp [w', w, hb, h]
  have hmass : 3 * p ^ a ≤ ∑ D : Submodule F A, w' D := by
    calc
      _ ≤ p ^ (a + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ hp
      _ ≤ p ^ (a - 1 + (a - 1)) := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
      _ = p ^ (a - 1) * p ^ (a - 1) := by rw [pow_add]
      _ ≤ S.card * p ^ (a - 1) := Nat.mul_le_mul_right _ hc
      _ = ∑ D ∈ S, w' D := (Finset.sum_const_nat hw).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have he : (∑ D : Submodule F A, w D) = (∑ D : Submodule F A, w' D) + p ^ a := by
    calc
      _ = ∑ D : Submodule F A, (w' D + if D = ⊥ then p ^ a else 0) := by
        apply Finset.sum_congr rfl
        intro D _
        by_cases h : D = ⊥ <;> simp [h, w', w]
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  change 3 * (∑ D : Submodule F A, w D) ≤ 4 * (∑ D : Submodule F A, w' D)
  rw [he]
  omega

open Classical in
/-- If the vertical summand is nonzero, its proper subspaces carry
at least three quarters of its scalar weight. -/
theorem three_mul_scalar_weight_le_four_mul_proper_weight {W : Type*}
    [AddCommGroup W] [Finite W] {p : ℕ} [Fact p.Prime] [Module (ZMod p) W]
    [Fintype (Submodule (ZMod p) W)] (hp : 3 ≤ p) (hw : 1 ≤ Module.finrank (ZMod p) W) :
    3 * (∑ Q : Submodule (ZMod p) W, p ^ (Module.finrank (ZMod p) W - Module.finrank (ZMod p) Q)) ≤
      4 * (∑ Q : Submodule (ZMod p) W,
        if Q = ⊤ then 0 else p ^ (Module.finrank (ZMod p) W - Module.finrank (ZMod p) Q)) := by
  let F := ZMod p
  let b := Module.finrank F W
  change 1 ≤ b at hw
  let w (Q : Submodule F W) := p ^ (b - Module.finrank F Q)
  let w' (Q : Submodule F W) := if Q = ⊤ then 0 else w Q
  have hbt : (⊥ : Submodule F W) ≠ ⊤ := by
    intro he
    have h := congrArg (fun Q : Submodule F W => Module.finrank F Q) he
    rw [finrank_bot, finrank_top] at h
    omega
  have hmass : 3 ≤ ∑ Q : Submodule F W, w' Q := by
    have h := Finset.single_le_sum (f := w') (fun Q _ => Nat.zero_le _) (Finset.mem_univ (⊥ : Submodule F W))
    have hb : w' ⊥ = p ^ b := by simp [w', w, hbt]
    rw [hb] at h
    exact (hp.trans (Nat.le_self_pow (by omega) _)).trans h
  have he : (∑ Q : Submodule F W, w Q) = (∑ Q : Submodule F W, w' Q) + 1 := by
    calc
      _ = ∑ Q : Submodule F W, (w' Q + if Q = ⊤ then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro Q _
        by_cases h : Q = ⊤ <;> simp [h, w', w, b]
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  change 3 * (∑ Q : Submodule F W, w Q) ≤ 4 * (∑ Q : Submodule F W, w' Q)
  rw [he]
  omega

open Classical in
set_option maxHeartbeats 850000 in
/-- At least half the scalar weight is lost by requiring an intersection
to split across two nonzero summands of total dimension at least five. -/
theorem twice_product_scalar_weights_le_scalar_weight_prod {A W : Type*}
    [AddCommGroup A] [Finite A] [AddCommGroup W] [Finite W]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) A] [Module (ZMod p) W]
    [Fintype (Submodule (ZMod p) A)] [Fintype (Submodule (ZMod p) W)]
    [Fintype (Submodule (ZMod p) (A × W))]
    (hp : 3 ≤ p) (ha : 3 ≤ Module.finrank (ZMod p) A) (hw : 1 ≤ Module.finrank (ZMod p) W) :
    2 * ((∑ D : Submodule (ZMod p) A, p ^ (Module.finrank (ZMod p) A - Module.finrank (ZMod p) D)) *
      ∑ Q : Submodule (ZMod p) W, p ^ (Module.finrank (ZMod p) W - Module.finrank (ZMod p) Q)) ≤
      ∑ S : Submodule (ZMod p) (A × W), p ^ (Module.finrank (ZMod p) (A × W) - Module.finrank (ZMod p) S) := by
  let F := ZMod p
  let a (D : Submodule F A) := p ^ (Module.finrank F A - Module.finrank F D)
  let b (Q : Submodule F W) := p ^ (Module.finrank F W - Module.finrank F Q)
  let a' (D : Submodule F A) := if D = ⊥ then 0 else a D
  let b' (Q : Submodule F W) := if Q = ⊤ then 0 else b Q
  have h₁ := three_mul_scalar_weight_le_four_mul_nonzero_weight hp ha
  have h₂ := three_mul_scalar_weight_le_four_mul_proper_weight hp hw
  change 3 * (∑ D : Submodule F A, a D) ≤ 4 * (∑ D : Submodule F A, a' D) at h₁
  change 3 * (∑ Q : Submodule F W, b Q) ≤ 4 * (∑ Q : Submodule F W, b' Q) at h₂
  let T := (∑ D : Submodule F A, a D) * ∑ Q : Submodule F W, b Q
  let U := (∑ D : Submodule F A, a' D) * ∑ Q : Submodule F W, b' Q
  have hgap : T ≤ 2 * U := by
    have hh : 9 * T ≤ 16 * U := by
      unfold T U
      convert Nat.mul_le_mul h₁ h₂ using 1 <;> ring
    omega
  have hpair (D : Submodule F A) (Q : Submodule F W) :
      a D * b Q + 2 * (a' D * b' Q) ≤
        p ^ (Module.finrank F D * Module.finrank F (W ⧸ Q)) * (a D * b Q) := by
    have hbase := Nat.mul_le_mul_right (a D * b Q)
      (Nat.one_le_pow (Module.finrank F D * Module.finrank F (W ⧸ Q)) p (Fact.out : p.Prime).pos)
    rw [one_mul] at hbase
    by_cases hD : D = ⊥
    · simpa only [a', hD, if_true, zero_mul, mul_zero, add_zero] using hbase
    by_cases hQ : Q = ⊤
    · simpa only [b', hQ, if_true, mul_zero, add_zero] using hbase
    have hDp : 0 < Module.finrank F D := Nat.pos_of_ne_zero (fun he => hD (Submodule.finrank_eq_zero.mp he))
    have hQp : 0 < Module.finrank F (W ⧸ Q) := by
      have h := Q.finrank_quotient_add_finrank
      have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hQ)
      rw [finrank_top] at hlt
      change Module.finrank F (W ⧸ Q) + Module.finrank F Q = Module.finrank F W at h
      omega
    have hpow : 3 ≤ p ^ (Module.finrank F D * Module.finrank F (W ⧸ Q)) :=
      hp.trans (Nat.le_self_pow (Nat.mul_ne_zero hDp.ne' hQp.ne') p)
    rw [show a' D = a D by simp [a', hD], show b' Q = b Q by simp [b', hQ]]
    exact (show a D * b Q + 2 * (a D * b Q) = 3 * (a D * b Q) by ring).trans_le
      (Nat.mul_le_mul_right _ hpow)
  change 2 * T ≤ _
  refine (show 2 * T ≤ T + 2 * U by omega).trans ?_
  refine le_trans ?_ sum_weighted_projection_graphs_le_scalar_weight
  calc
    _ = ∑ D : Submodule F A, ∑ Q : Submodule F W, (a D * b Q + 2 * (a' D * b' Q)) := by
      have hprod (f : Submodule F A → ℕ) (g : Submodule F W → ℕ) :
          (∑ D : Submodule F A, f D) * (∑ Q : Submodule F W, g Q) =
            ∑ D : Submodule F A, ∑ Q : Submodule F W, f D * g Q := by
        simp_rw [← Finset.mul_sum]
        rw [Finset.sum_mul]
      unfold T U
      rw [hprod a b, hprod a' b']
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum (fun D _ => Finset.sum_le_sum (fun Q _ => hpair D Q))

open Classical in
/-- The factor-of-two bound is invariant under a linear identification
of the product with the original coefficient space. -/
theorem twice_product_scalar_weights_le_scalar_weight_of_isCompl {V : Type v}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hp : 3 ≤ p) (hd : 5 ≤ Module.finrank (ZMod p) V)
    (A W : Submodule (ZMod p) V) (hc : IsCompl A W) (ha : A ≠ ⊥) (hw : W ≠ ⊥)
    [Fintype (Submodule (ZMod p) V)] [Fintype (Submodule (ZMod p) A)]
    [Fintype (Submodule (ZMod p) W)] :
    2 * ((∑ D : Submodule (ZMod p) A, p ^ (Module.finrank (ZMod p) A - Module.finrank (ZMod p) D)) *
      ∑ Q : Submodule (ZMod p) W, p ^ (Module.finrank (ZMod p) W - Module.finrank (ZMod p) Q)) ≤
      ∑ S : Submodule (ZMod p) V, p ^ (Module.finrank (ZMod p) V - Module.finrank (ZMod p) S) := by
  let F := ZMod p
  have hA : 1 ≤ Module.finrank F A := Nat.pos_of_ne_zero (fun he => ha (Submodule.finrank_eq_zero.mp he))
  have hW : 1 ≤ Module.finrank F W := Nat.pos_of_ne_zero (fun he => hw (Submodule.finrank_eq_zero.mp he))
  have hdim := Submodule.finrank_add_eq_of_isCompl hc
  change Module.finrank F A + Module.finrank F W = Module.finrank F V at hdim
  change 5 ≤ Module.finrank F V at hd
  have transport {X : Type v} [AddCommGroup X] [Module F X] [Fintype (Submodule F X)] (e : X ≃ₗ[F] V) :
      (∑ D : Submodule F X, p ^ (Module.finrank F X - Module.finrank F D)) =
        ∑ D : Submodule F V, p ^ (Module.finrank F V - Module.finrank F D) := by
    let c := (Submodule.orderIsoMapComap e).toEquiv
    let w (D : Submodule F V) := p ^ (Module.finrank F V - Module.finrank F D)
    change _ = ∑ D : Submodule F V, w D
    rw [← Equiv.sum_comp c w]
    apply Finset.sum_congr rfl
    intro D _
    have h := (Submodule.equivMapOfInjective e.toLinearMap e.injective D).finrank_eq
    change Module.finrank F D = Module.finrank F (c D) at h
    change _ = p ^ (Module.finrank F V - Module.finrank F (c D))
    rw [e.finrank_eq, h]
  by_cases h : 3 ≤ Module.finrank F A
  · let : Fintype (Submodule F (A × W)) := Fintype.ofFinite _
    exact (twice_product_scalar_weights_le_scalar_weight_prod hp h hW).trans_eq
      (transport (A.prodEquivOfIsCompl W hc))
  · let : Fintype (Submodule F (W × A)) := Fintype.ofFinite _
    rw [mul_comm (∑ D : Submodule (ZMod p) A, _)]
    exact (twice_product_scalar_weights_le_scalar_weight_prod hp (show 3 ≤ Module.finrank F W by omega) hA).trans_eq
      (transport (W.prodEquivOfIsCompl A hc.symm))

open Classical in
/-- If every invariant intersection splits across a fixed nontrivial
decomposition, at most half the scalar codimension weight survives. -/
theorem twice_sum_codimension_weights_le_of_splitting
    {V : Type*} [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hp : 3 ≤ p) (hd : 5 ≤ Module.finrank (ZMod p) V)
    (A W : Submodule (ZMod p) V) (hc : IsCompl A W) (ha : A ≠ ⊥) (hw : W ≠ ⊥)
    (P : Submodule (ZMod p) V → Prop)
    (hs : ∀ D, P D → D = (D ⊓ A) ⊔ (D ⊓ W))
    [Fintype {D : Submodule (ZMod p) V // P D}] [Fintype (Submodule (ZMod p) V)] :
    2 * (∑ D : {D : Submodule (ZMod p) V // P D},
      p ^ (Module.finrank (ZMod p) V - Module.finrank (ZMod p) D.val)) ≤
      ∑ D : Submodule (ZMod p) V, p ^ (Module.finrank (ZMod p) V - Module.finrank (ZMod p) D) := by
  let : Fintype (Submodule (ZMod p) A) := Fintype.ofFinite _
  let : Fintype (Submodule (ZMod p) W) := Fintype.ofFinite _
  exact (Nat.mul_le_mul_left 2 (sum_codimension_weights_le_product_of_splitting A W hc P hs)).trans
    (twice_product_scalar_weights_le_scalar_weight_of_isCompl hp hd A W hc ha hw)

open Polynomial in
/-- A stable subspace is closed under polynomials in the acting endomorphism. -/
theorem mem_of_aeval_apply_of_invariant {F V : Type*}
    [Field F] [AddCommGroup V] [Module F V] (T : Module.End F V) (D : Submodule F V)
    (hD : ∀ v ∈ D, T v ∈ D) (f : F[X]) {v : V} (hv : v ∈ D) :
    aeval T f v ∈ D := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, LinearMap.add_apply]
    exact D.add_mem hf hg
  | monomial n c =>
    rw [aeval_monomial]
    change c • (T ^ n) v ∈ D
    apply D.smul_mem
    induction n with
    | zero => exact hv
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact hD _ ih

open Polynomial in
/-- Coprime annihilating factors split every invariant subspace across
their two kernels. -/
theorem invariant_submodule_splits_of_coprime_annihilating_factors {F V : Type*}
    [Field F] [AddCommGroup V] [Module F V] (T : Module.End F V)
    (a b : F[X]) (hc : IsCoprime a b) (hz : aeval T (a * b) = 0) :
    let A := (aeval T a).ker
    let B := (aeval T b).ker
    IsCompl A B ∧ ∀ (D : Submodule F V), (∀ v ∈ D, T v ∈ D) →
      D = (D ⊓ A) ⊔ (D ⊓ B) := by
  let A := (aeval T a).ker
  let B := (aeval T b).ker
  obtain ⟨r, s, h⟩ := hc
  have he (v : V) : aeval T (s * b) v + aeval T (r * a) v = v := by
    have hh := congrArg (fun f : F[X] => aeval T f v) h
    simpa only [map_add, LinearMap.add_apply, map_one, Module.End.one_apply, add_comm] using hh
  have hA (v : V) : aeval T (s * b) v ∈ A := by
    apply LinearMap.mem_ker.mpr
    rw [← Module.End.mul_apply, ← map_mul, show a * (s * b) = s * (a * b) by ring, map_mul, hz, mul_zero]
    rfl
  have hB (v : V) : aeval T (r * a) v ∈ B := by
    apply LinearMap.mem_ker.mpr
    rw [← Module.End.mul_apply, ← map_mul, show b * (r * a) = r * (a * b) by ring, map_mul, hz, mul_zero]
    rfl
  have hsplit (D : Submodule F V) (hD : ∀ v ∈ D, T v ∈ D) : D = (D ⊓ A) ⊔ (D ⊓ B) := by
    apply le_antisymm _ (sup_le inf_le_left inf_le_left)
    intro v hv
    rw [← he v]
    exact Submodule.add_mem_sup
      ⟨mem_of_aeval_apply_of_invariant T D hD _ hv, hA v⟩
      ⟨mem_of_aeval_apply_of_invariant T D hD _ hv, hB v⟩
  have hd : Disjoint A B := by
    rw [Submodule.disjoint_def]
    intro v ha hb
    have hh := he v
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      LinearMap.mem_ker.mp (show v ∈ B from hb), LinearMap.mem_ker.mp (show v ∈ A from ha),
      map_zero, map_zero, add_zero] at hh
    exact hh.symm
  have ht : A ⊔ B = ⊤ := by
    simpa only [top_inf_eq] using (hsplit ⊤ (fun _ _ => Submodule.mem_top)).symm
  exact ⟨⟨hd, codisjoint_iff.mpr ht⟩, hsplit⟩

open Classical Polynomial in
/-- A reducible squarefree minimal polynomial forces a nontrivial
splitting of every invariant subspace. -/
theorem twice_sum_invariant_codimension_weights_le_of_reducible_squarefree_minpoly
    {V : Type*} [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hp : 3 ≤ p) (hd : 5 ≤ Module.finrank (ZMod p) V) (T : Module.End (ZMod p) V)
    (hs : Squarefree (minpoly (ZMod p) T)) (hn : ¬ Irreducible (minpoly (ZMod p) T))
    [Fintype {D : Submodule (ZMod p) V // ∀ v ∈ D, T v ∈ D}]
    [Fintype (Submodule (ZMod p) V)] :
    2 * (∑ D : {D : Submodule (ZMod p) V // ∀ v ∈ D, T v ∈ D},
      p ^ (Module.finrank (ZMod p) V - Module.finrank (ZMod p) D.val)) ≤
      ∑ D : Submodule (ZMod p) V, p ^ (Module.finrank (ZMod p) V - Module.finrank (ZMod p) D) := by
  let F := ZMod p
  let M := minpoly F T
  have hdpos : 0 < Module.finrank F V := by exact (by decide : 0 < 5).trans_le hd
  let : Nontrivial V := Module.nontrivial_of_finrank_pos hdpos
  have hi : IsIntegral F T := IsIntegral.of_finite F T
  have hM : ¬ IsUnit M := fun h =>
    (minpoly.natDegree_pos hi).ne' (Polynomial.natDegree_eq_zero_of_isUnit h)
  have he : ∃ a b : F[X], M = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
    by_contra! h
    apply hn
    exact irreducible_iff.mpr ⟨hM, by intro a b hEq; exact or_iff_not_imp_left.mpr (h a b hEq)⟩
  obtain ⟨a, b, hab, ha, hb⟩ := he
  have hm : M.Monic := minpoly.monic hi
  have hz : aeval T (a * b) = 0 := hab ▸ minpoly.aeval F T
  have hc : IsCoprime a b := (IsRelPrime.of_squarefree_mul (hab ▸ hs)).isCoprime
  let A := (aeval T a).ker
  let B := (aeval T b).ker
  obtain ⟨hAB, hsplit⟩ := invariant_submodule_splits_of_coprime_annihilating_factors T a b hc hz
  have hnonbot {u w : F[X]} (he : M = u * w) (hu : ¬ IsUnit u) :
      (aeval T u).ker ≠ ⊥ := by
    intro hker
    have hz' : aeval T w = 0 := by
      have hinj := LinearMap.ker_eq_bot.mp hker
      have hh : aeval T M = 0 := minpoly.aeval F T
      rw [he] at hh
      rw [map_mul] at hh
      ext v
      apply hinj
      simpa only [LinearMap.zero_apply, map_zero, Module.End.mul_apply] using DFunLike.congr_fun hh v
    have hdvd : M ∣ w := minpoly.dvd F T hz'
    have hw : w ≠ 0 := by
      intro hw
      apply hm.ne_zero
      rw [he, hw, mul_zero]
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd hw
    have hpos : 0 < u.natDegree := Polynomial.natDegree_pos_of_not_isUnit_of_dvd_monic hm hu
      (show u ∣ M from ⟨w, he⟩)
    have hu0 : u ≠ 0 := by
      intro hu0
      rw [hu0, Polynomial.natDegree_zero] at hpos
      omega
    rw [he, Polynomial.natDegree_mul hu0 hw] at hdeg
    omega
  exact twice_sum_codimension_weights_le_of_splitting hp hd A B hAB
    (hnonbot hab ha) (hnonbot (hab.trans (mul_comm a b)) hb) _ hsplit

open Classical in
set_option maxHeartbeats 850000 in
/-- If all allowed ranks are multiples of a common integer greater than
one and the family is closed under intersections, a hyperplane of a
nonzero member determines that member. -/
theorem twice_sum_codimension_weights_le_of_rank_divisibility
    {V : Type*} [AddCommGroup V] [Finite V] {p m : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hp : 3 ≤ p) (hm : 2 ≤ m) (hd : 5 ≤ Module.finrank (ZMod p) V)
    (P : Submodule (ZMod p) V → Prop) (hbot : P ⊥)
    (hinf : ∀ D E, P D → P E → P (D ⊓ E))
    (hdiv : ∀ D, P D → m ∣ Module.finrank (ZMod p) D)
    [Fintype {D : Submodule (ZMod p) V // P D}] [Fintype (Submodule (ZMod p) V)] :
    2 * (∑ D : {D : Submodule (ZMod p) V // P D},
      p ^ (Module.finrank (ZMod p) V - Module.finrank (ZMod p) D.val)) ≤
      ∑ D : Submodule (ZMod p) V, p ^ (Module.finrank (ZMod p) V - Module.finrank (ZMod p) D) := by
  let F := ZMod p
  let d := Module.finrank F V
  change 5 ≤ d at hd
  let I := {D : Submodule F V // P D}
  let z : I := ⟨⊥, hbot⟩
  let S : Finset I := Finset.univ.erase z
  let w (D : Submodule F V) := p ^ (d - Module.finrank F D)
  have hh (D : Submodule F V) : ∃ H : Submodule F V, H ≤ D ∧
      Module.finrank F H = Module.finrank F D - 1 := by
    let r := Module.finrank F D - 1
    have hr : Module.finrank F (Fin r → F) = r := by simp
    obtain ⟨g, hg⟩ := (finrank_le_iff_exists_linearMap (R := F) (M := Fin r → F) (M' := D)).mp
      (hr.trans_le (Nat.sub_le _ _))
    let g' := D.subtype.comp g
    have hg' : Function.Injective g' := D.subtype_injective.comp hg
    refine ⟨g'.range, ?_, (LinearMap.finrank_range_of_inj hg').trans hr⟩
    rintro _ ⟨x, rfl⟩
    exact (g x).property
  let f (D : I) := (hh D.val).choose
  have hfRank (D : I) : Module.finrank F (f D) = Module.finrank F D.val - 1 := (hh D.val).choose_spec.2
  have hpos (D : I) (hD : D ∈ S) : 0 < Module.finrank F D.val := by
    apply Nat.pos_of_ne_zero
    intro he
    exact (Finset.mem_erase.mp hD).1 (Subtype.ext (Submodule.finrank_eq_zero.mp he))
  have hf : Set.InjOn f S := by
    intro D hD E hE he
    have hDpos := hpos D hD
    have hEpos := hpos E hE
    have hEq := congrArg (fun H : Submodule F V => Module.finrank F H) he
    change Module.finrank F (f D) = Module.finrank F (f E) at hEq
    rw [hfRank, hfRank] at hEq
    have hr : Module.finrank F D.val = Module.finrank F E.val := by omega
    by_contra hn
    let X := D.val ⊓ E.val
    have hle : f D ≤ X := le_inf (hh D.val).choose_spec.1 (he.symm ▸ (hh E.val).choose_spec.1)
    have hlow := Submodule.finrank_mono hle
    rw [hfRank] at hlow
    have hlt : Module.finrank F X < Module.finrank F D.val := by
      refine lt_of_le_of_ne (Submodule.finrank_mono (show X ≤ D.val from inf_le_left)) ?_
      intro heq
      have h₁ := Submodule.eq_of_le_of_finrank_le (show X ≤ D.val from inf_le_left) heq.ge
      have h₂ := Submodule.eq_of_le_of_finrank_le (show X ≤ E.val from inf_le_right) ((hr.symm.trans heq.symm).le)
      exact hn (Subtype.ext (h₁.symm.trans h₂))
    have hX : m ∣ Module.finrank F X := hdiv _ (hinf _ _ D.property E.property)
    have hDv : m ∣ Module.finrank F D.val := hdiv _ D.property
    have hone : Module.finrank F D.val - Module.finrank F X = 1 := by omega
    have h := Nat.dvd_sub hDv hX
    rw [hone] at h
    have hm1 := Nat.le_of_dvd (by decide : 0 < 1) h
    omega
  have hweight (D : I) (hD : D ∈ S) : w (f D) = p * w D.val := by
    have hDpos := hpos D hD
    have hle : Module.finrank F D.val ≤ d := Submodule.finrank_le _
    dsimp [w]
    rw [hfRank, show d - (Module.finrank F D.val - 1) = d - Module.finrank F D.val + 1 by omega, pow_succ']
  let R := ∑ D : Submodule F V, w D
  have hS : p * ∑ D ∈ S, w D.val ≤ R := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ D ∈ S, w (f D) := (Finset.sum_congr rfl hweight).symm
      _ = ∑ D ∈ S.image f, w D := (Finset.sum_image hf).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hz : w z.val = p ^ d := by
    have h0 : Module.finrank F z.val = 0 := Submodule.finrank_eq_zero.mpr rfl
    simp [w, h0]
  have hsum : (∑ D : I, w D.val) = p ^ d + ∑ D ∈ S, w D.val := by
    have h := Finset.add_sum_erase Finset.univ (fun D : I => w D.val) (Finset.mem_univ z)
    rw [hz] at h
    exact h.symm
  have hR : 6 * p ^ d ≤ R := by
    let B : Finset (Submodule F V) := Finset.univ.filter (fun D => Module.finrank F D = 1)
    have hc : p ^ (d - 1) ≤ B.card := by
      have hg := prime_pow_mul_le_card_submodules_finrank (V := V) (p := p) (k := 1)
        (show 1 ≤ Module.finrank F V by omega)
      rw [one_mul] at hg
      simpa [B, Fintype.card_subtype, Nat.card_eq_fintype_card] using hg
    calc
      _ ≤ p ^ (d + 2) := by
        rw [pow_add, mul_comm (p ^ d)]
        exact Nat.mul_le_mul_right _ ((by decide : 6 ≤ 3 ^ 2).trans (Nat.pow_le_pow_left hp 2))
      _ ≤ p ^ (d - 1 + (d - 1)) := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
      _ = p ^ (d - 1) * p ^ (d - 1) := by rw [pow_add]
      _ ≤ B.card * p ^ (d - 1) := Nat.mul_le_mul_right _ hc
      _ = ∑ D ∈ B, w D := (Finset.sum_const_nat (fun D hD => by
        change p ^ (d - Module.finrank F D) = _
        rw [show Module.finrank F D = 1 from (Finset.mem_filter.mp hD).2])).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h3 := (Nat.mul_le_mul_right (∑ D ∈ S, w D.val) hp).trans hS
  change 2 * (∑ D : I, w D.val) ≤ R
  rw [hsum]
  omega

open Polynomial in
/-- If an irreducible polynomial annihilates the endomorphism, each
invariant subspace is a space over the corresponding root field. -/
theorem natDegree_dvd_finrank_of_invariant_of_irreducible_aeval
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
    (T : Module.End F V) (f : F[X]) (hf : Irreducible f) (hz : aeval T f = 0)
    (D : Submodule F V) (hD : ∀ v ∈ D, T v ∈ D) :
    f.natDegree ∣ Module.finrank F D := by
  let : Fact (Irreducible f) := ⟨hf⟩
  let K := AdjoinRoot f
  let ρ : K →+* Module.End F V :=
    Ideal.Quotient.lift (Ideal.span {f}) (aeval T).toRingHom (by
      intro g hg
      obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hg
      change aeval T (f * u) = _
      rw [map_mul, hz, zero_mul])
  let : Module K V := Module.compHom V ρ
  have hscalar (r : F) (x : V) : algebraMap F K r • x = r • x := by
    change aeval T (C r) x = _
    rw [aeval_C]
    rfl
  let D' : Submodule K V :=
    { carrier := D
      add_mem' := D.add_mem
      zero_mem' := D.zero_mem
      smul_mem' := by
        intro c x hx
        obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective c
        change ρ (AdjoinRoot.mk f g) x ∈ D
        rw [show ρ (AdjoinRoot.mk f g) = aeval T g from rfl]
        exact mem_of_aeval_apply_of_invariant T D hD g hx }
  let : Module F D' := inferInstanceAs (Module F D)
  let : IsScalarTower F K D' := IsScalarTower.of_algebraMap_smul fun r x =>
    Subtype.ext (hscalar r x.val)
  have hc : Module.finrank F K = f.natDegree := finrank_quotient_span_eq_natDegree
  refine ⟨Module.finrank K D', ?_⟩
  change Module.finrank F D' = _
  rw [← hc, Module.finrank_mul_finrank]

open Polynomial in
/-- A squarefree minimal polynomial of degree at least two forces the
factor-of-two weight loss, whether or not it is irreducible. -/
theorem twice_sum_invariant_codimension_weights_le_of_squarefree_minpoly
    {V : Type*} [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hp : 3 ≤ p) (hd : 5 ≤ Module.finrank (ZMod p) V) (T : Module.End (ZMod p) V)
    (hs : Squarefree (minpoly (ZMod p) T)) (hn : 2 ≤ (minpoly (ZMod p) T).natDegree)
    [Fintype {D : Submodule (ZMod p) V // ∀ v ∈ D, T v ∈ D}]
    [Fintype (Submodule (ZMod p) V)] :
    2 * (∑ D : {D : Submodule (ZMod p) V // ∀ v ∈ D, T v ∈ D},
      p ^ (Module.finrank (ZMod p) V - Module.finrank (ZMod p) D.val)) ≤
      ∑ D : Submodule (ZMod p) V, p ^ (Module.finrank (ZMod p) V - Module.finrank (ZMod p) D) := by
  classical
  by_cases h : Irreducible (minpoly (ZMod p) T)
  · refine twice_sum_codimension_weights_le_of_rank_divisibility hp hn hd _ ?_ ?_ ?_
    · intro v hv
      rw [Submodule.mem_bot] at hv
      rw [hv, map_zero]
      exact Submodule.zero_mem _
    · exact fun D E hD hE v hv => ⟨hD v hv.1, hE v hv.2⟩
    · exact natDegree_dvd_finrank_of_invariant_of_irreducible_aeval T _ h (minpoly.aeval _ _)
  · exact twice_sum_invariant_codimension_weights_le_of_reducible_squarefree_minpoly hp hd T hs h

open Polynomial in
/-- A coprime group element has squarefree minimal polynomial, and
degree one would force it to act by a scalar. -/
theorem squarefree_minpoly_and_natDegree_ge_two_of_nonscalar_pgroup_action
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (ρ : G →* V ≃ₗ[ZMod p] V) (g : G)
    (hd : 0 < Module.finrank (ZMod p) V)
    (hn : ∀ c : ZMod p, Module.End.eigenspace (ρ g).toLinearMap c ≠ ⊤) :
    Squarefree (minpoly (ZMod p) (ρ g).toLinearMap) ∧
      2 ≤ (minpoly (ZMod p) (ρ g).toLinearMap).natDegree := by
  let F := ZMod p
  let T : Module.End F V := (ρ g).toLinearMap
  let n := orderOf g
  let : Nontrivial V := Module.nontrivial_of_finrank_pos hd
  let μ : G →* Module.End F V :=
    { toFun := fun h => (ρ h).toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := fun a b => by rw [map_mul]; rfl }
  have hn0 : (n : F) ≠ 0 := by
    intro hz
    have hpn := (ZMod.natCast_eq_zero_iff n p).mp hz
    have hcop := (hG.orderOf_coprime hc.symm g).symm
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hcop) hpn
  have hpow : T ^ n = 1 := by
    change μ g ^ orderOf g = 1
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hzero : aeval T (X ^ n - C (1 : F)) = 0 := by simp [hpow]
  have hsq := ((Polynomial.separable_X_pow_sub_C (1 : F) hn0 one_ne_zero).squarefree).squarefree_of_dvd
    (minpoly.dvd F T hzero)
  refine ⟨hsq, ?_⟩
  let M := minpoly F T
  have hI : IsIntegral F T := IsIntegral.of_finite F T
  have hpos : 0 < M.natDegree := minpoly.natDegree_pos hI
  by_contra! h
  change M.natDegree < 2 at h
  have hd1 : M.natDegree = 1 := by omega
  have hm : M = X + C (M.coeff 0) := (minpoly.monic hI).eq_X_add_C hd1
  have hz : aeval T M = 0 := minpoly.aeval F T
  rw [hm, map_add, aeval_X, aeval_C] at hz
  have hT : T = (-M.coeff 0) • LinearMap.id := by
    have hh : T + M.coeff 0 • (LinearMap.id : Module.End F V) = 0 := hz
    rw [add_eq_zero_iff_eq_neg] at hh
    simpa only [neg_smul] using hh
  apply hn (-M.coeff 0)
  apply top_unique
  intro v _
  apply Module.End.mem_eigenspace_iff.mpr
  change T v = _
  rw [hT]
  rfl

open Classical in
/-- A single nonscalar element in a projection bounds its entire fiber
by half of the full scalar weight in dimensions at least five. -/
theorem twice_split_projection_fiber_le_of_nonscalar_element
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hp : 3 ≤ p) (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : 5 ≤ Module.finrank (ZMod p) (V ⧸ L)) (J : Subgroup G) (g : J)
    (hn : ∀ c : ZMod p, Module.End.eigenspace
      (quotientModuleAction ρ L hL g.val).toLinearMap c ≠ ⊤)
    [Fintype (Submodule (ZMod p) (V ⧸ L))] :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    2 * Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      ∑ D : Submodule (ZMod p) (V ⧸ L),
        p ^ (Module.finrank (ZMod p) (V ⧸ L) - Module.finrank (ZMod p) D) := by
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
  let U := (β g.val).toLinearMap
  let I := {D : Submodule F Q // ∀ v ∈ D, U v ∈ D}
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype T := Fintype.ofFinite _
  let : Fintype I := Fintype.ofFinite _
  obtain ⟨f, hf, hw⟩ := exists_weighted_coefficient_coordinate_embedding Y ρ L J
  have hstable (z : T) : ∀ v ∈ f z, U v ∈ f z := by
    intro v hv
    rw [(hw z).1] at hv ⊢
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
    exact Submodule.mem_map.mpr ⟨ρ g.val u, z.val.property.2.2 g.val (z.property.symm ▸ g.property) u hu, rfl⟩
  let t (z : T) : I := ⟨f z, hstable z⟩
  have ht : Function.Injective t := fun _ _ h => hf (congrArg Subtype.val h)
  let weight (D : I) := p ^ (Module.finrank F Q - Module.finrank F D.val)
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L (fun g _ => hL g) hi J]
  have hb : (∑ z : T, splitCoordinateMultiplicity Y ρ L z.val) ≤ ∑ D : I, weight D := by
    calc
      _ ≤ ∑ z : T, weight (t z) := Finset.sum_le_sum (fun z _ => (hw z).2)
      _ = ∑ D ∈ Finset.univ.image t, weight D := (Finset.sum_image ht.injOn).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  obtain ⟨hSq, hDeg⟩ := squarefree_minpoly_and_natDegree_ge_two_of_nonscalar_pgroup_action
    hG hc β g.val ((by decide : 0 < 5).trans_le hd) hn
  exact (Nat.mul_le_mul_left 2 hb).trans
    (twice_sum_invariant_codimension_weights_le_of_squarefree_minpoly hp hd U hSq hDeg)

/-- For a proper scalar preimage and projected index at least a prime cube,
the comparison uses the outside-fiber bound and one scalar mark. -/
theorem split_prime_power_total_comparison_of_proper_scalar_preimage_at_large_index
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q b : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ (b + 1))
    (hb : 2 ≤ b) (hd : 5 ≤ Module.finrank (ZMod p) (V ⧸ L)) (hm : orderOf (p : ZMod q) = 1)
    (hY : (quotientModuleAction ρ L hL).comp Y.subtype = 1)
    (hs : (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).range.comap
      (quotientModuleAction ρ L hL) ≠ ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let S := (extensionFieldUnitAction F F Q).range.comap β
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype (Submodule F Q) := Fintype.ofFinite _
  have hp : 3 ≤ p := by
    have hdiv := (prime_dvd_pow_sub_one_iff_order_dvd (p := p) (q := q) (i := 1)).mpr
      (hm ▸ dvd_rfl)
    rw [pow_one] at hdiv
    have hq := (Fact.out : q.Prime).two_le
    have hh := Nat.le_of_dvd (show 0 < p - 1 by have := (Fact.out : p.Prime).one_lt; omega) hdiv
    omega
  have hYS : Y ≤ S := by
    intro g hg
    change β g ∈ (extensionFieldUnitAction F F Q).range
    rw [show β g = 1 from DFunLike.congr_fun hY (⟨g, hg⟩ : Y)]
    exact Subgroup.one_mem _
  let R := ∑ D : Submodule F Q, p ^ (Module.finrank F Q - Module.finrank F D)
  refine split_prime_power_total_comparison_of_proper_subgroup_weight_gap
    hc Y ρ L hL hi hb hm (R / 2) S hYS hs ?_ ?_
  · change 2 * (R / 2) ≤ R
    omega
  · intro J hJ
    have hg : ∃ g : J, β g.val ∉ (extensionFieldUnitAction F F Q).range := by
      by_contra hn
      push Not at hn
      exact hJ (fun g hg => hn ⟨g, hg⟩)
    obtain ⟨g, hg⟩ := hg
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [mul_comm]
    apply twice_split_projection_fiber_le_of_nonscalar_element hp hG hc Y ρ L hL hi hd J g
    intro c he
    have hscalar (v : Q) : β g.val v = c • v :=
      Module.End.mem_eigenspace_iff.mp (he ▸ Submodule.mem_top)
    have hc' : c ≠ 0 := by
      intro hz
      let : Nontrivial Q := Module.nontrivial_of_finrank_pos ((by decide : 0 < 5).trans_le hd)
      obtain ⟨v, hv⟩ := exists_ne (0 : Q)
      apply hv
      apply (β g.val).injective
      rw [hscalar, hz, zero_smul, map_zero]
    apply hg
    refine ⟨Units.mk0 c hc', ?_⟩
    apply LinearEquiv.ext
    intro v
    exact (hscalar v).symm

/-- For projected index at least a prime cube, both the scalar and nonscalar
actions with trivial bottom admit the comparison. -/
theorem split_prime_power_total_comparison_of_trivial_bottom_at_large_index
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (ha : 3 ≤ a) (hd : 5 ≤ Module.finrank (ZMod p) (V ⧸ L)) (hm : orderOf (p : ZMod q) = 1)
    (hY : (quotientModuleAction ρ L hL).comp Y.subtype = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let s := extensionFieldUnitAction F F Q
  by_cases hs : s.range.comap β = ⊤
  · have hle : β.range ≤ s.range := by
      rintro x ⟨g, rfl⟩
      exact show g ∈ s.range.comap β from hs ▸ Subgroup.mem_top g
    let j : β.range →* s.range := β.range.subtype.codRestrict s.range fun x => hle x.property
    let : IsCyclic s.range := isCyclic_of_surjective s.rangeRestrict s.rangeRestrict_surjective
    let : IsCyclic β.range := isCyclic_of_injective j
      (fun x y h => Subtype.ext (congrArg (fun z : s.range => z.val) h))
    exact split_prime_power_total_comparison_of_trivial_bottom_and_cyclic_image hG hc Y ρ L hL hi hm hY
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
    exact split_prime_power_total_comparison_of_proper_scalar_preimage_at_large_index
      hG hc Y ρ L hL hi (by omega) hd hm hY hs

/-- At prime-square projected index, the bottom fiber uses the central
weight, leaving at most one nonbottom projection with the full scalar weight. -/
theorem split_prime_power_total_comparison_of_proper_subgroup_weight_gap_prime_square
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ 2)
    (hm : orderOf (p : ZMod q) = 1)
    [Fintype (Submodule (ZMod p) (V ⧸ L))]
    (N : ℕ) (S : Subgroup G) (hYS : Y ≤ S) (hS : S ≠ ⊤)
    (hNR : 2 * N ≤ ∑ D : Submodule (ZMod p) (V ⧸ L),
      p ^ (Module.finrank (ZMod p) (V ⧸ L) - Module.finrank (ZMod p) D))
    (hout : ∀ J : Subgroup G, ¬ J ≤ S →
      let E := Multiplicative V ⋊[linearActionMulAut ρ] G
      let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
      Nat.card {U : {U : Subgroup E // B ≤ U} // U.val.map SemidirectProduct.rightHom = J} ≤ N) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let Fq := ZMod q
  let b := 1
  let Q := V ⧸ L
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
  let Z := {U : Subgroup E // B ≤ U}
  let I := {J : Subgroup G // Y ≤ J}
  let I₀ := {J : I // J.val ≤ S}
  let I₁ := {J : I // J.val ≤ S ∧ J.val ≠ Y}
  let C := Nat.card (Submodule F Q)
  let R := ∑ D : Submodule F Q, p ^ (Module.finrank F Q - Module.finrank F D)
  let W := Fin b → Fq
  let W₁ := W × Fq
  let T := Multiplicative W₁
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype Q := Fintype.ofFinite _
  have hnR : 2 * N ≤ R := hNR
  have hCR : C ≤ R := by
    change Nat.card (Submodule F Q) ≤ _
    rw [Nat.card_eq_fintype_card]
    calc
      _ = ∑ _ : Submodule F Q, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun _ _ => Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
  have hbottom :
      Nat.card {U : Z // U.val.map SemidirectProduct.rightHom = Y} ≤ C := by
    let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = Y}
    let : Fintype T := Fintype.ofFinite _
    obtain ⟨f, hf, _⟩ := exists_weighted_coefficient_coordinate_embedding Y ρ L Y
    change Nat.card {K : Z // K.val.map SemidirectProduct.rightHom = Y} ≤ _
    rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L (fun g _ => hL g) hi Y]
    have he (z : T) : splitCoordinateMultiplicity Y ρ L z.val = 1 :=
      splitCoordinateMultiplicity_eq_one_of_equal_fixed_submodules hG hc Y ρ L hL z.val
        (by rw [z.property])
    change (∑ z : T, _) ≤ _
    simp only [he, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective f hf
  let M := max C N
  have hMR : M ≤ R := max_le hCR (by omega)
  have hsource : Nat.card Z ≤ M * Nat.card I + (R - M) * Nat.card I₁ := by
    apply split_interval_card_le_of_marked_projection_bounds Y ρ L (fun g _ => hL g)
       (fun J => J ≤ S ∧ J ≠ Y) M (R - M)
    intro J
    dsimp only
    by_cases hJ : J ≤ S ∧ J ≠ Y
    · rw [if_pos hJ]
      have hh := split_projection_fiber_le_of_full_codimension_weights hc Y ρ L (fun g _ => hL g) hi J
      exact hh.trans (by change R ≤ M + (R - M); omega)
    rw [if_neg hJ, add_zero]
    by_cases he : J = Y
    · subst J
      exact hbottom.trans (le_max_left _ _)
    · exact (hout J (fun hs => hJ ⟨hs, he⟩)).trans (le_max_right _ _)
  have hSub (X : Type) [AddCommGroup X] [Module Fq X] :
      Nat.card (Subgroup (Multiplicative X)) = Nat.card (Submodule Fq X) :=
    Nat.card_congr (AddSubgroup.toSubgroup.toEquiv.symm.trans (AddSubgroup.toZModSubmodule q).toEquiv)
  have hW : Module.finrank Fq W = b := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hW₁ : Module.finrank Fq W₁ = b + 1 := by rw [Module.finrank_prod, hW, Module.finrank_self]
  have hI : Nat.card I ≤ Nat.card (Submodule Fq W₁) := by
    obtain ⟨z, _⟩ := prime_power_interval_rank_embedding Y hi
    let f : (Fin (b + 1) → Fq) ≃ₗ[Fq] W₁ := LinearEquiv.ofFinrankEq _ _
      (by rw [hW₁, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    exact (Finite.card_le_of_embedding z).trans_eq
      ((Nat.card_congr f.toAddEquiv.toMultiplicative.mapSubgroup.toEquiv).trans (hSub W₁))
  have hpq := (Fact.out : q.Prime).two_le
  obtain ⟨d, _, hdS⟩ := (Nat.dvd_prime_pow (Fact.out : q.Prime)).mp
    (hi ▸ Subgroup.index_dvd_of_le hYS)
  have hdpos : 1 ≤ d := by
    by_contra! h
    have hz : d = 0 := by omega
    exact hS (Subgroup.index_eq_one.mp (by simpa [hz] using hdS))
  have hqS : q ≤ S.index := by
    rw [hdS]
    simpa only [pow_one] using Nat.pow_le_pow_right (Fact.out : q.Prime).pos hdpos
  obtain ⟨c, _, hcS⟩ := (Nat.dvd_prime_pow (Fact.out : q.Prime)).mp
    (hi ▸ Subgroup.relIndex_dvd_index_of_le hYS)
  have hcb : c ≤ b := by
    have hh := Subgroup.relIndex_mul_index hYS
    rw [hi, hcS] at hh
    have hh' := (Nat.mul_le_mul_left (q ^ c) hqS).trans_eq hh
    rw [← pow_succ] at hh'
    exact Nat.le_of_add_le_add_right ((pow_le_pow_iff_right₀ (by omega : 1 < q)).mp hh')
  have hI₀ : Nat.card I₀ ≤ Nat.card (Submodule Fq W) :=
    (card_projection_interval_inside_le_elementary Y S hcS hcb).trans_eq (hSub W)
  have hsmall : Nat.card (Submodule Fq W) ≤ 2 :=
    card_submodule_le_two_of_finrank_le_one (show Module.finrank Fq W ≤ 1 by rw [hW])
  have hcard₁ : Nat.card I₁ ≤ 1 := by
    let f : Option I₁ → I₀
      | none => ⟨⟨Y, le_rfl⟩, hYS⟩
      | some J => ⟨J.val, J.property.1⟩
    have hf : Function.Injective f := by
      intro x y he
      cases x with
      | none =>
        cases y with
        | none => rfl
        | some y => exact (y.property.2 (congrArg (fun J : I₀ => J.val.val) he).symm).elim
      | some x =>
        cases y with
        | none => exact (x.property.2 (congrArg (fun J : I₀ => J.val.val) he)).elim
        | some y => exact congrArg Option.some (Subtype.ext (congrArg (fun J : I₀ => J.val) he))
    have hh := (Nat.card_le_card_of_injective f hf).trans (hI₀.trans hsmall)
    rw [Finite.card_option] at hh
    omega
  let A := Nat.card (Submodule Fq W₁)
  have hA : 5 ≤ A := by
    have hh := prime_add_three_le_card_submodules_finrank_two (V := W₁) (p := q)
      (show Module.finrank Fq W₁ = 2 from hW₁)
    change q + 3 ≤ A at hh
    omega
  have hcalc : M * A + (R - M) ≤ C * A + (R - C) * (A - 2) := by
    let e := A - 5
    have he : A = 5 + e := by omega
    rw [he, show 5 + e - 2 = 3 + e by omega, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have hRe : R * e = C * e + (R - C) * e := by
      rw [← Nat.add_mul, show C + (R - C) = R by omega]
    have hMe := Nat.mul_le_mul_right e hMR
    rw [hRe] at hMe
    rcases le_total C N with hCN | hNC
    · rw [show M = N from max_eq_right hCN] at hMe ⊢
      omega
    · rw [show M = C from max_eq_left hNC] at hMe ⊢
      omega
  have hbound := (hsource.trans (Nat.add_le_add (Nat.mul_le_mul_left M hI)
    (Nat.mul_le_mul_left (R - M) hcard₁))).trans (by simpa only [mul_one] using hcalc)
  have hdiv : q ∣ Nat.card (ZMod p) - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    simpa only [pow_one] using (prime_dvd_pow_sub_one_iff_order_dvd (p := p) (q := q) (i := 1)).mpr
      (hm ▸ dvd_rfl)
  obtain ⟨ψ, hψ⟩ := exists_injective_prime_character_into_field_units hdiv
  let pr : T →* Multiplicative Fq :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
      map_one' := rfl, map_mul' := fun _ _ => rfl }
  let χ := ψ.comp pr
  let α := (extensionFieldUnitAction F F Q).comp χ
  let D := Multiplicative Q ⋊[linearActionMulAut α] T
  have hT : Nat.card T = q ^ (b + 1) := by
    change Nat.card W₁ = _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Fq), hW₁, ZMod.card]
  have hinactive := (card_inactive_last_coordinate_projections_le (A := W) ψ hψ).trans_eq (hSub W)
  have hsum : Nat.card {J : Subgroup T // χ.comp J.subtype = 1} +
      Nat.card {J : Subgroup T // χ.comp J.subtype ≠ 1} = Nat.card (Subgroup T) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun J : Subgroup T => χ.comp J.subtype = 1))
  have hmark : Nat.card (Submodule Fq W₁) - Nat.card (Submodule Fq W) ≤
      Nat.card {J : Subgroup T // χ.comp J.subtype ≠ 1} := by
    rw [hSub W₁] at hsum
    change Nat.card {J : Subgroup T // χ.comp J.subtype = 1} ≤ Nat.card (Submodule Fq W) at hinactive
    omega
  have hmodel := scalar_model_card_ge_of_codimension_weights (V := Q) hc hT χ
  dsimp only at hmodel
  have hmark₂ : A - 2 ≤ Nat.card {J : Subgroup T // χ.comp J.subtype ≠ 1} :=
    (Nat.sub_le_sub_left hsmall _).trans hmark
  have hh := hbound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (R - C) hmark₂) _)
  change Nat.card Z ≤ C * Nat.card (Submodule Fq W₁) +
    (R - C) * Nat.card {J : Subgroup T // χ.comp J.subtype ≠ 1} at hh
  rw [← hSub W₁] at hh
  refine ⟨D, inferInstance, ?_, hh.trans hmodel⟩
  have hQ : Nat.card Q = p ^ (Module.finrank F V - Module.finrank F L) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    congr 1
    have hh := L.finrank_quotient_add_finrank
    dsimp [F, Q] at hh ⊢
    omega
  have htop : splitKernelIntersection ρ (⊤ : Subgroup E) = ⊤ := by
    ext x
    simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
  change Nat.card D = B.index
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hT,
    ← Subgroup.relIndex_top_right, splitSubgroup_relIndex ρ B ⊤ le_top,
    splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right,
    Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
    Subgroup.relIndex_top_right, hi, htop, finrank_top]
  exact congrArg (· * q ^ (b + 1)) hQ

open Classical in
/-- With trivial bottom action, the scalar model works at every
projected prime-power index in relative dimension at least five. -/
theorem split_prime_power_total_comparison_of_order_one_trivial_bottom
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : 5 ≤ Module.finrank (ZMod p) (V ⧸ L)) (hm : orderOf (p : ZMod q) = 1)
    (hY : (quotientModuleAction ρ L hL).comp Y.subtype = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  by_cases ha : 3 ≤ a
  · exact split_prime_power_total_comparison_of_trivial_bottom_at_large_index hG hc Y ρ L hL hi ha hd hm hY
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let s := extensionFieldUnitAction F F Q
  let S := s.range.comap β
  have hYker : Y ≤ β.ker := by
    intro g hg
    exact DFunLike.congr_fun hY ⟨g, hg⟩
  have hdiv := Subgroup.index_dvd_of_le hYker
  rw [Subgroup.index_ker β, hi] at hdiv
  by_cases htwo : a = 2
  swap
  · let : Finite β.range := Finite.of_surjective β.rangeRestrict β.rangeRestrict_surjective
    have hpow : q ^ a ∣ q := by
      rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> simp
    let : IsCyclic β.range := isCyclic_of_card_dvd_prime (hdiv.trans hpow)
    exact split_prime_power_total_comparison_of_trivial_bottom_and_cyclic_image hG hc Y ρ L hL hi hm hY
  by_cases hs : S = ⊤
  · have hle : β.range ≤ s.range := by
      rintro x ⟨g, rfl⟩
      exact show g ∈ S from hs ▸ Subgroup.mem_top g
    let j : β.range →* s.range := β.range.subtype.codRestrict s.range fun x => hle x.property
    let : IsCyclic s.range := isCyclic_of_surjective s.rangeRestrict s.rangeRestrict_surjective
    let : IsCyclic β.range := isCyclic_of_injective j
      (fun x y h => Subtype.ext (congrArg (fun z : s.range => z.val) h))
    exact split_prime_power_total_comparison_of_trivial_bottom_and_cyclic_image hG hc Y ρ L hL hi hm hY
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype (Submodule F Q) := Fintype.ofFinite _
  have hp : 3 ≤ p := by
    have hdiv := (prime_dvd_pow_sub_one_iff_order_dvd (p := p) (q := q) (i := 1)).mpr (hm ▸ dvd_rfl)
    rw [pow_one] at hdiv
    have hq := (Fact.out : q.Prime).two_le
    have hh := Nat.le_of_dvd (show 0 < p - 1 by have := (Fact.out : p.Prime).one_lt; omega) hdiv
    omega
  have hYS : Y ≤ S := by
    intro g hg
    change β g ∈ s.range
    rw [MonoidHom.mem_ker.mp (hYker hg)]
    exact Subgroup.one_mem _
  let R := ∑ D : Submodule F Q, p ^ (Module.finrank F Q - Module.finrank F D)
  refine split_prime_power_total_comparison_of_proper_subgroup_weight_gap_prime_square
    hG hc Y ρ L hL (hi.trans (congrArg (q ^ ·) htwo)) hm (R / 2) S hYS hs ?_ ?_
  · change 2 * (R / 2) ≤ R
    omega
  · intro J hJ
    have hg : ∃ g : J, β g.val ∉ s.range := by
      by_contra hn
      push Not at hn
      exact hJ (fun g hg => hn ⟨g, hg⟩)
    obtain ⟨g, hg⟩ := hg
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [mul_comm]
    apply twice_split_projection_fiber_le_of_nonscalar_element hp hG hc Y ρ L hL hi hd J g
    intro c he
    have hc' (v : Q) : β g.val v = c • v :=
      Module.End.mem_eigenspace_iff.mp (he ▸ Submodule.mem_top)
    have hnonzero : c ≠ 0 := by
      intro hz
      let : Nontrivial Q := Module.nontrivial_of_finrank_pos ((by decide : 0 < 5).trans_le hd)
      obtain ⟨v, hv⟩ := exists_ne (0 : Q)
      apply hv
      apply (β g.val).injective
      rw [hc', hz, zero_smul, map_zero]
    apply hg
    refine ⟨Units.mk0 c hnonzero, ?_⟩
    apply LinearEquiv.ext
    intro v
    exact (hc' v).symm

/-- The small relative-dimension comparison specializes to a split extension. -/
theorem split_prime_power_total_comparison_of_relative_dimension_le_four
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) ≤ 4) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let S := SemidirectProduct.toGroupExtension (linearActionMulAut ρ)
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hp : (B.map S.rightHom).index = q ^ a := by
    change (B.map SemidirectProduct.rightHom).index = _
    rw [splitCoordinateSubgroup_map_right, hi]
  have hk :
      let L' : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L') ≤ 4 := by
    change Module.finrank (ZMod p) (V ⧸ splitKernelIntersection ρ B) ≤ 4
    rw [splitCoordinateSubgroup_kernelIntersection]
    exact hd
  exact coprime_prime_power_total_comparison_of_relative_dimension_le_four S B hp hc hk

/-- All order-one coprime split intervals have an exact-index total
comparison. -/
theorem split_prime_power_total_comparison_of_order_one
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hm : orderOf (p : ZMod q) = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let Q := V ⧸ L
  by_cases hd : Module.finrank F Q ≤ 4
  · exact split_prime_power_total_comparison_of_relative_dimension_le_four hc Y ρ L hL hi hd
  have hd5 : 5 ≤ Module.finrank F Q := by omega
  by_cases hs : linearSubspaceStabilizer ρ L = ⊤
  swap
  · exact split_prime_power_total_comparison_of_order_one_of_proper_stabilizer hc Y ρ L hL hi hm hs
  have hL' (g : G) : ∀ v ∈ L, ρ g v ∈ L :=
    (show g ∈ linearSubspaceStabilizer ρ L from hs ▸ Subgroup.mem_top g).1
  let β := quotientModuleAction ρ L hL'
  let : Fintype Y := Fintype.ofFinite Y
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let W := (subgroup_average Y β).ker
  by_cases htwo : 2 ≤ Module.finrank F W
  · exact split_prime_power_total_comparison_of_invariant_moving_rank_ge_two hG hc Y ρ L hL' hi htwo
  by_cases hone : Module.finrank F W = 1
  · apply split_prime_power_total_comparison_of_bottom_moving_line hG hc Y ρ L hL' hi hm hone
    intro U _ _ _ σ _ hσ
    have h0 (g : G) (v : U) (hv : v ∈ (⊥ : Submodule F U)) : σ g v ∈ (⊥ : Submodule F U) := by
      rw [Submodule.mem_bot] at hv ⊢
      rw [hv, map_zero]
    by_cases hsmall : Module.finrank F U ≤ 4
    · exact split_prime_power_total_comparison_of_relative_dimension_le_four hc Y σ ⊥
        (fun g _ => h0 g) hi (((⊥ : Submodule F U).quotEquivOfEqBot rfl).finrank_eq.trans_le hsmall)
    have hU : 5 ≤ Module.finrank F (U ⧸ (⊥ : Submodule F U)) := by
      rw [((⊥ : Submodule F U).quotEquivOfEqBot rfl).finrank_eq]
      omega
    have htriv : (quotientModuleAction σ ⊥ h0).comp Y.subtype = 1 := by
      apply MonoidHom.ext
      intro g
      apply LinearEquiv.ext
      intro v
      obtain ⟨x, rfl⟩ := (⊥ : Submodule F U).mkQ_surjective v
      change ((⊥ : Submodule F U).mkQ (σ g.val x)) = (⊥ : Submodule F U).mkQ x
      rw [show σ g.val = 1 from DFunLike.congr_fun hσ g]
      rfl
    exact split_prime_power_total_comparison_of_order_one_trivial_bottom hG hc Y σ ⊥ h0 hi hU hm htriv
  have hn : W = ⊥ := Submodule.finrank_eq_zero.mp (show Module.finrank F W = 0 by omega)
  have hr := pgroup_subgroup_card_cast_ne_zero hG hc Y
  have htop := (isCompl_fixed_averaging_kernel Y β hr).sup_eq_top
  change linear_fixed_submodule Y β ⊔ W = ⊤ at htop
  rw [hn, sup_bot_eq] at htop
  have htriv : β.comp Y.subtype = 1 := by
    apply MonoidHom.ext
    intro g
    apply LinearEquiv.ext
    intro v
    have hv : v ∈ linear_fixed_submodule Y β := htop ▸ Submodule.mem_top
    exact hv g.val g.property
  exact split_prime_power_total_comparison_of_order_one_trivial_bottom hG hc Y ρ L hL' hi hd5 hm htriv

/-- Every coprime elementary abelian layer over a prime-power projected
interval has an exact-index total subgroup-count comparison. -/
theorem coprime_prime_power_total_comparison
    {G E V : Type u} [Group G] [Finite G] [Group E] [Finite E]
    [AddCommGroup V] [Finite V] {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  by_cases hm : 2 ≤ orderOf (p : ZMod q)
  · exact coprime_prime_power_total_comparison_of_large_blocks S B hi hc hm
  have hp0 : (p : ZMod q) ≠ 0 := fun h =>
    ((Fact.out : q.Prime).coprime_iff_not_dvd.mp hc.symm) ((ZMod.natCast_eq_zero_iff p q).mp h)
  have hpos : 0 < orderOf (p : ZMod q) := (isUnit_iff_ne_zero.mpr hp0).isOfFinOrder.orderOf_pos
  have h₁ : orderOf (p : ZMod q) = 1 := by omega
  let P : Sylow q G := Classical.choice inferInstance
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hidx, e, _⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨D, _, hcard, hcount⟩ :=
    split_prime_power_total_comparison_of_order_one P.isPGroup' hc Y ρ L hL hy h₁
  exact ⟨D, inferInstance, hcard.trans hidx, (Finite.card_le_of_embedding e).trans hcount⟩

/-- The comparison applies directly to a normal elementary abelian
layer when the index after quotienting by the layer is a coprime prime power. -/
theorem elementary_normal_layer_prime_power_quotient_total_comparison {G : Type u} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] [IsMulCommutative N]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] (hc : p.Coprime q)
    (hN : ∀ n : N, n ^ p = 1) (hi : (H.map (QuotientGroup.mk' N)).index = q ^ a) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup D) := by
  let : CommGroup N :=
    { (inferInstance : Group N) with mul_comm := isMulCommutative_iff.mp inferInstance }
  let V := Additive N
  let : Finite V := inferInstanceAs (Finite N)
  let m : Module (ZMod p) V := AddCommGroup.zmodModule (fun n => hN (Additive.toMul n))
  let : Module (ZMod p) V := m
  let S : GroupExtension (Multiplicative V) G (G ⧸ N) :=
    { inl := N.subtype
      rightHom := QuotientGroup.mk' N
      inl_injective := Subtype.coe_injective
      range_inl_eq_ker_rightHom := (Subgroup.range_subtype N).trans (QuotientGroup.ker_mk' N).symm
      rightHom_surjective := QuotientGroup.mk'_surjective N }
  exact coprime_prime_power_total_comparison S H hi hc

end LeftToSolve.MO242299
