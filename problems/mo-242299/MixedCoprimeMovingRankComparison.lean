import MixedCoprimeNoScalarComparison

open scoped BigOperators
open Module

namespace LeftToSolve.MO242299

/-- Admissibility is checked at each prefix of a tuple, using the state
obtained by adjoining all previous entries. -/
private def admissibleTuple {S X : Type*} (allowed : S → X → Prop) (step : S → X → S) :
    (n : ℕ) → S → (Fin n → X) → Prop
  | 0, _, _ => True
  | n + 1, s, v => allowed s (v 0) ∧ admissibleTuple allowed step n (step s (v 0)) (Fin.tail v)

private theorem card_admissibleTuple_ge {S X : Type*} [Finite X]
    (allowed : S → X → Prop) (step : S → X → S) {b : ℕ}
    (h : ∀ s, b ≤ Nat.card {x : X // allowed s x}) (n : ℕ) (s : S) :
    b ^ n ≤ Nat.card {v : Fin n → X // admissibleTuple allowed step n s v} := by
  classical
  induction n generalizing s with
  | zero =>
    rw [pow_zero]
    let : Nonempty {v : Fin 0 → X // admissibleTuple allowed step 0 s v} := ⟨⟨Fin.elim0, trivial⟩⟩
    exact Nat.card_pos
  | succ n ih =>
    let T := {x : X // allowed s x}
    let P (x : T) := {v : Fin n → X // admissibleTuple allowed step n (step s x.val) v}
    let e : (Σ x : T, P x) ≃ {v : Fin (n + 1) → X // admissibleTuple allowed step (n + 1) s v} :=
      { toFun := fun ⟨x, v⟩ => ⟨Fin.cons x.val v.val, by
          simpa only [admissibleTuple, Fin.cons_zero, Fin.tail_cons] using And.intro x.property v.property⟩
        invFun := fun v => ⟨⟨v.val 0, v.property.1⟩, ⟨Fin.tail v.val, v.property.2⟩⟩
        left_inv := by
          rintro ⟨⟨x, hx⟩, ⟨v, hv⟩⟩
          apply Sigma.ext
          · apply Subtype.ext; simp
          · dsimp only
            congr 1
        right_inv := fun v => Subtype.ext (Fin.cons_self_tail v.val) }
    let : Fintype T := Fintype.ofFinite _
    rw [pow_succ', ← Nat.card_congr e, Nat.card_sigma]
    refine (Nat.mul_le_mul_right _ (h s)).trans ?_
    rw [Nat.card_eq_fintype_card (α := T), ← Finset.card_univ,
      ← Finset.sum_const_nat (fun _ _ => rfl)]
    exact Finset.sum_le_sum (fun x _ => ih (step s x.val))

/-- The state after consuming a tuple. -/
private def tupleEnd {S X : Type*} (step : S → X → S) :
    (n : ℕ) → S → (Fin n → X) → S
  | 0, s, _ => s
  | n + 1, s, v => tupleEnd step n (step s (v 0)) (Fin.tail v)

private theorem tupleEnd_rank_ge {S X : Type*}
    (allowed : S → X → Prop) (step : S → X → S) (rank : S → ℕ) {m d : ℕ}
    (h : ∀ s x, allowed s x → min d (rank s + m) ≤ rank (step s x))
    (n : ℕ) (s : S) (v : Fin n → X) (hv : admissibleTuple allowed step n s v) :
    min d (rank s + n * m) ≤ rank (tupleEnd step n s v) := by
  induction n generalizing s with
  | zero => simp [tupleEnd]
  | succ n ih =>
    have hd := ih (step s (v 0)) (Fin.tail v) hv.2
    have hs := h s (v 0) hv.1
    change _ ≤ rank (tupleEnd step n (step s (v 0)) (Fin.tail v))
    refine le_trans ?_ hd
    rw [Nat.succ_mul]
    omega


open Classical in
set_option maxHeartbeats 1000000 in
/-- At most half the rank many greedy vectors recover each invariant moving
subspace when invariant sections of dimension one are excluded. -/
theorem card_invariant_moving_rank_tuple_bound {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Fintype (⊤ : Subgroup G)]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (ρ : G →* V ≃ₗ[ZMod p] V) {j n : ℕ}
    (hw : Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup G) ρ).ker = n) :
    let W := (subgroup_average (⊤ : Subgroup G) ρ).ker
    let I := {D : Submodule (ZMod p) V //
      D ≤ W ∧ Module.finrank (ZMod p) D = j ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D}
    Nat.card I * (p ^ j - p ^ (j - 2)) ^ (j / 2) ≤ p ^ (n * (j / 2)) := by
  let F := ZMod p
  let ℓ := j / 2
  let W := (subgroup_average (⊤ : Subgroup G) ρ).ker
  let I := {D : Submodule F V //
    D ≤ W ∧ Module.finrank F D = j ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D}
  let S (D : I) := {A : Submodule F V // A ≤ D.val ∧ ∀ g, ∀ v ∈ A, ρ g v ∈ A}
  let bot (D : I) : S D := ⟨⊥, bot_le, fun g v hv => by simpa [Submodule.mem_bot] using hv⟩
  let next (A : Submodule F V) (v : V) := invariantSpan ρ (A ⊔ Submodule.span F {v})
  let step (D : I) (A : S D) (v : D.val) : S D :=
    ⟨next A.val v.val, invariantSpan_le ρ
      (sup_le A.property.1 (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.property)))
      D.property.2.2, invariantSpan_invariant _ _⟩
  let allowed (D : I) (A : S D) (v : D.val) := A.val ≠ D.val → v.val ∉ A.val
  let T (D : I) := {v : Fin ℓ → D.val // admissibleTuple (allowed D) (step D) ℓ (bot D) v}
  let b := p ^ j - p ^ (j - 2)
  have hcD (D : I) : Nat.card D.val = p ^ j := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod, D.property.2.1]
  have hcount (D : I) (A : S D) : b ≤ Nat.card {v : D.val // allowed D A v} := by
    by_cases h : A.val = D.val
    · have hsurj : Function.Surjective (Subtype.val : {v : D.val // allowed D A v} → D.val) :=
        fun v => ⟨⟨v, fun hn => False.elim (hn h)⟩, rfl⟩
      exact (Nat.sub_le _ _).trans ((hcD D).symm ▸ Nat.card_le_card_of_surjective _ hsurj)
    have hdim : Module.finrank F A.val ≤ j - 2 := by
      have hgap := finrank_invariant_moving_section_ne_one hc hu ρ A.val D.val
        A.property.1 D.property.1 A.property.2 D.property.2.2
      have hlt : Module.finrank F A.val < j :=
        (lt_of_le_of_ne (Submodule.finrank_mono A.property.1)
          (fun he => h (Submodule.eq_of_le_of_finrank_le A.property.1 he.ge))).trans_eq D.property.2.1
      rw [D.property.2.1] at hgap
      change j - Module.finrank F A.val ≠ 1 at hgap
      omega
    let U : Set D.val := {v | v.val ∈ A.val}
    let : Fintype D.val := Fintype.ofFinite _
    let : Fintype U := Fintype.ofFinite _
    have hU : Nat.card U ≤ p ^ (j - 2) := by
      let g : U → A.val := fun v => ⟨v.val.val, v.property⟩
      have hg : Function.Injective g := fun x y he =>
        Subtype.ext (Subtype.ext (congrArg (fun z : A.val => z.val) he))
      refine (Nat.card_le_card_of_injective g hg).trans ?_
      rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod]
      exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hdim
    let e : {v : D.val // allowed D A v} ≃ (↥Uᶜ) :=
      Equiv.subtypeEquivRight fun _ => ⟨fun hv => hv h, fun hv _ => hv⟩
    rw [Nat.card_congr e, @Nat.card_eq_fintype_card (↥Uᶜ) (Subtype.fintype (Membership.mem Uᶜ)),
      Fintype.card_compl_set U, ← Nat.card_eq_fintype_card (α := D.val),
      ← Nat.card_eq_fintype_card (α := U), hcD]
    exact Nat.sub_le_sub_left hU _
  have hT (D : I) : b ^ ℓ ≤ Nat.card (T D) :=
    card_admissibleTuple_ge (allowed D) (step D) (hcount D) ℓ (bot D)
  have hstep (D : I) (A : S D) (v : D.val) (hv : allowed D A v) :
      min j (Module.finrank F A.val + 2) ≤ Module.finrank F (step D A v).val := by
    by_cases h : A.val = D.val
    · have hle := Submodule.finrank_mono
        (show A.val ≤ (step D A v).val from le_sup_left.trans (le_invariantSpan _ _))
      rw [h, D.property.2.1] at hle
      exact (min_le_left _ _).trans hle
    let P := (step D A v).val
    have hAP : A.val ≤ P := le_sup_left.trans (le_invariantSpan _ _)
    have hvP : v.val ∈ P :=
      le_invariantSpan ρ _ ((show Submodule.span F {v.val} ≤ A.val ⊔ Submodule.span F {v.val}
        from le_sup_right) (Submodule.subset_span (by simp)))
    have hlt : Module.finrank F A.val < Module.finrank F P :=
      lt_of_le_of_ne (Submodule.finrank_mono hAP) fun he =>
        hv h ((Submodule.eq_of_le_of_finrank_le hAP he.ge).symm ▸ hvP)
    have hgap := finrank_invariant_moving_section_ne_one hc hu ρ A.val P hAP
      ((step D A v).property.1.trans D.property.1) A.property.2 (step D A v).property.2
    change Module.finrank F P - Module.finrank F A.val ≠ 1 at hgap
    exact (min_le_right _ _).trans (show Module.finrank F A.val + 2 ≤ Module.finrank F P by omega)
  have hend (D : I) (v : T D) : (tupleEnd (step D) ℓ (bot D) v.val).val = D.val := by
    let A := tupleEnd (step D) ℓ (bot D) v.val
    have hh := tupleEnd_rank_ge (allowed D) (step D) (fun A => Module.finrank F A.val)
      (hstep D) ℓ (bot D) v.val v.property
    change min j (Module.finrank F (⊥ : Submodule F V) + ℓ * 2) ≤ Module.finrank F A.val at hh
    rw [finrank_bot, zero_add] at hh
    have hgap := finrank_invariant_moving_section_ne_one hc hu ρ A.val D.val
      A.property.1 D.property.1 A.property.2 D.property.2.2
    rw [D.property.2.1] at hgap
    change j - Module.finrank F A.val ≠ 1 at hgap
    apply Submodule.eq_of_le_of_finrank_le A.property.1
    rw [D.property.2.1]
    dsimp [ℓ] at hh
    omega
  have hmap (D : I) (n : ℕ) (A : S D) (v : Fin n → D.val) :
      (tupleEnd (step D) n A v).val = tupleEnd next n A.val (fun i => (v i).val) := by
    induction n generalizing A with
    | zero => rfl
    | succ n ih =>
      exact ih (step D A (v 0)) (Fin.tail v)
  let f (z : Σ D : I, T D) (i : Fin ℓ) : W :=
    ⟨(z.2.val i).val, z.1.property.1 (z.2.val i).property⟩
  have hf : Function.Injective f := by
    rintro ⟨D, v⟩ ⟨E, w⟩ he
    have hp : (fun i => (v.val i).val) = (fun i => (w.val i).val) :=
      congrArg (fun y : Fin ℓ → W => fun i => (y i).val) he
    have hDE : D = E := by
      apply Subtype.ext
      exact ((hend D v).symm.trans (hmap D ℓ (bot D) v.val)).trans
        ((congrArg (tupleEnd next ℓ ⊥) hp).trans
          ((hmap E ℓ (bot E) w.val).symm.trans (hend E w)))
    subst E
    have hvw : v = w := Subtype.ext (funext fun i => Subtype.ext (congrFun hp i))
    subst w
    rfl
  let : Fintype I := Fintype.ofFinite _
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sigma, Nat.card_fun, Nat.card_fin, Module.natCard_eq_pow_finrank (K := F),
    Nat.card_zmod, show Module.finrank F W = n from hw, ← pow_mul] at hc
  change Nat.card I * b ^ ℓ ≤ _
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.sum_const_nat (fun _ _ => rfl)]
  exact (Finset.sum_le_sum (fun D _ => hT D)).trans hc

/-- A product bound for the number of invariant moving subspaces of each rank. -/
theorem card_invariant_moving_rank_le_two_pow_mul {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Fintype (⊤ : Subgroup G)]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (ρ : G →* V ≃ₗ[ZMod p] V) {j n : ℕ} (hj : j ≤ n)
    (hw : Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup G) ρ).ker = n) :
    let W := (subgroup_average (⊤ : Subgroup G) ρ).ker
    let I := {D : Submodule (ZMod p) V //
      D ≤ W ∧ Module.finrank (ZMod p) D = j ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D}
    Nat.card I ≤ 2 ^ (j / 2) * p ^ ((n - j) * (j / 2)) := by
  let W := (subgroup_average (⊤ : Subgroup G) ρ).ker
  let I := {D : Submodule (ZMod p) V //
    D ≤ W ∧ Module.finrank (ZMod p) D = j ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D}
  let ℓ := j / 2
  let δ := p ^ j - p ^ (j - 2)
  have h := card_invariant_moving_rank_tuple_bound hc hu ρ (j := j) hw
  change Nat.card I * δ ^ ℓ ≤ p ^ (n * ℓ) at h
  change Nat.card I ≤ 2 ^ ℓ * p ^ ((n - j) * ℓ)
  by_cases hℓ : ℓ = 0
  · simpa [hℓ] using h
  have hj₂ : 2 ≤ j := by dsimp [ℓ] at hℓ; omega
  have hp := (Fact.out : p.Prime).two_le
  have hδ : p ^ j ≤ 2 * δ := by
    have hpow : 2 * p ^ (j - 2) ≤ p ^ j := by
      conv_rhs => rw [show j = 2 + (j - 2) by omega, pow_add]
      exact Nat.mul_le_mul_right _ (hp.trans (Nat.le_self_pow (by decide : 2 ≠ 0) p))
    dsimp [δ]
    omega
  have hmul := Nat.mul_le_mul_left (Nat.card I) (Nat.pow_le_pow_left hδ ℓ)
  rw [← pow_mul, mul_pow] at hmul
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Fact.out : p.Prime).pos (j * ℓ))
  calc
    Nat.card I * p ^ (j * ℓ) ≤ 2 ^ ℓ * (Nat.card I * δ ^ ℓ) := hmul.trans_eq (by ring)
    _ ≤ 2 ^ ℓ * p ^ (n * ℓ) := Nat.mul_le_mul_left _ h
    _ = (2 ^ ℓ * p ^ ((n - j) * ℓ)) * p ^ (j * ℓ) := by
      rw [mul_assoc, ← pow_add, ← Nat.add_mul, Nat.sub_add_cancel hj]

private theorem weighted_moving_rank_exponent_le {n j : ℕ} (hn : 16 ≤ n) (hj : j ≤ n) :
    j / 2 + (n - j) * (j / 2 + 1) ≤ (n / 2) * (n - n / 2) - n := by
  let a := n / 2
  let b := n - a
  let l := n - j
  have hab : a ≤ b := by dsimp [a, b]; omega
  have hnab : a + b = n := by dsimp [a, b]; omega
  have hjl : j + l = n := by dsimp [l]; omega
  have ha : 8 ≤ a := by dsimp [a]; omega
  have hmid : 4 * n ≤ a * b := by
    have h := Nat.mul_le_mul_right b ha
    omega
  have hmax : j * l ≤ a * b := by
    have hclose : j ≤ a ∨ b ≤ j := by dsimp [a, b]; omega
    zify at hnab hjl hab hclose ⊢
    rcases hclose with h | h
    · have h' : (j : ℤ) ≤ b := h.trans hab
      nlinarith only [hnab, hjl, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]
    · have h' : (a : ℤ) ≤ j := hab.trans h
      nlinarith only [hnab, hjl, mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h)]
  have hhalf : 2 * (j / 2) ≤ j := by omega
  have hmul := Nat.mul_le_mul_left l hhalf
  have hdouble : 2 * (j / 2 + l * (j / 2 + 1)) ≤ a * b + 2 * n := by
    calc
      _ = 2 * (j / 2) + l * (2 * (j / 2)) + 2 * l := by ring
      _ ≤ j + l * j + 2 * l := Nat.add_le_add_right (Nat.add_le_add hhalf hmul) _
      _ ≤ a * b + 2 * n := by rw [mul_comm l j]; omega
  change j / 2 + l * (j / 2 + 1) ≤ a * b - n
  omega

private def movingWeightExponent (n j : ℕ) : ℕ :=
  j / 2 + (n - j) * (j / 2 + 1)

private def middleGraphFactor (n : ℕ) : ℕ := if n = 7 then 2 else 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem sum_moving_weights_binary {n : ℕ} (h₇ : 7 ≤ n) (h₁₆ : n < 16) :
    (∑ j : Fin (n + 1), 2 ^ movingWeightExponent n j.val) ≤ middleGraphFactor n * 2 ^ ((n / 2) * (n - n / 2)) := by
  interval_cases n <;> norm_num [Fin.sum_univ_succ, movingWeightExponent, middleGraphFactor]

/-- The middle graph count bounds the sum of the explicit rank weights. -/
private theorem sum_moving_weight_powers_le {n p : ℕ} (hn : 7 ≤ n) (hp₂ : 2 ≤ p) :
    (∑ j : Fin (n + 1), p ^ movingWeightExponent n j.val) ≤ middleGraphFactor n * p ^ ((n / 2) * (n - n / 2)) := by
  let M := (n / 2) * (n - n / 2)
  have hp : 0 < p := by omega
  by_cases hn' : 16 ≤ n
  · have hM : n ≤ M := by
      have := weighted_moving_rank_exponent_le hn' (j := 0) (Nat.zero_le n)
      change 0 / 2 + (n - 0) * (0 / 2 + 1) ≤ M - n at this
      simp at this
      omega
    have hncount : n + 1 ≤ p ^ n := by
      have htwo (k : ℕ) : k + 1 ≤ 2 ^ k := by
        induction k with
        | zero => decide
        | succ k ih => rw [pow_succ]; omega
      exact (htwo n).trans (Nat.pow_le_pow_left hp₂ n)
    simp only [middleGraphFactor, if_neg (show n ≠ 7 by omega), one_mul]
    calc
      _ ≤ ∑ _ : Fin (n + 1), p ^ (M - n) := Finset.sum_le_sum (fun j _ =>
        Nat.pow_le_pow_right hp (weighted_moving_rank_exponent_le hn' (Nat.le_of_lt_succ j.isLt)))
      _ = (n + 1) * p ^ (M - n) := by simp
      _ ≤ p ^ n * p ^ (M - n) := Nat.mul_le_mul_right _ hncount
      _ = p ^ M := by rw [← pow_add, Nat.add_sub_of_le hM]
  · have hbinary := sum_moving_weights_binary hn (by omega : n < 16)
    change (∑ j : Fin (n + 1), 2 ^ movingWeightExponent n j.val) ≤ middleGraphFactor n * 2 ^ M at hbinary
    have hexp : ∀ j : Fin (n + 1), movingWeightExponent n j.val ≤ M := by
      intro j
      have hj := j.isLt
      dsimp [M]
      interval_cases n <;> interval_cases (j : ℕ) <;> decide
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ M)
    calc
      2 ^ M * (∑ j : Fin (n + 1), p ^ movingWeightExponent n j.val) =
          ∑ j : Fin (n + 1), 2 ^ M * p ^ movingWeightExponent n j.val := Finset.mul_sum ..
      _ ≤ ∑ j : Fin (n + 1), p ^ M * 2 ^ movingWeightExponent n j.val := by
        apply Finset.sum_le_sum
        intro j _
        let e := movingWeightExponent n j.val
        have he : e ≤ M := hexp j
        have hM' : M = e + (M - e) := (Nat.add_sub_of_le he).symm
        change 2 ^ M * p ^ e ≤ p ^ M * 2 ^ e
        calc
          _ = (2 ^ e * p ^ e) * 2 ^ (M - e) := by
            conv_lhs => rw [hM', pow_add]
            ac_rfl
          _ ≤ (2 ^ e * p ^ e) * p ^ (M - e) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp₂ _)
          _ = _ := by
            conv_rhs => rw [hM', pow_add]
            ac_rfl
      _ = p ^ M * (∑ j : Fin (n + 1), 2 ^ movingWeightExponent n j.val) := (Finset.mul_sum ..).symm
      _ ≤ p ^ M * (middleGraphFactor n * 2 ^ M) := Nat.mul_le_mul_left _ hbinary
      _ = 2 ^ M * (middleGraphFactor n * p ^ M) := by ac_rfl

open Classical in
set_option maxHeartbeats 1000000 in
/-- In sufficiently large moving rank, the total invariant codimension weight
is bounded by the ordinary subspace count, with no common block dimension. -/
theorem sum_large_moving_weights_le_card_submodules {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Fintype (⊤ : Subgroup G)]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (ρ : G →* V ≃ₗ[ZMod p] V) {n : ℕ} (hn : 7 ≤ n)
    (hw : Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup G) ρ).ker = n)
    [Fintype {D : Submodule (ZMod p) V //
      D ≤ (subgroup_average (⊤ : Subgroup G) ρ).ker ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D}] :
    let W := (subgroup_average (⊤ : Subgroup G) ρ).ker
    (∑ D : {D : Submodule (ZMod p) V // D ≤ W ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D},
      p ^ (n - Module.finrank (ZMod p) D.val)) ≤ Nat.card (Submodule (ZMod p) W) := by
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
  let M := (n / 2) * (n - n / 2)
  have hp₂ := (Fact.out : p.Prime).two_le
  have hgraph : middleGraphFactor n * p ^ M ≤ Nat.card (Submodule F W) := by
    by_cases h : n = 7
    · have htwo := two_graph_ranks_add_two_le_card_submodules (V := W) (p := p) (k := 3) (l := 4)
        (by decide) (by decide) (by rw [hw, h]; decide)
      rw [hw, h] at htwo
      have hsum : 2 * p ^ 12 ≤ Nat.card (Submodule F W) := by
        change p ^ 12 + p ^ 12 + 2 ≤ Nat.card (Submodule F W) at htwo
        omega
      simpa [middleGraphFactor, M, h] using hsum
    · have hg := prime_pow_mul_le_card_submodules_finrank (V := W) (p := p) (k := n / 2)
        (show n / 2 ≤ Module.finrank F W by rw [hw]; exact Nat.div_le_self _ _)
      rw [hw] at hg
      simpa [middleGraphFactor, M, h] using
        hg.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
  change (∑ D : I, _) ≤ _
  rw [hsum]
  calc
    _ ≤ ∑ j : Fin (n + 1), p ^ movingWeightExponent n j.val := by
      apply Finset.sum_le_sum
      intro i _
      have hi := Nat.le_of_lt_succ i.isLt
      let j := i.val
      have hcard : Nat.card (J j) ≤ 2 ^ (j / 2) * p ^ ((n - j) * (j / 2)) :=
        card_invariant_moving_rank_le_two_pow_mul hc hu ρ hi hw
      calc
        _ ≤ (2 ^ (j / 2) * p ^ ((n - j) * (j / 2))) * p ^ (n - j) :=
          Nat.mul_le_mul_right _ hcard
        _ ≤ (p ^ (j / 2) * p ^ ((n - j) * (j / 2))) * p ^ (n - j) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp₂ _))
        _ = p ^ (j / 2 + (n - j) * (j / 2 + 1)) := by
          rw [mul_assoc, ← pow_add, ← pow_add, Nat.mul_add, Nat.mul_one]
    _ ≤ middleGraphFactor n * p ^ M := sum_moving_weight_powers_le hn hp₂
    _ ≤ _ := hgraph

set_option maxHeartbeats 1500000 in
/-- Large saturated moving spaces fit in the central coefficient model. -/
theorem split_coprime_projection_fiber_le_of_large_moving_space
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (Y J : Subgroup G) (hu : (Nat.card J).Coprime (p - 1))
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ Y, ∀ v ∈ L, ρ g v ∈ L) [Fintype (⊤ : Subgroup J)]
    (hn : 7 ≤ Module.finrank (ZMod p)
      (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker) :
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
  let I := {D : Submodule F (V ⧸ M) // D ≤ W ∧ ∀ g, ∀ v ∈ D, τ g v ∈ D}
  let Z := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype Z := Fintype.ofFinite _
  let : Fintype I := Fintype.ofFinite _
  let n := Module.finrank F W
  have hcJ := hc.coprime_dvd_right
    ((Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd)
  have hr := top_card_cast_ne_zero_of_coprime hcJ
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
  refine hs.trans ((card_submodule_mul_le_of_isCompl_of_bound
    (isCompl_fixed_averaging_kernel (⊤ : Subgroup J) τ hr)
    (sum_large_moving_weights_le_card_submodules hcJ hu τ hn rfl)).trans ?_)
  let f := L.mapQ M LinearMap.id (le_invariantSpan (ρ.comp J.subtype) L)
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨v, rfl⟩ := M.mkQ_surjective x
    exact ⟨L.mkQ v, rfl⟩
  exact Nat.card_le_card_of_injective (Submodule.comap f) (Submodule.comap_injective_of_surjective hf)

/-- The central model applies when each saturated moving space is in either rank range. -/
theorem split_coprime_comparison_of_small_or_large_moving_spaces
    {G V T : Type*} [Group G] [Finite G] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ Y, ∀ v ∈ L, ρ g v ∈ L)
    (hd : 9 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hranks : ∀ J : Subgroup G, Y ≤ J →
      let _ : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
      let d := Module.finrank (ZMod p)
        (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker
      d ≤ 3 ∨ 7 ≤ d)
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
  rcases hranks J hYJ with hsmall | hlarge
  · exact split_coprime_projection_fiber_le_of_small_moving_space hc hu Y J ρ L hL (Nat.le_trans (by decide : 4 ≤ 9) hd) hsmall
  · let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
    have hdiv : Nat.card J ∣ Nat.card G :=
      (Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd
    exact split_coprime_projection_fiber_le_of_large_moving_space hc Y J
      (hu.coprime_dvd_left hdiv) ρ L hL hlarge

/-- Transfer the fiber comparisons through a coprime transitive restriction. -/
theorem coprime_restricted_comparison_of_small_or_large_moving_spaces
    {G E V T : Type*} [Group G] [Finite G] [Group E] [Finite E] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (P : Subgroup G) (hc : p.Coprime (Nat.card P)) (hu : (Nat.card P).Coprime (p - 1))
    (ht : ∀ g : G, ∃ t ∈ P, ∃ x ∈ B.map S.rightHom, t * x = g)
    (hi : ((B.map S.rightHom).subgroupOf P).index = Nat.card T)
    (he : Nat.card {J : Subgroup P // (B.map S.rightHom).subgroupOf P ≤ J} ≤ Nat.card (Subgroup T))
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      9 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hranks :
      let Y := (B.map S.rightHom).subgroupOf P
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp P.subtype)
      ∀ J : Subgroup P, Y ≤ J →
        let _ : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
        let d := Module.finrank (ZMod p)
          (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker
        d ≤ 3 ∨ 7 ≤ d) :
    let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
    let D := Multiplicative (V ⧸ L) × T
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let Y := (B.map S.rightHom).subgroupOf P
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp P.subtype)
  let A := Multiplicative V ⋊[linearActionMulAut ρ] P
  let : Finite A := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hidx, f, _⟩ := coprime_restricted_linear_interval S B P hc ht
  obtain ⟨hcard, hcount⟩ := split_coprime_comparison_of_small_or_large_moving_spaces hc hu Y ρ L hL hd hranks hi he
  exact ⟨hcard.trans hidx, (Finite.card_le_of_embedding f).trans hcount⟩

end LeftToSolve.MO242299
