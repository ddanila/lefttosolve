import Mathlib
import MO481653.Configuration

namespace MO481653

open SimpleGraph
open scoped Classical

variable {V : Type*} {d : V → ℕ}

def SimplePairing (p : Pairing (Stub d)) : Prop :=
  (∀ x, (p.val x).1 ≠ x.1) ∧
  ∀ v, Function.Injective (fun i : Fin (d v) => (p.val ⟨v, i⟩).1)

abbrev StubLabels (d : V → ℕ) (G : SimpleGraph V) :=
  ∀ v, Fin (d v) ≃ G.neighborSet v

private noncomputable def labelsOfPairing (p : Pairing (Stub d)) (hp : SimplePairing p) :
    StubLabels d (pairingGraph p) := fun v =>
  Equiv.ofBijective
    (fun i => ⟨(p.val ⟨v, i⟩).1, (hp.1 ⟨v, i⟩).symm, ⟨v, i⟩, rfl, rfl⟩)
    ⟨fun _ _ h => hp.2 v (congrArg Subtype.val h), by
      rintro ⟨w, _, ⟨⟨u,i⟩, rfl, hi⟩⟩
      exact ⟨i, Subtype.ext hi⟩⟩

private def labelDartEquiv {G : SimpleGraph V} (L : StubLabels d G) : Stub d ≃ G.Dart where
  toFun x := ⟨⟨x.1, (L x.1 x.2).val⟩, (L x.1 x.2).property⟩
  invFun x := ⟨x.fst, (L x.fst).symm ⟨x.snd, x.adj⟩⟩
  left_inv := by
    rintro ⟨v, i⟩
    change (⟨v, (L v).symm (L v i)⟩ : Stub d) = _
    rw [Equiv.symm_apply_apply]
  right_inv := by
    intro x
    apply Dart.ext
    apply Prod.ext
    · rfl
    · change (L x.fst ((L x.fst).symm ⟨x.snd, x.adj⟩)).val = x.snd
      rw [Equiv.apply_symm_apply]

private def pairingOfLabels {G : SimpleGraph V} (L : StubLabels d G) : Pairing (Stub d) := by
  let e := labelDartEquiv L
  let f (x : Stub d) := e.symm (e x).symm
  have hi : Function.Involutive f := by
    intro x
    simp [f]
  exact ⟨hi.toPerm f, hi, fun x h =>
    (e x).symm_ne (by simpa [f] using congrArg e h)⟩

private theorem pairingOfLabels_apply {G : SimpleGraph V} (L : StubLabels d G)
    (v : V) (i : Fin (d v)) :
    (pairingOfLabels L).val ⟨v, i⟩ =
      ⟨(L v i).val, (L (L v i).val).symm ⟨v, (L v i).property.symm⟩⟩ := rfl

private theorem pairingOfLabels_simple {G : SimpleGraph V} (L : StubLabels d G) :
    SimplePairing (pairingOfLabels L) := by
  constructor
  · rintro ⟨v, i⟩
    exact (L v i).property.ne.symm
  · intro v i j h
    exact (L v).injective (Subtype.ext h)

private theorem pairingOfLabels_graph {G : SimpleGraph V} (L : StubLabels d G) :
    pairingGraph (pairingOfLabels L) = G := by
  ext u v
  change (u ≠ v ∧ ∃ x : Stub d, x.1 = u ∧ ((pairingOfLabels L).val x).1 = v) ↔ G.Adj u v
  constructor
  · rintro ⟨_, ⟨⟨x,i⟩, rfl, hi⟩⟩
    rw [pairingOfLabels_apply] at hi
    exact hi ▸ (L x i).property
  · intro h
    refine ⟨h.ne, ⟨u, (L u).symm ⟨v, h⟩⟩, rfl, ?_⟩
    rw [pairingOfLabels_apply]
    change (L u ((L u).symm ⟨v, h⟩)).val = v
    rw [Equiv.apply_symm_apply]

private theorem transport_label_value {G H : SimpleGraph V} (h : G = H)
    (L : StubLabels d G) (v : V) (i : Fin (d v)) :
    (((h ▸ L : StubLabels d H) v i).val) = (L v i).val := by
  subst H
  rfl

private noncomputable def pairingLabelsEquiv (d : V → ℕ) (G : SimpleGraph V) :
    {p : Pairing (Stub d) // SimplePairing p ∧ pairingGraph p = G} ≃ StubLabels d G where
  toFun p := p.property.2 ▸ labelsOfPairing p.val p.property.1
  invFun L := ⟨pairingOfLabels L, pairingOfLabels_simple L, pairingOfLabels_graph L⟩
  left_inv := by
    rintro ⟨p, hp, rfl⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    let e := labelDartEquiv (labelsOfPairing p hp)
    change e.symm (e x).symm = p.val x
    apply e.injective
    rw [Equiv.apply_symm_apply]
    apply Dart.ext
    apply Prod.ext
    · rfl
    · change x.1 = (p.val (p.val x)).1
      rw [p.property.1]
  right_inv L := by
    funext v
    ext i
    exact transport_label_value (pairingOfLabels_graph L)
      (labelsOfPairing (pairingOfLabels L) (pairingOfLabels_simple L)) v i

abbrev DegreeProfile (d : V → ℕ) :=
  {G : SimpleGraph V // ∀ v, Nat.card (G.neighborSet v) = d v}

private theorem profileOfLabels {G : SimpleGraph V} (L : StubLabels d G) (v : V) :
    Nat.card (G.neighborSet v) = d v := by
  rw [← Nat.card_congr (L v), Nat.card_fin]

private theorem label_card [Fintype V] (G : DegreeProfile d) :
    Nat.card (StubLabels d G.val) = ∏ v, (d v).factorial := by
  rw [Nat.card_pi]
  apply Finset.prod_congr rfl
  intro v _
  let e : Fin (d v) ≃ G.val.neighborSet v :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, G.property])
  rw [Nat.card_congr (Equiv.equivCongr (Equiv.refl _) e.symm)]
  change Nat.card (Equiv.Perm (Fin (d v))) = (d v).factorial
  rw [Nat.card_perm, Nat.card_fin]

noncomputable local instance pairingFintype' {α : Type*} [Fintype α] : Fintype (Pairing α) := by
  unfold Pairing
  infer_instance

theorem simplePairings_card [Fintype V] (d : V → ℕ) (Q : SimpleGraph V → Prop) :
    Nat.card {p : Pairing (Stub d) // SimplePairing p ∧ Q (pairingGraph p)} =
      Nat.card {G : DegreeProfile d // Q G.val} * ∏ v, (d v).factorial := by
  let A := {p : Pairing (Stub d) // SimplePairing p ∧ Q (pairingGraph p)}
  let B := {G : DegreeProfile d // Q G.val}
  let f (p : A) : B :=
    ⟨⟨pairingGraph p.val, profileOfLabels (labelsOfPairing p.val p.property.1)⟩, p.property.2⟩
  have he (G : B) : {p : A // f p = G} ≃ StubLabels d G.val.val :=
    (show {p : A // f p = G} ≃ {p : Pairing (Stub d) // SimplePairing p ∧ pairingGraph p = G.val.val} from
      { toFun := fun p => ⟨p.val.val, p.val.property.1,
          congrArg (fun g : B => g.val.val) p.property⟩
        invFun := fun p => ⟨⟨p.val, p.property.1, p.property.2.symm ▸ G.property⟩,
          Subtype.ext (Subtype.ext p.property.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }).trans (pairingLabelsEquiv d G.val.val)
  change Nat.card A = Nat.card B * _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simp_rw [fun G : B => Nat.card_congr (he G), fun G : B => label_card G.val]
  simp [Nat.card_eq_fintype_card]

noncomputable def degreeGraphFraction (d : V → ℕ) (Q : SimpleGraph V → Prop) : ℝ :=
  (Nat.card {G : DegreeProfile d // Q G.val} : ℝ) / (Nat.card (DegreeProfile d) : ℝ)

noncomputable def simplePairingFraction (d : V → ℕ) : ℝ :=
  (Nat.card {p : Pairing (Stub d) // SimplePairing p} : ℝ) / (Nat.card (Pairing (Stub d)) : ℝ)

theorem simplePairings_card_all [Fintype V] (d : V → ℕ) :
    Nat.card {p : Pairing (Stub d) // SimplePairing p} =
      Nat.card (DegreeProfile d) * ∏ v, (d v).factorial := by
  calc
    _ = Nat.card {p : Pairing (Stub d) // SimplePairing p ∧ True} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
    _ = _ := by
      rw [simplePairings_card d (fun _ => True)]
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)]

theorem degreeGraphFraction_eq_conditioned [Fintype V] (d : V → ℕ) (Q : SimpleGraph V → Prop) :
    degreeGraphFraction d Q =
      (Nat.card {p : Pairing (Stub d) // SimplePairing p ∧ Q (pairingGraph p)} : ℝ) /
        (Nat.card {p : Pairing (Stub d) // SimplePairing p} : ℝ) := by
  rw [degreeGraphFraction, simplePairings_card d Q, simplePairings_card_all, Nat.cast_mul, Nat.cast_mul]
  have hpos : 0 < (∏ v, (d v).factorial : ℕ) :=
    Finset.prod_pos fun _ _ => Nat.factorial_pos _
  exact (mul_div_mul_right _ _ (by exact_mod_cast hpos.ne')).symm

theorem degreeGraphFraction_mul_simplePairingFraction_le [Fintype V] (d : V → ℕ)
    (Q : SimpleGraph V → Prop) :
    degreeGraphFraction d Q * simplePairingFraction d ≤
      (Nat.card {p : Pairing (Stub d) // Q (pairingGraph p)} : ℝ) / (Nat.card (Pairing (Stub d)) : ℝ) := by
  rw [degreeGraphFraction_eq_conditioned, simplePairingFraction]
  let a := (Nat.card {p : Pairing (Stub d) // SimplePairing p ∧ Q (pairingGraph p)} : ℝ)
  let b := (Nat.card {p : Pairing (Stub d) // SimplePairing p} : ℝ)
  let c := (Nat.card (Pairing (Stub d)) : ℝ)
  let e := (Nat.card {p : Pairing (Stub d) // Q (pairingGraph p)} : ℝ)
  change a / b * (b / c) ≤ e / c
  have h : a ≤ e := by
    dsimp only [a, e]
    exact_mod_cast Nat.card_le_card_of_injective
      (fun p : {p : Pairing (Stub d) // SimplePairing p ∧ Q (pairingGraph p)} =>
        (⟨p.val, p.property.2⟩ : {p : Pairing (Stub d) // Q (pairingGraph p)}))
      (fun _ _ hp => Subtype.ext (congrArg (fun z : {p : Pairing (Stub d) // Q (pairingGraph p)} => z.val) hp))
  by_cases hb : b = 0
  · rw [hb, div_zero, zero_mul]
    exact div_nonneg (by dsimp [e]; positivity) (by dsimp [c]; positivity)
  · calc
      _ = a / c := by rw [← mul_div_assoc, div_mul_cancel₀ _ hb]
      _ ≤ _ := div_le_div_of_nonneg_right h (by dsimp [c]; positivity)

end MO481653
