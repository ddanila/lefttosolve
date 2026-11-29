import FaroRelabel

namespace A394819

open OMA.S_oeis_a394819

def fullLabelWords (n width : ℕ) : Set (List ℕ) :=
  {word | LabelGenerated n width word ∧ ∀ i : Fin n, word.count i.val = width}

def canonicalFullWords (n width : ℕ) : Set (List ℕ) :=
  {word | word ∈ fullLabelWords n width ∧ canonical word = word}

/-- Canonical representatives and label permutations uniquely describe full
label words, since every label is present. -/
noncomputable def canonicalFullEquiv {n width : ℕ} (hw : 0 < width) :
    (canonicalFullWords n width × Equiv.Perm (Fin n)) ≃ fullLabelWords n width := by
  let act : canonicalFullWords n width × Equiv.Perm (Fin n) → fullLabelWords n width :=
    fun ⟨word, σ⟩ =>
      ⟨word.val.map (relabel σ), relabel_generated σ word.property.1.1, fun i => by
        have h := count_relabel σ word.val (σ.symm i)
        rw [σ.apply_symm_apply] at h
        rw [h]
        exact word.property.1.2 (σ.symm i)⟩
  apply Equiv.ofBijective act
  constructor
  · rintro ⟨u, σ⟩ ⟨v, τ⟩ h
    have he : u.val.map (relabel σ) = v.val.map (relabel τ) := congrArg Subtype.val h
    have hc := congrArg canonical he
    rw [canonical_map _ (relabel_injective σ), canonical_map _ (relabel_injective τ),
      u.property.2, v.property.2] at hc
    have huv : u = v := Subtype.ext hc
    subst v
    congr 1
    ext i
    have hcount : u.val.count i.val = width := u.property.1.2 i
    have hm : i.val ∈ u.val := List.count_pos_iff.mp (by rw [hcount]; exact hw)
    have hl := List.map_inj_left.mp he i.val hm
    rw [relabel_lt σ i.isLt, relabel_lt τ i.isLt] at hl
    exact hl
  · intro word
    obtain ⟨σ, hs⟩ := canonical_relabel_full hw word.property.1 word.property.2
    obtain ⟨hg, hc, hfix⟩ := canonical_full hw word.property.1 word.property.2
    let u : canonicalFullWords n width := ⟨canonical word.val, ⟨hg, hc⟩, hfix⟩
    exact ⟨(u, σ), Subtype.ext hs⟩

/-- Each canonical word contributes one full deck for each label permutation. -/
theorem permutationCount_eq_factorial_mul {n width : ℕ} (hw : 0 < width) :
    permutationCount n width = (canonicalFullWords n width).encard * (n.factorial : ℕ∞) := by
  rw [permutationCount_eq_label_encard hw]
  change (fullLabelWords n width).encard = _
  change ENat.card (fullLabelWords n width) = _
  have hp : ENat.card (Equiv.Perm (Fin n)) = (n.factorial : ℕ∞) := by
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [← ENat.card_congr (canonicalFullEquiv hw), ENat.card_prod, hp]
  rfl

end A394819
