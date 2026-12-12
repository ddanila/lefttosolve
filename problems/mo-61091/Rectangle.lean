import OMAStatements.S_mo_61091

open OMA.S_mo_61091

namespace MO61091

open Classical in
/-- Count the edges labelled by \(U\) in the rectangle \(S\times T\). -/
noncomputable def edgeCount {G : Type} [Group G] (U : Set G) (S T : Finset G) : ℕ :=
  (S.product T).filter (fun (s, t) => s⁻¹ * t ∈ U) |>.card

theorem rectangle_bound_of_indicator {G : Type} [Group G] (U : Set G)
    (hf : t1Norm G (U.indicator (fun _ => (1 : ℂ))) < ⊤) :
    ∃ K : ℕ, ∀ S T : Finset G, edgeCount U S T ≤ K * (S.card + T.card) := by
  classical
  unfold t1Norm at hf
  obtain ⟨_, ⟨a, b, hab, rfl⟩, hcost⟩ := sInf_lt_iff.mp hf
  let R : ENNReal := ⨆ s : G, ∑' t : G, (‖a s t‖₊ : ENNReal)
  let C : ENNReal := ⨆ t : G, ∑' s : G, (‖b s t‖₊ : ENNReal)
  obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt hcost.ne
  have hR : R ≤ (K : ENNReal) := (le_self_add : R ≤ R + C).trans hK.le
  have hC : C ≤ (K : ENNReal) := (le_add_self : C ≤ R + C).trans hK.le
  refine ⟨K, fun S T => ?_⟩
  have hpoint (s t : G) : (if s⁻¹ * t ∈ U then (1 : ENNReal) else 0) ≤
      (‖a s t‖₊ : ENNReal) + (‖b s t‖₊ : ENNReal) := by
    have h := ENNReal.coe_le_coe.mpr (nnnorm_add_le (a s t) (b s t))
    rw [← hab, ENNReal.coe_add] at h
    by_cases hm : s⁻¹ * t ∈ U
    · simpa [hm] using h
    · simp [hm]
  have hrow (s : G) : (∑ t ∈ T, (‖a s t‖₊ : ENNReal)) ≤ K :=
    ((ENNReal.sum_le_tsum T).trans
      (le_iSup (fun s : G => ∑' t : G, (‖a s t‖₊ : ENNReal)) s)).trans hR
  have hcol (t : G) : (∑ s ∈ S, (‖b s t‖₊ : ENNReal)) ≤ K :=
    ((ENNReal.sum_le_tsum S).trans
      (le_iSup (fun t : G => ∑' s : G, (‖b s t‖₊ : ENNReal)) t)).trans hC
  have hcount : (edgeCount U S T : ENNReal) =
      ∑ s ∈ S, ∑ t ∈ T, if s⁻¹ * t ∈ U then (1 : ENNReal) else 0 := by
    rw [edgeCount, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
      Finset.product_eq_sprod, Finset.sum_product]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    split; all_goals simp_all
  have hbound : (edgeCount U S T : ENNReal) ≤ (K : ENNReal) * (S.card + T.card) := by
    rw [hcount]
    calc
      _ ≤ ∑ s ∈ S, ∑ t ∈ T, ((‖a s t‖₊ : ENNReal) + (‖b s t‖₊ : ENNReal)) :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => hpoint s t
      _ = (∑ s ∈ S, ∑ t ∈ T, (‖a s t‖₊ : ENNReal)) +
          (∑ t ∈ T, ∑ s ∈ S, (‖b s t‖₊ : ENNReal)) := by
        simp only [Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_comm
      _ ≤ (∑ _s ∈ S, (K : ENNReal)) + ∑ _t ∈ T, (K : ENNReal) :=
        add_le_add (Finset.sum_le_sum fun s _ => hrow s)
          (Finset.sum_le_sum fun t _ => hcol t)
      _ = _ := by simp [nsmul_eq_mul, mul_add, mul_comm]
  exact_mod_cast hbound

private theorem indicator_sum_bound {X : Type} (P : X → Prop) [DecidablePred P]
    {K : ℕ} (f : {x // P x} → Fin K) (hf : Function.Injective f) :
    (∑' x : X, if P x then (1 : ENNReal) else 0) ≤ K := by
  have h := ENNReal.tsum_comp_le_tsum_of_injective hf (fun _ => (1 : ENNReal))
  change (∑' _ : {x // P x}, (1 : ENNReal)) ≤ _ at h
  have heq : (∑' x : X, if P x then (1 : ENNReal) else 0) =
      ∑' _ : {x // P x}, (1 : ENNReal) := by
    calc
      _ = ∑' x : X, ({x | P x} : Set X).indicator (fun _ => (1 : ENNReal)) x := by
        apply tsum_congr
        intro x
        by_cases hx : P x <;> simp [hx]
      _ = _ := (tsum_subtype ({x | P x} : Set X) (fun _ => (1 : ENNReal))).symm
  rw [heq]
  simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_one] using h

/-- A linear bound on the number of edges in rectangles gives a bounded
decomposition by assigning each edge to one of the slots at its endpoints. -/
theorem indicator_of_rectangle_bound {G : Type} [Group G] (U : Set G) (K : ℕ)
    (bound : ∀ S T : Finset G, edgeCount U S T ≤ K * (S.card + T.card)) :
    t1Norm G (U.indicator (fun _ => (1 : ℂ))) < ⊤ := by
  classical
  let Edge := {p : G × G // p.1⁻¹ * p.2 ∈ U}
  let l (e : Edge) : Sum G G := Sum.inl e.val.1
  let r (e : Edge) : Sum G G := Sum.inr e.val.2
  let slots (e : Edge) := ({l e, r e} : Finset (Sum G G)).product (Finset.univ : Finset (Fin K))
  have hall (F : Finset Edge) : F.card ≤ (F.biUnion slots).card := by
    let S := F.image fun e => e.val.1
    let T := F.image fun e => e.val.2
    have hF : F.card ≤ edgeCount U S T := by
      rw [edgeCount, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
      apply Finset.card_le_card
      intro p hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ he, Finset.mem_image_of_mem _ he⟩,
          e.property⟩
    have hslots : F.biUnion slots =
        (S.disjSum T).product (Finset.univ : Finset (Fin K)) := by
      ext ⟨v, i⟩
      cases v <;> simp [slots, l, r, S, T, Finset.mem_biUnion, eq_comm]
    rw [hslots, Finset.product_eq_sprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_disjSum,
      mul_comm]
    exact hF.trans (bound S T)
  obtain ⟨pick, hpick, hslots⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective slots).mp hall
  have hend (e : Edge) : (pick e).1 = l e ∨ (pick e).1 = r e := by
    simpa [slots] using (Finset.mem_product.mp (hslots e)).1
  let L (s t : G) : Prop := ∃ h : s⁻¹ * t ∈ U, (pick ⟨(s,t), h⟩).1 = Sum.inl s
  let R (s t : G) : Prop := ∃ h : s⁻¹ * t ∈ U, (pick ⟨(s,t), h⟩).1 = Sum.inr t
  let a (s t : G) : ℂ := if L s t then 1 else 0
  let b (s t : G) : ℂ := if R s t then 1 else 0
  have hd (s t : G) : U.indicator (fun _ => (1 : ℂ)) (s⁻¹ * t) = a s t + b s t := by
    by_cases h : s⁻¹ * t ∈ U
    · rcases hend ⟨(s,t),h⟩ with hl | hr
      · have hl' : L s t := ⟨h, hl⟩
        have hr' : ¬ R s t := by
          rintro ⟨_, hh⟩
          exact Sum.inl_ne_inr (hl.symm.trans hh)
        simp [h, a, b, hl', hr']
      · have hr' : R s t := ⟨h, hr⟩
        have hl' : ¬ L s t := by
          rintro ⟨_, hh⟩
          exact Sum.inl_ne_inr (hh.symm.trans hr)
        simp [h, a, b, hl', hr']
    · simp [h, a, b, L, R]
  have hL (s : G) : (∑' t : G, (‖a s t‖₊ : ENNReal)) ≤ K := by
    let e (t : {t : G // L s t}) : Edge := ⟨(s,t), t.property.choose⟩
    let f (t : {t : G // L s t}) := (pick (e t)).2
    have hf : Function.Injective f := by
      intro x y heq
      have hh : pick (e x) = pick (e y) :=
        Prod.ext (x.property.choose_spec.trans y.property.choose_spec.symm) heq
      exact Subtype.ext (congrArg (fun p : Edge => p.val.2) (hpick hh))
    refine le_trans (le_of_eq ?_) (indicator_sum_bound (L s) f hf)
    apply tsum_congr
    intro t
    by_cases h : L s t <;> simp [a, h]
  have hR (t : G) : (∑' s : G, (‖b s t‖₊ : ENNReal)) ≤ K := by
    let e (s : {s : G // R s t}) : Edge := ⟨(s,t), s.property.choose⟩
    let f (s : {s : G // R s t}) := (pick (e s)).2
    have hf : Function.Injective f := by
      intro x y heq
      have hh : pick (e x) = pick (e y) :=
        Prod.ext (x.property.choose_spec.trans y.property.choose_spec.symm) heq
      exact Subtype.ext (congrArg (fun p : Edge => p.val.1) (hpick hh))
    refine le_trans (le_of_eq ?_) (indicator_sum_bound (fun s => R s t) f hf)
    apply tsum_congr
    intro s
    by_cases h : R s t <;> simp [b, h]
  unfold t1Norm
  refine sInf_lt_iff.mpr ⟨_, ⟨a, b, hd, rfl⟩, ?_⟩
  exact (add_le_add (iSup_le hL) (iSup_le hR)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top _, ENNReal.natCast_lt_top _⟩)

theorem indicator_finite_iff_rectangle_bound {G : Type} [Group G] (U : Set G) :
    t1Norm G (U.indicator (fun _ => (1 : ℂ))) < ⊤ ↔
      ∃ K : ℕ, ∀ S T : Finset G, edgeCount U S T ≤ K * (S.card + T.card) :=
  ⟨rectangle_bound_of_indicator U, fun ⟨K, h⟩ => indicator_of_rectangle_bound U K h⟩

end MO61091
