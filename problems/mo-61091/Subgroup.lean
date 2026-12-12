import OMAStatements.S_mo_61091

open OMA.S_mo_61091

namespace MO61091

theorem restrict_t1_finite {G : Type} [Group G] (H : Subgroup G) (f : G → ℂ)
    (hf : t1Norm G f < ⊤) : t1Norm H (fun x => f x) < ⊤ := by
  classical
  unfold t1Norm at hf ⊢
  obtain ⟨_, ⟨a, b, hab, rfl⟩, hcost⟩ := sInf_lt_iff.mp hf
  refine sInf_lt_iff.mpr ⟨_, ⟨fun s t => a s t, fun s t => b s t,
    fun s t => hab s t, rfl⟩, ?_⟩
  apply lt_of_le_of_lt _ hcost
  apply add_le_add
  · apply iSup_le
    intro s
    exact (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun t => (‖a s t‖₊ : ENNReal))).trans
      (le_iSup (fun s : G => ∑' t : G, (‖a s t‖₊ : ENNReal)) s)
  · apply iSup_le
    intro t
    exact (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun s => (‖b s t‖₊ : ENNReal))).trans
      (le_iSup (fun t : G => ∑' s : G, (‖b s t‖₊ : ENNReal)) t)

open Classical in
private theorem fiber_cost {G : Type} [Group G] (H : Subgroup G)
    (q : G ⧸ H) (a : H → ENNReal) :
    (∑' t : G, if h : (QuotientGroup.mk t : G ⧸ H) = q then
      a ⟨q.out⁻¹ * t, QuotientGroup.eq.mp (q.out_eq'.trans h.symm)⟩ else 0) =
      ∑' x : H, a x := by
  classical
  let T : Set G := {t | (QuotientGroup.mk t : G ⧸ H) = q}
  let e : H ≃ T :=
    { toFun := fun x => ⟨q.out * x, by
        change QuotientGroup.mk (q.out * (x : G)) = q
        rw [QuotientGroup.mk_mul_of_mem _ x.property, QuotientGroup.out_eq']⟩
      invFun := fun t => ⟨q.out⁻¹ * t, QuotientGroup.eq.mp (q.out_eq'.trans t.property.symm)⟩
      left_inv := fun _ => Subtype.ext (by simp)
      right_inv := fun _ => Subtype.ext (by simp) }
  let v (t : G) : ENNReal := if h : t ∈ T then
    a ⟨q.out⁻¹ * t, QuotientGroup.eq.mp (q.out_eq'.trans h.symm)⟩ else 0
  change (∑' t, v t) = _
  have hv : T.indicator v = v := by
    funext t
    by_cases h : t ∈ T <;> simp [h, v]
  calc
    _ = ∑' t : T, v t := by rw [tsum_subtype, hv]
    _ = ∑' t : T, a (e.symm t) := tsum_congr fun t => by
      dsimp [v]
      rw [dif_pos t.property]
      rfl
    _ = _ := e.symm.tsum_eq a

/-- An indicator on a subgroup extends to the same set in the ambient
group by taking its two kernels separately on each left coset. -/
theorem extend_indicator_t1_finite {G : Type} [Group G] (H : Subgroup G)
    (U : Set H) (hf : t1Norm H (U.indicator (fun _ => (1 : ℂ))) < ⊤) :
    t1Norm G ((Subtype.val '' U : Set G).indicator (fun _ => (1 : ℂ))) < ⊤ := by
  classical
  unfold t1Norm at hf ⊢
  obtain ⟨_, ⟨a, b, hab, rfl⟩, hcost⟩ := sInf_lt_iff.mp hf
  let q (x : G) : G ⧸ H := QuotientGroup.mk x
  let coord (q' : G ⧸ H) (x : G) (h : q x = q') : H :=
    ⟨q'.out⁻¹ * x, QuotientGroup.eq.mp (q'.out_eq'.trans h.symm)⟩
  let a' (s t : G) : ℂ :=
    if h : q t = q s then a (coord (q s) s rfl) (coord (q s) t h) else 0
  let b' (s t : G) : ℂ :=
    if h : q s = q t then b (coord (q t) s h) (coord (q t) t rfl) else 0
  have hd (s t : G) :
      (Subtype.val '' U : Set G).indicator (fun _ => (1 : ℂ)) (s⁻¹ * t) = a' s t + b' s t := by
    by_cases h : q t = q s
    · have hcoord : coord (q t) s h.symm = coord (q s) s rfl := Subtype.ext (by simp [coord, h])
      have hcoord' : coord (q t) t rfl = coord (q s) t h := Subtype.ext (by simp [coord, h])
      let x := coord (q s) s rfl
      let y := coord (q s) t h
      have hxy : ((x⁻¹ * y : H) : G) = s⁻¹ * t := by simp [x, y, coord, mul_assoc]
      have hmem : s⁻¹ * t ∈ (Subtype.val '' U : Set G) ↔ x⁻¹ * y ∈ U := by
        rw [← hxy]
        exact Subtype.val_injective.mem_set_image
      simpa only [a', b', dif_pos h, dif_pos h.symm, hcoord, hcoord',
        Set.indicator, hmem] using hab x y
    · have hn : s⁻¹ * t ∉ H := fun hm => h (QuotientGroup.eq.mpr hm).symm
      have hnu : s⁻¹ * t ∉ (Subtype.val '' U : Set G) := by
        rintro ⟨u, _, hu⟩
        exact hn (hu ▸ u.property)
      simp [a', b', h, Ne.symm h, hnu]
  have hrow (s : G) : (∑' t : G, (‖a' s t‖₊ : ENNReal)) =
      ∑' y : H, (‖a (coord (q s) s rfl) y‖₊ : ENNReal) := by
    rw [← fiber_cost H (q s)]
    apply tsum_congr
    intro t
    by_cases h : q t = q s <;> simp [a', h, q, coord]
  have hcol (t : G) : (∑' s : G, (‖b' s t‖₊ : ENNReal)) =
      ∑' x : H, (‖b x (coord (q t) t rfl)‖₊ : ENNReal) := by
    rw [← fiber_cost H (q t)]
    apply tsum_congr
    intro s
    by_cases h : q s = q t <;> simp [b', h, q, coord]
  refine sInf_lt_iff.mpr ⟨_, ⟨a', b', hd, rfl⟩, ?_⟩
  apply lt_of_le_of_lt _ hcost
  apply add_le_add
  · exact iSup_le fun s => (hrow s).le.trans
      (le_iSup (fun x : H => ∑' y : H, (‖a x y‖₊ : ENNReal)) (coord (q s) s rfl))
  · exact iSup_le fun t => (hcol t).le.trans
      (le_iSup (fun y : H => ∑' x : H, (‖b x y‖₊ : ENNReal)) (coord (q t) t rfl))

private theorem countable_generated {G : Type} [Group G] {A : Set G} (hA : A.Countable) :
    Countable (Subgroup.closure A) := by
  let : Countable A := hA
  rw [FreeGroup.closure_eq_range]
  let : Countable (FreeGroup A) := by unfold FreeGroup; infer_instance
  exact Set.countable_range (FreeGroup.lift ((↑) : A → G))

/-- The full assertion follows from its restriction to countable groups. -/
theorem problem_of_countable_groups
    (solve : ∀ (G : Type) [Group G] [Countable G],
      (∃ f : G → ℂ, t1Norm G f < ⊤ ∧ ∑' x : G, (‖f x‖₊ : ENNReal) ^ 2 = ⊤) →
      ∃ U : Set G, U.Infinite ∧ t1Norm G (U.indicator (fun _ => (1 : ℂ))) < ⊤) :
    type_of% @OMA.S_mo_61091.main := by
  classical
  intro G _ ⟨f, hf, hsum⟩
  let w (x : G) : ENNReal := (‖f x‖₊ : ENNReal) ^ 2
  have hw : (∑' x, w x) = ⊤ := hsum
  rw [ENNReal.tsum_eq_iSup_sum] at hw
  have hex (n : ℕ) : ∃ A : Finset G, (n : ENNReal) < ∑ x ∈ A, w x := by
    apply lt_iSup_iff.mp
    rw [hw]
    exact ENNReal.natCast_lt_top _
  choose A hA using hex
  let V : Set G := ⋃ n : ℕ, (A n : Set G)
  have hV : V.Countable := Set.countable_iUnion fun n => (A n).finite_toSet.countable
  let H := Subgroup.closure V
  let : Countable H := countable_generated hV
  have hsub : (∑' x : H, w x) = ⊤ := by
    apply top_unique
    rw [← ENNReal.iSup_natCast]
    apply iSup_le
    intro n
    have han : (A n : Set G) ⊆ (H : Set G) :=
      fun x hx => Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨n, hx⟩)
    exact (hA n).le.trans ((Finset.tsum_subtype (A n) w).ge.trans
      (ENNReal.tsum_mono_subtype w han))
  obtain ⟨U, hU, hUf⟩ := solve H
    ⟨fun x => f x, restrict_t1_finite H f hf, hsub⟩
  exact ⟨Subtype.val '' U, hU.image Subtype.val_injective.injOn,
    extend_indicator_t1_finite H U hUf⟩

end MO61091
