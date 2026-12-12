import Mathlib

namespace Erdos99Local

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At one endpoint of a diameter pair, the diameter vector strictly
separates that endpoint from every other point. -/
theorem diameter_exposes {p q r : E} (hr : r ≠ p) (h : dist r q ≤ dist p q) :
    ⟪r - p, p - q⟫_ℝ < 0 := by
  have hd : ‖r - q‖ ^ 2 ≤ ‖p - q‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    gcongr
  rw [show r - q = (r - p) + (p - q) by abel, norm_add_sq_real] at hd
  have hrp : 0 < ‖r - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hr)
  nlinarith only [hd, sq_pos_of_pos hrp]

/-- Two points in the closed half-unit ball can be unit separated
only when they lie on opposite sides of its center. -/
theorem half_unit_collinear {a b o : E}
    (ha : dist a o ≤ 1 / 2) (hb : dist o b ≤ 1 / 2) (hab : 1 ≤ dist a b) :
    ‖o - b‖ • (a - o) = ‖a - o‖ • (o - b) := by
  rw [dist_eq_norm] at ha hb hab
  have hadd : (a - o) + (o - b) = a - b := by abel
  apply norm_add_eq_iff_real.mp
  rw [hadd]
  have htriangle := norm_add_le (a - o) (o - b)
  rw [hadd] at htriangle
  linarith

/-- Distinct contact edges of a unit-separated set have distinct
midpoints. Edges here are represented by their endpoint pairs. -/
theorem contact_midpoint_unique {a b c d : E}
    (hab : dist a b = 1) (hcd : dist c d = 1)
    (hac : a ≠ c → 1 ≤ dist a c)
    (hm : (1 / 2 : ℝ) • (a + b) = (1 / 2 : ℝ) • (c + d)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hs : a + b = c + d := (smul_right_injective E (by norm_num : (1 / 2 : ℝ) ≠ 0)) hm
  by_cases he : a = c
  · exact Or.inl ⟨he, by rw [he, add_right_inj] at hs; exact hs⟩
  let o := (1 / 2 : ℝ) • (a + b)
  have hc : o = (1 / 2 : ℝ) • (c + d) := hm
  have hnorm (x y : E) (h : dist x y = 1) :
      ‖x - (1 / 2 : ℝ) • (x + y)‖ = 1 / 2 := by
    rw [show x - (1 / 2 : ℝ) • (x + y) = (1 / 2 : ℝ) • (x - y) by module,
      norm_smul, ← dist_eq_norm, h]
    norm_num
  have ha : ‖a - o‖ = 1 / 2 := hnorm a b hab
  have hc' : ‖o - c‖ = 1 / 2 := by
    rw [norm_sub_rev, hc]
    exact hnorm c d hcd
  have h := half_unit_collinear (dist_eq_norm a o ▸ ha.le)
    (dist_eq_norm o c ▸ hc'.le) (hac he)
  rw [ha, hc'] at h
  have heq : a - o = o - c :=
    (smul_right_injective E (by norm_num : (1 / 2 : ℝ) ≠ 0)) h
  have hsum : a + c = c + d := by
    calc
      a + c = o + o := by
        calc
          a + c = (a - o) + (o + c) := by abel
          _ = o + o := by rw [heq]; abel
      _ = c + d := by rw [hc]; module
  have had : a = d := by
    rw [add_comm c d, add_left_inj] at hsum
    exact hsum
  exact Or.inr ⟨had, by rw [had, add_comm c d, add_right_inj] at hs; exact hs⟩

/-- The drawing of a contact edge contains no other vertex of the
unit-separated set. -/
theorem contact_segment_vertex {a b c : E} (hab : dist a b = 1)
    (hac : c ≠ a → 1 ≤ dist c a) (hc : c ∈ segment ℝ a b) :
    c = a ∨ c = b := by
  obtain ⟨t, ht, rfl⟩ := (segment_eq_image_lineMap ℝ _ _).subset hc
  rcases ht.2.eq_or_lt with he | hlt
  · subst t
    exact Or.inr (AffineMap.lineMap_apply_one _ _)
  by_cases he : AffineMap.lineMap a b t = a
  · exact Or.inl he
  have hd := hac he
  rw [dist_eq_norm, AffineMap.lineMap_apply_module', add_sub_cancel_right,
    norm_smul, ← dist_eq_norm, dist_comm b a, hab, Real.norm_eq_abs, abs_of_nonneg ht.1, mul_one] at hd
  exact (not_lt_of_ge hd hlt).elim

#print axioms contact_segment_vertex
#print axioms contact_midpoint_unique

/-- A common interior point of two unit contact edges forces the two
unordered endpoint pairs to coincide. -/
theorem contact_segments_no_crossing {a b c d q : E}
    (hab : dist a b = 1) (hcd : dist c d = 1)
    (hsep : ∀ x ∈ ({a, b} : Set E), ∀ y ∈ ({c, d} : Set E),
      x ≠ y → 1 ≤ dist x y)
    (hq₁ : q ∈ openSegment ℝ a b) (hq₂ : q ∈ openSegment ℝ c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  let firstHalf (x y : E) := ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ AffineMap.lineMap x y t = q
  have chooseHalf {x y : E} (h : q ∈ openSegment ℝ x y) :
      firstHalf x y ∨ firstHalf y x := by
    obtain ⟨t, ht, he⟩ := (openSegment_eq_image_lineMap ℝ _ _).subset h
    rcases le_or_gt t (1 / 2) with hle | hgt
    · exact Or.inl ⟨t, ht.1, hle, he⟩
    · exact Or.inr ⟨1 - t, by linarith [ht.2], by linarith,
        (AffineMap.lineMap_apply_one_sub y x t).trans he⟩
  have fromStart {x y : E} {t : ℝ} (hxy : dist x y = 1) (ht : 0 ≤ t) :
      dist (AffineMap.lineMap x y t) x = t := by
    rw [dist_eq_norm, AffineMap.lineMap_apply_module', add_sub_cancel_right,
      norm_smul, ← dist_eq_norm, dist_comm y x, hxy, Real.norm_eq_abs,
      abs_of_nonneg ht, mul_one]
  have firstHalves {x y z w : E} (hxy : dist x y = 1) (hzw : dist z w = 1)
      (hs : x ≠ z → 1 ≤ dist x z) (hx : firstHalf x y) (hz : firstHalf z w) :
      (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
    obtain ⟨t, ht, htmax, het⟩ := hx
    obtain ⟨s, hspos, hsmax, hes⟩ := hz
    have dt : dist q x = t := het ▸ fromStart hxy ht.le
    have ds : dist q z = s := hes ▸ fromStart hzw hspos.le
    by_cases he : x = z
    · subst z
      have hts : t = s := dt.symm.trans ds
      rw [← hts] at hes
      have h := het.trans hes.symm
      simp only [AffineMap.lineMap_apply_module', add_left_inj] at h
      have h := (smul_right_injective E ht.ne') h
      exact Or.inl ⟨rfl, sub_left_inj.mp h⟩
    · have triangle := dist_triangle x q z
      rw [dist_comm x q, dt, ds] at triangle
      have ht' : t = 1 / 2 := by linarith [hs he]
      have hs' : s = 1 / 2 := by linarith [hs he]
      apply contact_midpoint_unique hxy hzw hs
      calc
        (1 / 2 : ℝ) • (x + y) = AffineMap.lineMap x y t := by
          rw [ht', AffineMap.lineMap_apply_module']
          module
        _ = AffineMap.lineMap z w s := het.trans hes.symm
        _ = (1 / 2 : ℝ) • (z + w) := by
          rw [hs', AffineMap.lineMap_apply_module']
          module
  rcases chooseHalf hq₁ with ha | hb <;> rcases chooseHalf hq₂ with hc | hd
  · exact firstHalves hab hcd (hsep a (by simp) c (by simp)) ha hc
  · have h := firstHalves hab (dist_comm d c ▸ hcd) (hsep a (by simp) d (by simp)) ha hd
    exact h.symm
  · have h := firstHalves (dist_comm b a ▸ hab) hcd (hsep b (by simp) c (by simp)) hb hc
    exact h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)
  · have h := firstHalves (dist_comm b a ▸ hab) (dist_comm d c ▸ hcd)
      (hsep b (by simp) d (by simp)) hb hd
    exact h.elim (fun h => Or.inl ⟨h.2, h.1⟩) (fun h => Or.inr ⟨h.2, h.1⟩)

/-- Closed contact segments of distinct edges meet only at a shared
endpoint, giving the incidence condition of a straight-line drawing. -/
theorem contact_segments_meet_at_vertex {a b c d q : E}
    (hab : dist a b = 1) (hcd : dist c d = 1)
    (hsep : ∀ x ∈ ({a, b} : Set E), ∀ y ∈ ({c, d} : Set E),
      x ≠ y → 1 ≤ dist x y)
    (hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)))
    (hq₁ : q ∈ segment ℝ a b) (hq₂ : q ∈ segment ℝ c d) :
    (q = a ∨ q = b) ∧ (q = c ∨ q = d) := by
  have fromFirst (h : q = a ∨ q = b) : q = c ∨ q = d :=
    contact_segment_vertex hcd (hsep q (by simpa using h) c (by simp)) hq₂
  have fromSecond (h : q = c ∨ q = d) : q = a ∨ q = b :=
    contact_segment_vertex hab
      (fun he => dist_comm a q ▸ hsep a (by simp) q (by simpa using h) he.symm) hq₁
  rw [← insert_endpoints_openSegment] at hq₁ hq₂
  simp only [Set.mem_insert_iff] at hq₁ hq₂
  rcases hq₁ with ha | hb | h₁
  · exact ⟨Or.inl ha, fromFirst (Or.inl ha)⟩
  · exact ⟨Or.inr hb, fromFirst (Or.inr hb)⟩
  rcases hq₂ with hc | hd | h₂
  · exact ⟨fromSecond (Or.inl hc), Or.inl hc⟩
  · exact ⟨fromSecond (Or.inr hd), Or.inr hd⟩
  exact (hne (contact_segments_no_crossing hab hcd hsep h₁ h₂)).elim

#print axioms contact_segments_meet_at_vertex
#print axioms contact_segments_no_crossing

/-- If both diagonals of a unit rhombus exceed one, its side directions
have inner product strictly between minus one half and one half. -/
theorem rhombus_direction_bound {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hminus : 1 < ‖u - v‖) (hplus : 1 < ‖u + v‖) :
    |⟪u, v⟫_ℝ| < 1 / 2 := by
  rw [abs_lt]
  have hm : 1 < ‖u - v‖ ^ 2 := by nlinarith [sq_nonneg (‖u - v‖ - 1)]
  have hp : 1 < ‖u + v‖ ^ 2 := by nlinarith [sq_nonneg (‖u + v‖ - 1)]
  rw [norm_sub_sq_real, hu, hv] at hm
  rw [norm_add_sq_real, hu, hv] at hp
  constructor <;> linarith

/-- Three unit directions in the plane cannot all meet at angles
strictly between 60 and 120 degrees. -/
theorem three_directions (u v w : EuclideanSpace ℝ (Fin 2))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    1 / 2 ≤ |⟪u, v⟫_ℝ| ∨ 1 / 2 ≤ |⟪u, w⟫_ℝ| ∨ 1 / 2 ≤ |⟪v, w⟫_ℝ| := by
  have hGram :
      ⟪u, u⟫_ℝ * ⟪v, v⟫_ℝ * ⟪w, w⟫_ℝ +
        2 * ⟪u, v⟫_ℝ * ⟪u, w⟫_ℝ * ⟪v, w⟫_ℝ -
        ⟪u, u⟫_ℝ * ⟪v, w⟫_ℝ ^ 2 - ⟪v, v⟫_ℝ * ⟪u, w⟫_ℝ ^ 2 -
        ⟪w, w⟫_ℝ * ⟪u, v⟫_ℝ ^ 2 = 0 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial]
    ring
  simp only [real_inner_self_eq_norm_sq, hu, hv, hw, one_pow, one_mul] at hGram
  by_contra! h
  obtain ⟨huv, huw, hvw⟩ := h
  have hSquare {a : ℝ} (ha : |a| < 1 / 2) : a ^ 2 < 1 / 4 := by
    rw [← sq_abs]
    nlinarith only [ha, abs_nonneg a, sq_nonneg (|a| - 1 / 2)]
  have hProduct : |⟪u, v⟫_ℝ * ⟪u, w⟫_ℝ * ⟪v, w⟫_ℝ| ≤ (1 / 2) * (1 / 2) * (1 / 2) := by
    rw [abs_mul, abs_mul]
    gcongr
  have hLower := neg_abs_le (⟪u, v⟫_ℝ * ⟪u, w⟫_ℝ * ⟪v, w⟫_ℝ)
  nlinarith only [hGram, hSquare huv, hSquare huw, hSquare hvw, hProduct, hLower]

/-- Four unit sides and two nonzero diagonals force the diagonals to
bisect one another in the plane. -/
theorem unit_quadrilateral_parallelogram
    {a b c d : EuclideanSpace ℝ (Fin 2)} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : dist a b = 1) (hbc : dist b c = 1)
    (hcd : dist c d = 1) (hda : dist d a = 1) : a + c = b + d := by
  let u := a - c
  let v := b - d
  let w := a + c - (b + d)
  have coordinates (x y : EuclideanSpace ℝ (Fin 2)) (h : dist x y = 1) :
      (x 0 - y 0)^2 + (x 1 - y 1)^2 = 1 := by
    have hh := real_inner_self_eq_norm_sq (x - y)
    rw [← dist_eq_norm, h, one_pow] at hh
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      star_trivial, PiLp.sub_apply, pow_two]
      using hh
  have e₁ := coordinates a b hab
  have e₂ := coordinates b c hbc
  have e₃ := coordinates c d hcd
  have e₄ := coordinates d a hda
  have uv : ⟪u, v⟫_ℝ = 0 := by
    simp [u, v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    linear_combination (-e₁ + e₂ - e₃ + e₄) / 2
  have uw : ⟪u, w⟫_ℝ = 0 := by
    simp [u, w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    linear_combination (e₁ - e₂ - e₃ + e₄) / 2
  have vw : ⟪v, w⟫_ℝ = 0 := by
    simp [v, w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    linear_combination (-e₁ - e₂ + e₃ + e₄) / 2
  apply sub_eq_zero.mp
  change w = 0
  by_contra hw
  have independent : LinearIndependent ℝ ![u, v, w] := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i
      fin_cases i
      · exact sub_ne_zero.mpr hac
      · exact sub_ne_zero.mpr hbd
      · exact hw
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          real_inner_comm v u, real_inner_comm w u, real_inner_comm w v]
  have hcard := independent.fintype_card_le_finrank
  simp at hcard

/-- The nonzero diagonals of a planar unit quadrilateral are each
strictly shorter than two. -/
theorem unit_quadrilateral_diagonals_lt_two
    {a b c d : EuclideanSpace ℝ (Fin 2)} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : dist a b = 1) (hbc : dist b c = 1)
    (hcd : dist c d = 1) (hda : dist d a = 1) :
    dist a c < 2 ∧ dist b d < 2 := by
  have hp := unit_quadrilateral_parallelogram hac hbd hab hbc hcd hda
  let u := b - a
  let v := d - a
  have hu : ‖u‖ = 1 := by rw [show u = b - a from rfl, ← dist_eq_norm, dist_comm, hab]
  have hv : ‖v‖ = 1 := by rw [show v = d - a from rfl, ← dist_eq_norm, hda]
  have hplus : u + v = c - a := by
    calc
      u + v = (b + d) - a - a := by dsimp [u, v]; abel
      _ = c - a := by rw [← hp]; abel
  have hminus : u - v = b - d := by dsimp [u, v]; abel
  have hs₁ := norm_add_sq_real u v
  have hs₂ := norm_sub_sq_real u v
  rw [hplus, ← dist_eq_norm, dist_comm c a, hu, hv] at hs₁
  rw [hminus, ← dist_eq_norm, hu, hv] at hs₂
  have h₁ := dist_pos.mpr hac
  have h₂ := dist_pos.mpr hbd
  constructor <;> nlinarith [sq_pos_of_pos h₁, sq_pos_of_pos h₂]

#print axioms unit_quadrilateral_diagonals_lt_two
#print axioms unit_quadrilateral_parallelogram

/-- The arithmetic consequence of Euler's formula and the face-length
count. Equality forces all slots on the exterior walk to account for
diameter endpoints, with zero excess length on the bounded faces. -/
theorem mixed_count {v e m b f innerLength : ℕ}
    (he : e + 1 = v + f) (hwalk : b + innerLength = 2 * e)
    (houter : 2 * m ≤ b) (hinner : 4 * f ≤ innerLength) :
    e + m + 2 ≤ 2 * v ∧
      (e + m + 2 = 2 * v → b = 2 * m ∧ innerLength = 4 * f) := by
  omega

#print axioms diameter_exposes
#print axioms half_unit_collinear
#print axioms rhombus_direction_bound
#print axioms three_directions
#print axioms mixed_count

end Erdos99Local
