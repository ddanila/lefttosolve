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

open Set Metric
open scoped InnerProductSpace

/-- A supporting point of a drawing inside a ball is in the closure
of the complement component containing the enclosing sphere. -/
theorem supporting_point_in_exterior_closure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hdim : 1 < Module.rank ℝ E) {drawing : Set E} {r : ℝ} {anchor p v : E}
    (hdrawing : drawing ⊆ ball 0 r) (hanchor : anchor ∈ sphere 0 r)
    (hp : p ∈ ball 0 r) (hv : v ≠ 0)
    (hsupport : ∀ z ∈ drawing, ⟪z - p, v⟫_ℝ ≤ 0) :
    p ∈ closure (connectedComponentIn drawingᶜ anchor) := by
  let ray : ℝ → E := fun t => p + t • v
  have hray : Continuous ray := by dsimp [ray]; fun_prop
  have avoids : MapsTo ray (Ioi 0) drawingᶜ := by
    intro t ht hz
    have le := hsupport _ hz
    change ⟪p + t • v - p, v⟫_ℝ ≤ 0 at le
    rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at le
    exact (not_lt_of_ge le) (mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hv)))
  have hp' : ‖p‖ < r := by simpa [mem_ball, dist_zero_right] using hp
  have hr : 0 < r := (norm_nonneg p).trans_lt hp'
  let tmax := (r + ‖p‖ + 1) / ‖v‖
  have htmax : 0 < tmax := div_pos (by linarith [norm_nonneg p]) (norm_pos_iff.mpr hv)
  have size : ‖tmax • v‖ = r + ‖p‖ + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos htmax]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)
  have big : r ≤ ‖ray tmax‖ := by
    have ht := norm_add_le (ray tmax) (-p)
    rw [show ray tmax + -p = tmax • v by dsimp [ray]; abel, norm_neg, size] at ht
    linarith
  obtain ⟨t, ht, htSphere⟩ :=
    intermediate_value_Icc htmax.le hray.norm.continuousOn
      (show r ∈ Icc ‖ray 0‖ ‖ray tmax‖ from ⟨by simpa [ray] using hp'.le, big⟩)
  have hpos : 0 < t := by
    rcases ht.1.eq_or_lt with he | he
    · subst t
      simp [ray] at htSphere
      exact (hp'.ne htSphere).elim
    · exact he
  have hmeet : ray t ∈ sphere 0 r := by simpa [mem_sphere, dist_zero_right] using htSphere
  have sphereOutside : sphere (0 : E) r ⊆ drawingᶜ := by
    intro x hx hd
    exact ((mem_ball.mp (hdrawing hd)).ne (mem_sphere.mp hx))
  let C := connectedComponentIn drawingᶜ anchor
  have hchain : IsPreconnected (ray '' Ioi 0) :=
    isPreconnected_Ioi.image ray hray.continuousOn
  have hunion : IsPreconnected ((ray '' Ioi 0) ∪ sphere 0 r) :=
    IsPreconnected.union' ⟨ray t, mem_image_of_mem ray hpos, hmeet⟩ hchain
      (isConnected_sphere hdim 0 hr.le).isPreconnected
  have rayIn : MapsTo ray (Ioi 0) C := by
    intro x hx
    apply hunion.subset_connectedComponentIn (mem_union_right _ hanchor)
      (union_subset avoids.image_subset sphereOutside)
    exact mem_union_left _ (mem_image_of_mem ray hx)
  have zero : (0 : ℝ) ∈ closure (Ioi 0) := by simp
  simpa [ray] using map_mem_closure hray zero rayIn

#print axioms supporting_point_in_exterior_closure

/-- A diameter endpoint lies in the closure of the exterior component
whenever the drawing stays inside the convex hull of its vertices. -/
theorem diameter_endpoint_in_exterior_closure
    (hdim : 1 < Module.rank ℝ E) {vertices drawing : Set E} {r : ℝ} {anchor p q : E}
    (hull : drawing ⊆ convexHull ℝ vertices) (hball : drawing ⊆ ball 0 r)
    (hanchor : anchor ∈ sphere 0 r) (hp : p ∈ drawing) (hpq : p ≠ q)
    (hdiam : ∀ x ∈ vertices, dist x q ≤ dist p q) :
    p ∈ closure (connectedComponentIn drawingᶜ anchor) := by
  apply supporting_point_in_exterior_closure hdim hball hanchor (hball hp)
    (sub_ne_zero.mpr hpq)
  let f : E →ₗ[ℝ] ℝ := (innerSL ℝ (p - q)).toLinearMap
  have convex : Convex ℝ (f ⁻¹' Iic (f p)) := (convex_Iic _).linear_preimage f
  have covers : vertices ⊆ f ⁻¹' Iic (f p) := by
    intro x hx
    by_cases h : x = p
    · simp [h]
    have exposes := diameter_exposes h (hdiam x hx)
    change ⟪p - q, x⟫_ℝ ≤ ⟪p - q, p⟫_ℝ
    rw [real_inner_comm x (p - q), real_inner_comm p (p - q)]
    rw [inner_sub_left] at exposes
    linarith
  intro z hz
  have le : f z ≤ f p := (convexHull_min covers convex) (hull hz)
  change ⟪p - q, z⟫_ℝ ≤ ⟪p - q, p⟫_ℝ at le
  rw [real_inner_comm z (p - q), real_inner_comm p (p - q)] at le
  rw [inner_sub_left]
  linarith

#print axioms diameter_endpoint_in_exterior_closure

/-- In a sufficiently small disk around a vertex, the contact
drawing consists of the rays of its incident edges. Nonincident
segments stay away by closedness and finiteness. -/
theorem contact_drawing_local_rays {p : E} (edges : Finset (E × E))
    (unitLength : ∀ e ∈ edges, dist e.1 e.2 = 1)
    (separated : ∀ e ∈ edges, p ≠ e.1 → 1 ≤ dist p e.1) :
    ∃ r > 0, ∀ q ∈ ball p r,
      (∃ e ∈ edges, q ∈ segment ℝ e.1 e.2) ↔
      ∃ e ∈ edges, ∃ t : ℝ, 0 ≤ t ∧
        ((e.1 = p ∧ q = p + t • (e.2 - p)) ∨
          (e.2 = p ∧ q = p + t • (e.1 - p))) := by
  classical
  let far := edges.filter (fun e => e.1 ≠ p ∧ e.2 ≠ p)
  let away := ⋃ e ∈ far, segment ℝ e.1 e.2
  have closed : IsClosed away := by
    apply isClosed_biUnion_finset
    intro e _
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image (by rw [AffineMap.coe_lineMap]; fun_prop)).isClosed
  have hp : p ∈ awayᶜ := by
    intro h
    obtain ⟨e, he, hp'⟩ := Set.mem_iUnion₂.mp h
    have ⟨he, h₁, h₂⟩ := Finset.mem_filter.mp he
    exact (contact_segment_vertex (unitLength e he) (separated e he) hp').elim
      (fun h => h₁ h.symm) (fun h => h₂ h.symm)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp closed.isOpen_compl p hp
  refine ⟨min ε 1, lt_min hε zero_lt_one, ?_⟩
  intro q hq
  have hd := mem_ball.mp hq
  have hnot : q ∉ away := hball (mem_ball.mpr (hd.trans_le (min_le_left _ _)))
  have param (x : E) (h : q ∈ segment ℝ p x) :
      ∃ t : ℝ, 0 ≤ t ∧ q = p + t • (x - p) := by
    obtain ⟨t, ht, rfl⟩ := (segment_eq_image_lineMap ℝ _ _).subset h
    exact ⟨t, ht.1, by rw [AffineMap.lineMap_apply_module', add_comm]⟩
  have inside {x : E} {t : ℝ} (ht : 0 ≤ t) (hx : dist p x = 1)
      (hq' : q = p + t • (x - p)) : q ∈ segment ℝ p x := by
    have hdist : dist q p = t := by
      rw [hq', dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht, ← dist_eq_norm, dist_comm x p, hx, mul_one]
    rw [segment_eq_image_lineMap]
    refine ⟨t, ⟨ht, ?_⟩, ?_⟩
    · rw [← hdist]
      exact hd.le.trans (min_le_right _ _)
    · rw [AffineMap.lineMap_apply_module', add_comm, hq']
  constructor
  · rintro ⟨e, he, hs⟩
    by_cases h₁ : e.1 = p
    · obtain ⟨t, ht, eq⟩ := param e.2 (h₁ ▸ hs)
      exact ⟨e, he, t, ht, Or.inl ⟨h₁, eq⟩⟩
    by_cases h₂ : e.2 = p
    · obtain ⟨t, ht, eq⟩ := param e.1 (h₂ ▸ (segment_symm ℝ e.1 e.2 ▸ hs))
      exact ⟨e, he, t, ht, Or.inr ⟨h₂, eq⟩⟩
    exact (hnot (Set.mem_iUnion₂.mpr ⟨e, Finset.mem_filter.mpr ⟨he, h₁, h₂⟩, hs⟩)).elim
  · rintro ⟨e, he, t, ht, (⟨h₁, eq⟩ | ⟨h₂, eq⟩)⟩
    · exact ⟨e, he, h₁.symm ▸ inside ht (h₁ ▸ unitLength e he) eq⟩
    · refine ⟨e, he, ?_⟩
      rw [segment_symm]
      exact h₂.symm ▸ inside ht (h₂ ▸ (dist_comm e.1 e.2 ▸ unitLength e he)) eq

#print axioms contact_drawing_local_rays

/-- A compact subsegment of the interior of a contact edge has a
connected strip of free space on either chosen side. The strip
belongs to one complement component along its full length. -/
theorem contact_edge_side_strip {a b n : E} (edges : Finset (E × E))
    (hab : dist a b = 1) (hn : n ≠ 0) (north : ⟪b - a, n⟫_ℝ = 0)
    (unitLength : ∀ e ∈ edges, dist e.1 e.2 = 1)
    (different : ∀ e ∈ edges,
      ¬ ((a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1)))
    (separated : ∀ e ∈ edges, ∀ x ∈ ({a, b} : Set E),
      ∀ y ∈ ({e.1, e.2} : Set E), x ≠ y → 1 ≤ dist x y)
    {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hr : r < 1) :
    ∃ ε > 0, let strip := (fun z : ℝ × ℝ => AffineMap.lineMap a b z.1 + z.2 • n) ''
        (Icc l r ×ˢ Ioo 0 ε)
      IsConnected strip ∧ strip ⊆ (segment ℝ a b ∪ ⋃ e ∈ edges, segment ℝ e.1 e.2)ᶜ := by
  let other := ⋃ e ∈ edges, segment ℝ e.1 e.2
  let mid := (AffineMap.lineMap a b) '' Icc l r
  have closed : IsClosed other := by
    apply isClosed_biUnion_finset
    intro e _
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image (by rw [AffineMap.coe_lineMap]; fun_prop)).isClosed
  have hc : Continuous (AffineMap.lineMap a b : ℝ → E) := by
    rw [AffineMap.coe_lineMap]
    fun_prop
  have compact : IsCompact mid := isCompact_Icc.image hc
  have hmid : mid ⊆ otherᶜ := by
    rintro q ⟨s, hs, rfl⟩ hother
    obtain ⟨e, he, hseg⟩ := Set.mem_iUnion₂.mp hother
    have hq : AffineMap.lineMap a b s ∈ segment ℝ a b :=
      segment_eq_image_lineMap ℝ a b ▸
        mem_image_of_mem _ ⟨(hl.trans_le hs.1).le, (hs.2.trans_lt hr).le⟩
    have hits := (contact_segments_meet_at_vertex hab (unitLength e he)
      (separated e he) (different e he) hq hseg).1
    have ne : a ≠ b := by intro he; simp [he] at hab
    simp [ne, (hl.trans_le hs.1).ne', (hs.2.trans_lt hr).ne] at hits
  obtain ⟨δ, hδ, hthick⟩ := compact.exists_thickening_subset_open closed.isOpen_compl hmid
  have hnorm := norm_pos_iff.mpr hn
  let ε := δ / ‖n‖
  refine ⟨ε, div_pos hδ hnorm, ?_, ?_⟩
  · apply ((isConnected_Icc hlr).prod (isConnected_Ioo (div_pos hδ hnorm))).image
    exact (hc.comp continuous_fst |>.add (continuous_snd.smul continuous_const)).continuousOn
  · rintro q ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ hq
    rcases hq with hq | hq
    · have along (x : ℝ) : ⟪AffineMap.lineMap a b x - a, n⟫_ℝ = 0 := by
        rw [AffineMap.lineMap_apply_module', add_sub_cancel_right,
          real_inner_smul_left, north, mul_zero]
      obtain ⟨x, _, he⟩ := (segment_eq_image_lineMap ℝ a b).subset hq
      have h := along x
      rw [he, show AffineMap.lineMap a b s + t • n - a =
        (AffineMap.lineMap a b s - a) + t • n by abel,
        inner_add_left, along, real_inner_smul_left, real_inner_self_eq_norm_sq,
        zero_add] at h
      exact (mul_pos ht.1 (sq_pos_of_pos hnorm)).ne' h
    · have translated : AffineMap.lineMap a b s + t • n ∈ thickening δ mid := by
        apply Metric.mem_thickening_iff.mpr
        refine ⟨AffineMap.lineMap a b s, mem_image_of_mem _ hs, ?_⟩
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
        exact (lt_div_iff₀ hnorm).mp ht.2
      exact hthick translated hq

#print axioms contact_edge_side_strip

/-- An angular interval containing no incident ray gives a connected
sector in the complement. Both bounding radial segments are in its
closure, including when the angular interval crosses a branch cut. -/
theorem contact_gap_sector {drawing : Set ℂ} {p : ℂ} {ρ lo hi : ℝ}
    (hρ : 0 < ρ) (hangle : lo < hi) (dirs : Set ℂ)
    (unitDir : ∀ v ∈ dirs, ‖v‖ = 1)
    (rays : ∀ z ∈ drawing ∩ ball p ρ, ∃ v ∈ dirs, ∃ t : ℝ, 0 ≤ t ∧ z = p + t • v)
    (gap : ∀ θ ∈ Ioo lo hi, Complex.exp (θ * Complex.I) ∉ dirs) :
    let polar := fun z : ℝ × ℝ => p + z.1 • Complex.exp (z.2 * Complex.I)
    let sector := polar '' (Ioo 0 ρ ×ˢ Ioo lo hi)
    IsConnected sector ∧ sector ⊆ drawingᶜ ∧
      ∀ r ∈ Ioo 0 ρ, ∀ θ ∈ Icc lo hi, polar (r, θ) ∈ closure sector := by
  let polar := fun z : ℝ × ℝ => p + z.1 • Complex.exp (z.2 * Complex.I)
  let sector := polar '' (Ioo 0 ρ ×ˢ Ioo lo hi)
  have hc : Continuous polar := by dsimp [polar]; fun_prop
  refine ⟨((isConnected_Ioo hρ).prod (isConnected_Ioo hangle)).image polar hc.continuousOn, ?_, ?_⟩
  · rintro z ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩ hz
    let u := Complex.exp (θ * Complex.I)
    have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hray : dist (p + r • u) p = r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1,
        hu, mul_one]
    obtain ⟨v, hv, t, ht, he⟩ := rays _ ⟨hz, mem_ball.mpr (hray.trans_lt hr.2)⟩
    change p + r • u = p + t • v at he
    have equality : r • u = t • v := add_left_cancel he
    have lengths := congrArg norm equality
    rw [norm_smul, norm_smul, hu, unitDir v hv, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hr.1, abs_of_nonneg ht] at lengths
    rw [← lengths] at equality
    have huv := (smul_right_injective ℂ hr.1.ne') equality
    apply gap θ hθ
    change u ∈ dirs
    rwa [huv]
  · intro r hr θ hθ
    have hcont : Continuous fun x => polar (r, x) := hc.comp (continuous_const.prodMk continuous_id)
    have hcl : θ ∈ closure (Ioo lo hi) := by rwa [closure_Ioo hangle.ne]
    apply map_mem_closure hcont hcl
    intro x hx
    exact mem_image_of_mem polar ⟨hr, hx⟩

/-- The polar sector construction applies directly to a finite
unit-contact drawing at any gap in its incident directions. -/
theorem contact_vertex_sector {p : ℂ} (edges : Finset (ℂ × ℂ))
    (unitLength : ∀ e ∈ edges, dist e.1 e.2 = 1)
    (separated : ∀ e ∈ edges, p ≠ e.1 → 1 ≤ dist p e.1)
    {lo hi : ℝ} (hangle : lo < hi)
    (gap : ∀ θ ∈ Ioo lo hi, ∀ e ∈ edges,
      (e.1 = p → Complex.exp (θ * Complex.I) ≠ e.2 - p) ∧
      (e.2 = p → Complex.exp (θ * Complex.I) ≠ e.1 - p)) :
    ∃ ρ > 0, let polar := fun z : ℝ × ℝ => p + z.1 • Complex.exp (z.2 * Complex.I)
      let sector := polar '' (Ioo 0 ρ ×ˢ Ioo lo hi)
      IsConnected sector ∧
        sector ⊆ (⋃ e ∈ edges, segment ℝ e.1 e.2)ᶜ ∧
        ∀ r ∈ Ioo 0 ρ, ∀ θ ∈ Icc lo hi, polar (r, θ) ∈ closure sector := by
  obtain ⟨ρ, hρ, localRays⟩ := contact_drawing_local_rays edges unitLength separated
  let dirs : Set ℂ := {v | ∃ e ∈ edges,
    (e.1 = p ∧ v = e.2 - p) ∨ (e.2 = p ∧ v = e.1 - p)}
  refine ⟨ρ, hρ, contact_gap_sector hρ hangle dirs ?_ ?_ ?_⟩
  · rintro v ⟨e, he, (⟨h, rfl⟩ | ⟨h, rfl⟩)⟩
    · rw [← dist_eq_norm, ← h, dist_comm]
      exact unitLength e he
    · rw [← dist_eq_norm, ← h]
      exact unitLength e he
  · intro z hz
    obtain ⟨f, hf, hzF⟩ := Set.mem_iUnion₂.mp hz.1
    obtain ⟨e, he, t, ht, (⟨h, eq⟩ | ⟨h, eq⟩)⟩ :=
      (localRays z hz.2).mp ⟨f, hf, hzF⟩
    · exact ⟨e.2 - p, ⟨e, he, Or.inl ⟨h, rfl⟩⟩, t, ht, eq⟩
    · exact ⟨e.1 - p, ⟨e, he, Or.inr ⟨h, rfl⟩⟩, t, ht, eq⟩
  · rintro θ hθ ⟨e, he, (⟨h, eq⟩ | ⟨h, eq⟩)⟩
    · exact (gap θ hθ e he).1 h eq
    · exact (gap θ hθ e he).2 h eq

#print axioms contact_vertex_sector
#print axioms contact_gap_sector

/-- The component on a fixed side of a contact edge is independent of
the point chosen along its interior and of the sufficiently small offset.
Its closure contains the whole closed edge. -/
theorem contact_edge_side_component {a b n : E} (edges : Finset (E × E))
    (hab : dist a b = 1) (hn : n ≠ 0) (north : ⟪b - a, n⟫_ℝ = 0)
    (unitLength : ∀ e ∈ edges, dist e.1 e.2 = 1)
    (different : ∀ e ∈ edges,
      ¬ ((a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1)))
    (separated : ∀ e ∈ edges, ∀ x ∈ ({a, b} : Set E),
      ∀ y ∈ ({e.1, e.2} : Set E), x ≠ y → 1 ≤ dist x y) :
    let drawing := segment ℝ a b ∪ ⋃ e ∈ edges, segment ℝ e.1 e.2
    ∃ anchor ∈ drawingᶜ, let C := connectedComponentIn drawingᶜ anchor
      segment ℝ a b ⊆ closure C ∧
        ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
          AffineMap.lineMap a b s + t • n ∈ C := by
  let drawing := segment ℝ a b ∪ ⋃ e ∈ edges, segment ℝ e.1 e.2
  let offset := fun z : ℝ × ℝ => AffineMap.lineMap a b z.1 + z.2 • n
  let mid : ℝ := 1 / 2
  have hm₀ : 0 < mid := by norm_num [mid]
  have hm₁ : mid < 1 := by norm_num [mid]
  have strip (l r : ℝ) := contact_edge_side_strip edges hab hn north unitLength different separated (l := l) (r := r)
  obtain ⟨δ, hδ, connMid, freeMid⟩ := strip mid mid hm₀ (le_refl mid) hm₁
  let anchor := offset (mid, δ / 2)
  have anchorIn : anchor ∈ offset '' (Icc mid mid ×ˢ Ioo 0 δ) :=
    ⟨(mid, δ / 2), ⟨⟨le_rfl, le_rfl⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩
  let C := connectedComponentIn drawingᶜ anchor
  have midIn : offset '' (Icc mid mid ×ˢ Ioo 0 δ) ⊆ C :=
    connMid.isPreconnected.subset_connectedComponentIn anchorIn freeMid
  have offsets (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ∃ ε > 0, ∀ t ∈ Ioo 0 ε, offset (s, t) ∈ C := by
    obtain ⟨ε, hε, conn, free⟩ :=
      strip (min s mid) (max s mid) (lt_min hs.1 hm₀) (min_le_max) (max_lt hs.2 hm₁)
    let τ := min δ ε / 2
    have hτ : 0 < τ := half_pos (lt_min hδ hε)
    have hτδ : τ < δ := by dsimp [τ]; linarith [min_le_left δ ε]
    have hτε : τ < ε := by dsimp [τ]; linarith [min_le_right δ ε]
    have bridge : offset (mid, τ) ∈ C :=
      midIn ⟨(mid, τ), ⟨⟨le_rfl, le_rfl⟩, ⟨hτ, hτδ⟩⟩, rfl⟩
    have bridgeIn : offset (mid, τ) ∈ offset '' (Icc (min s mid) (max s mid) ×ˢ Ioo 0 ε) :=
      ⟨(mid, τ), ⟨⟨min_le_right _ _, le_max_right _ _⟩, ⟨hτ, hτε⟩⟩, rfl⟩
    have target := conn.isPreconnected.subset_connectedComponentIn bridgeIn free
    rw [← connectedComponentIn_eq bridge] at target
    exact ⟨ε, hε, fun t ht =>
      target ⟨(s, t), ⟨⟨min_le_left _ _, le_max_left _ _⟩, ht⟩, rfl⟩⟩
  refine ⟨anchor, freeMid anchorIn, ?_, offsets⟩
  change segment ℝ a b ⊆ closure C
  refine segment_subset_closure_openSegment.trans (closure_minimal ?_ isClosed_closure)
  rintro q hq
  obtain ⟨s, hs, rfl⟩ := (openSegment_eq_image_lineMap ℝ _ _).subset hq
  obtain ⟨ε, hε, hs'⟩ := offsets s hs
  have cont : Continuous (fun t : ℝ => offset (s, t)) := by dsimp [offset]; fun_prop
  have zero : (0 : ℝ) ∈ closure (Ioo 0 ε) := by
    rw [closure_Ioo hε.ne]
    exact ⟨le_rfl, hε.le⟩
  simpa [offset] using map_mem_closure cont zero hs'

/-- The component certified by small positive offsets is unique:
two such components share an offset point at any fixed parameter. -/
theorem contact_edge_side_component_unique {drawing : Set E} {a b n x y : E}
    {s : ℝ} (hx : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      AffineMap.lineMap a b s + t • n ∈ connectedComponentIn drawingᶜ x)
    (hy : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      AffineMap.lineMap a b s + t • n ∈ connectedComponentIn drawingᶜ y) :
    connectedComponentIn drawingᶜ x = connectedComponentIn drawingᶜ y := by
  obtain ⟨ε, hε, h₁⟩ := hx
  obtain ⟨δ, hδ, h₂⟩ := hy
  let t := min ε δ / 2
  have ht : 0 < t := half_pos (lt_min hε hδ)
  have htε : t < ε := by dsimp [t]; linarith [min_le_left ε δ]
  have htδ : t < δ := by dsimp [t]; linarith [min_le_right ε δ]
  exact (connectedComponentIn_eq (h₁ t ⟨ht, htε⟩)).trans
    (connectedComponentIn_eq (h₂ t ⟨ht, htδ⟩)).symm

#print axioms contact_edge_side_component_unique
#print axioms contact_edge_side_component

end Erdos99Local
