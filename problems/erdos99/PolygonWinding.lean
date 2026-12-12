import Mathlib

namespace Erdos99Local

open Set Complex Filter
open scoped Topology

/-- Looking from a point off the edge, the ratio of the two endpoint
vectors avoids the branch cut of the principal argument. -/
theorem edge_ratio_mem_slitPlane {a b z : ℂ} (hz : z ∉ segment ℝ a b) :
    (b - z) / (a - z) ∈ slitPlane := by
  have ha : a - z ≠ 0 := sub_ne_zero.mpr (fun h => hz (h ▸ left_mem_segment ℝ a b))
  rw [mem_slitPlane_iff_not_le_zero]
  intro bad
  let k := ((b - z) / (a - z)).re
  have hk : k ≤ 0 := bad.1
  have imag : ((b - z) / (a - z)).im = 0 := bad.2
  have eq : (b - z) / (a - z) = (k : ℂ) := by
    have h := re_add_im ((b - z) / (a - z))
    rw [imag, ofReal_zero, zero_mul, add_zero] at h
    exact h.symm
  have he := (div_eq_iff ha).mp eq
  have hp : 0 < 1 - k := by linarith
  let t := 1 / (1 - k)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg zero_le_one hp.le, (div_le_iff₀ hp).mpr (by linarith)⟩
  apply hz
  rw [segment_eq_image_lineMap]
  refine ⟨t, ht, ?_⟩
  rw [AffineMap.lineMap_apply_module', Complex.real_smul]
  dsimp [t]
  push_cast
  have hc : (1 : ℂ) - k ≠ 0 := by exact_mod_cast hp.ne'
  field_simp [hc]
  linear_combination he

/-- Total change of principal argument along the directed segments
of a finite permutation of vertices. For a polygon the permutation
is its cyclic successor. -/
noncomputable def polygonArgument {V : Type*} [Fintype V]
    (point : V → ℂ) (next : Equiv.Perm V) (z : ℂ) : ℝ :=
  ∑ v, Complex.arg ((point (next v) - z) / (point v - z))

private theorem continuousAt_edgeArgumentSum {V : Type*}
    (point : V → ℂ) (next : Equiv.Perm V) (S : Finset V) {z : ℂ}
    (miss : ∀ v ∈ S, z ∉ segment ℝ (point v) (point (next v))) :
    ContinuousAt (fun w : ℂ => ∑ v ∈ S, Complex.arg ((point (next v) - w) / (point v - w))) z := by
  have each (v : V) (hv : v ∈ S) :
      ContinuousAt (fun w : ℂ => Complex.arg ((point (next v) - w) / (point v - w))) z := by
    have hn : point v - z ≠ 0 := sub_ne_zero.mpr (fun h =>
      miss v hv (h ▸ left_mem_segment ℝ (point v) (point (next v))))
    have num : ContinuousAt (fun w : ℂ => point (next v) - w) z := by fun_prop
    have den : ContinuousAt (fun w : ℂ => point v - w) z := by fun_prop
    have ratio : ContinuousAt (fun w : ℂ => (point (next v) - w) / (point v - w)) z :=
      num.div den hn
    exact (Complex.continuousAt_arg (edge_ratio_mem_slitPlane (miss v hv))).comp
      (f := fun w : ℂ => (point (next v) - w) / (point v - w)) ratio
  clear miss
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (continuousAt_const (x := z) (y := (0 : ℝ)))
  | insert v S hv ih =>
    simp only [Finset.sum_insert hv]
    exact (each v (Finset.mem_insert_self _ _)).add
      (ih fun w hw => each w (Finset.mem_insert_of_mem hw))

theorem continuousOn_polygonArgument {V : Type*} [Fintype V]
    (point : V → ℂ) (next : Equiv.Perm V) :
    ContinuousOn (polygonArgument point next) (⋃ v, segment ℝ (point v) (point (next v)))ᶜ := by
  intro z hz
  exact (continuousAt_edgeArgumentSum point next Finset.univ
    (fun v _ h => hz (mem_iUnion.mpr ⟨v, h⟩))).continuousWithinAt

theorem polygonArgument_multiple_two_pi {V : Type*} [Fintype V]
    (point : V → ℂ) (next : Equiv.Perm V) {z : ℂ}
    (hz : ∀ v, point v ≠ z) :
    ∃ k : ℤ, k • (2 * Real.pi) = polygonArgument point next z := by
  apply Real.Angle.coe_eq_zero_iff.mp
  change Real.Angle.coeHom (∑ v, Complex.arg ((point (next v) - z) / (point v - z))) = 0
  rw [map_sum]
  calc
    _ = ∑ v, ((Complex.arg (point (next v) - z) : Real.Angle) -
        (Complex.arg (point v - z) : Real.Angle)) := by
      apply Finset.sum_congr rfl
      intro v _
      exact Complex.arg_div_coe_angle (sub_ne_zero.mpr (hz (next v))) (sub_ne_zero.mpr (hz v))
    _ = 0 := by
      have reorder := Equiv.sum_comp next (fun v : V => (Complex.arg (point v - z) : Real.Angle))
      rw [Finset.sum_sub_distrib, reorder, sub_self]

/-- The total argument is constant on every preconnected subset
of the complement of the polygon segments. -/
theorem polygonArgument_eq_on_component {V : Type*} [Fintype V]
    (point : V → ℂ) (next : Equiv.Perm V) {S : Set ℂ}
    (hconn : IsPreconnected S)
    (miss : S ⊆ (⋃ v, segment ℝ (point v) (point (next v)))ᶜ)
    {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    polygonArgument point next x = polygonArgument point next y := by
  have multiples (z : ℂ) (hz : z ∈ S) :
      ∃ k : ℤ, (k : ℝ) * (2 * Real.pi) = polygonArgument point next z := by
    obtain ⟨k, hk⟩ := polygonArgument_multiple_two_pi point next (z := z) (fun v he =>
      miss hz (mem_iUnion.mpr ⟨v, he ▸ left_mem_segment ℝ (point v) (point (next v))⟩))
    exact ⟨k, by simpa [zsmul_eq_mul] using hk⟩
  have order (a b : ℂ) (ha : a ∈ S) (hb : b ∈ S) :
      ¬ polygonArgument point next a < polygonArgument point next b := by
    intro lt
    obtain ⟨k, hk⟩ := multiples a ha
    obtain ⟨j, hj⟩ := multiples b hb
    have period : 0 < 2 * Real.pi := Real.two_pi_pos
    have hkj : k < j := by
      exact_mod_cast (lt_of_mul_lt_mul_right (hk ▸ hj ▸ lt) period.le)
    let middle : ℝ := ((k : ℝ) + 1 / 2) * (2 * Real.pi)
    have hmid : middle ∈ Icc (polygonArgument point next a) (polygonArgument point next b) := by
      rw [← hk, ← hj]
      have hnext : (k : ℝ) + 1 ≤ j := by exact_mod_cast (show k + 1 ≤ j by omega)
      exact ⟨mul_le_mul_of_nonneg_right (by linarith) period.le,
        mul_le_mul_of_nonneg_right (by linarith) period.le⟩
    obtain ⟨w, hw, hwval⟩ := hconn.intermediate_value ha hb
      ((continuousOn_polygonArgument point next).mono miss) hmid
    obtain ⟨m, hm⟩ := multiples w hw
    have eq : (m : ℝ) = (k : ℝ) + 1 / 2 :=
      (mul_left_inj' period.ne').mp (hm.trans hwval)
    have a₁ : k < m := by exact_mod_cast (show (k : ℝ) < m by linarith)
    have a₂ : m < k + 1 := by exact_mod_cast (show (m : ℝ) < (k : ℝ) + 1 by linarith)
    omega
  exact le_antisymm (le_of_not_gt (order y x hy hx)) (le_of_not_gt (order x y hx hy))

/-- The selected edge contributes opposite limiting arguments on
the two normal rays through an interior point. -/
theorem edge_argument_one_sided_limits {a b : ℂ} {s : ℝ} (hab : a ≠ b)
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    let offset := fun t : ℝ => AffineMap.lineMap a b s + t • (Complex.I * (b - a))
    let argument := fun t => Complex.arg ((b - offset t) / (a - offset t))
    Tendsto argument (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) ∧
      Tendsto argument (𝓝[<] (0 : ℝ)) (𝓝 (-Real.pi)) := by
  let offset := fun t : ℝ => AffineMap.lineMap a b s + t • (Complex.I * (b - a))
  let ratio := fun t : ℝ => ((1 : ℂ) - s - t * Complex.I) / (-(s : ℂ) - t * Complex.I)
  have reduced (t : ℝ) : (b - offset t) / (a - offset t) = ratio t := by
    have hu : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    dsimp [offset, ratio]
    rw [AffineMap.lineMap_apply_module']
    simp only [Complex.real_smul]
    rw [show b - ((s : ℂ) * (b - a) + a + t * (Complex.I * (b - a))) =
      (1 - (s : ℂ) - t * Complex.I) * (b - a) by ring,
      show a - ((s : ℂ) * (b - a) + a + t * (Complex.I * (b - a))) =
      (-(s : ℂ) - t * Complex.I) * (b - a) by ring, mul_div_mul_right _ _ hu]
  have atZero : ratio 0 = (↑((1 - s) / -s) : ℂ) := by
    simp [ratio]
  have hre : (ratio 0).re < 0 := by
    rw [atZero, Complex.ofReal_re]
    exact div_neg_of_pos_of_neg (sub_pos.mpr hs.2) (neg_lt_zero.mpr hs.1)
  have him : (ratio 0).im = 0 := by rw [atZero, Complex.ofReal_im]
  have denominator (t : ℝ) : (-(s : ℂ) - t * Complex.I) ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp at h
    exact hs.1.ne' h
  have continuousRatio : ContinuousAt ratio 0 := by
    dsimp [ratio]
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · exact denominator 0
  have imag (t : ℝ) : (ratio t).im = t / Complex.normSq (-(s : ℂ) - t * Complex.I) := by
    dsimp [ratio]
    rw [Complex.div_im]
    simp only [Complex.sub_im, Complex.sub_re, Complex.one_im, Complex.one_re,
      Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.neg_im, Complex.neg_re, mul_zero,
      mul_one, sub_zero, add_zero, neg_zero]
    rw [← sub_div]
    congr 1
    ring
  have posMap : Tendsto ratio (𝓝[>] (0 : ℝ)) (𝓝[{z : ℂ | 0 ≤ z.im}] (ratio 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ratio
      (continuousRatio.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    rw [imag]
    exact div_nonneg ht.le (Complex.normSq_nonneg _)
  have negMap : Tendsto ratio (𝓝[<] (0 : ℝ)) (𝓝[{z : ℂ | z.im < 0}] (ratio 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ratio
      (continuousRatio.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin (s := Iio (0 : ℝ))] with t ht
    rw [imag]
    exact div_neg_of_neg_of_pos ht (Complex.normSq_pos.mpr (denominator t))
  constructor
  · have h := (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him).comp posMap
    exact h.congr (fun t => congrArg Complex.arg (reduced t).symm)
  · have h := (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him).comp negMap
    exact h.congr (fun t => congrArg Complex.arg (reduced t).symm)

/-- Crossing the interior of a single polygon edge gives one-sided
limits of the total argument differing by exactly one full turn. -/
theorem polygonArgument_edge_jump {V : Type*} [Fintype V]
    (point : V → ℂ) (next : Equiv.Perm V) (v : V) {s : ℝ}
    (hEdge : point v ≠ point (next v)) (hs : s ∈ Ioo (0 : ℝ) 1)
    (miss : ∀ w ≠ v, AffineMap.lineMap (point v) (point (next v)) s ∉
      segment ℝ (point w) (point (next w))) :
    let offset := fun t : ℝ => AffineMap.lineMap (point v) (point (next v)) s +
      t • (Complex.I * (point (next v) - point v))
    ∃ c : ℝ,
      Tendsto (polygonArgument point next ∘ offset) (𝓝[>] (0 : ℝ)) (𝓝 (c + Real.pi)) ∧
      Tendsto (polygonArgument point next ∘ offset) (𝓝[<] (0 : ℝ)) (𝓝 (c - Real.pi)) := by
  classical
  let offset := fun t : ℝ => AffineMap.lineMap (point v) (point (next v)) s +
      t • (Complex.I * (point (next v) - point v))
  let rest := fun z : ℂ => ∑ w ∈ Finset.univ.erase v,
    Complex.arg ((point (next w) - z) / (point w - z))
  have restCont : ContinuousAt rest (offset 0) := by
    apply continuousAt_edgeArgumentSum
    intro w hw
    simpa [offset] using miss w (Finset.ne_of_mem_erase hw)
  have offsetCont : Continuous offset := by dsimp [offset]; fun_prop
  have termSplit (t : ℝ) : polygonArgument point next (offset t) =
      rest (offset t) + Complex.arg ((point (next v) - offset t) / (point v - offset t)) :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ v)).symm
  obtain ⟨pos, neg⟩ := edge_argument_one_sided_limits hEdge hs
  have tail : Tendsto (rest ∘ offset) (𝓝 (0 : ℝ)) (𝓝 (rest (offset 0))) :=
    restCont.tendsto.comp (offsetCont.tendsto 0)
  refine ⟨rest (offset 0), ?_, ?_⟩
  · exact ((tail.mono_left nhdsWithin_le_nhds).add pos).congr (fun t => (termSplit t).symm)
  · rw [sub_eq_add_neg]
    exact ((tail.mono_left nhdsWithin_le_nhds).add neg).congr (fun t => (termSplit t).symm)

/-- The two small normal rays at an interior point of a simple
polygon edge cannot belong to a single complement component. -/
theorem polygon_edge_sides_separated {V : Type*} [Fintype V]
    (point : V → ℂ) (next : Equiv.Perm V) (v : V) {s : ℝ}
    (hEdge : point v ≠ point (next v)) (hs : s ∈ Ioo (0 : ℝ) 1)
    (miss : ∀ w ≠ v, AffineMap.lineMap (point v) (point (next v)) s ∉
      segment ℝ (point w) (point (next w)))
    {S : Set ℂ} (hconn : IsPreconnected S)
    (outside : S ⊆ (⋃ w, segment ℝ (point w) (point (next w)))ᶜ)
    {ε : ℝ} (hε : 0 < ε) :
    let offset := fun t : ℝ => AffineMap.lineMap (point v) (point (next v)) s +
      t • (Complex.I * (point (next v) - point v))
    ¬ ((∀ t ∈ Ioo 0 ε, offset t ∈ S) ∧ (∀ t ∈ Ioo (-ε) 0, offset t ∈ S)) := by
  intro offset h
  obtain ⟨c, pos, neg⟩ := polygonArgument_edge_jump point next v hEdge hs miss
  let value := polygonArgument point next (offset (ε / 2))
  have start : offset (ε / 2) ∈ S := h.1 _ ⟨by linarith, by linarith⟩
  have same (t : ℝ) (ht : offset t ∈ S) :
      value = (polygonArgument point next ∘ offset) t :=
    polygonArgument_eq_on_component point next hconn outside start ht
  have upper : Tendsto (polygonArgument point next ∘ offset) (𝓝[>] 0) (𝓝 value) := by
    refine tendsto_const_nhds.congr' ?_
    exact mem_of_superset (Ioo_mem_nhdsGT hε) (fun t ht => same t (h.1 t ht))
  have lower : Tendsto (polygonArgument point next ∘ offset) (𝓝[<] 0) (𝓝 value) := by
    refine tendsto_const_nhds.congr' ?_
    exact mem_of_superset (Ioo_mem_nhdsLT (neg_lt_zero.mpr hε)) (fun t ht => same t (h.2 t ht))
  have hpos := tendsto_nhds_unique pos upper
  have hneg := tendsto_nhds_unique neg lower
  linarith [Real.pi_pos]

#print axioms polygon_edge_sides_separated
#print axioms polygonArgument_edge_jump
#print axioms edge_argument_one_sided_limits
#print axioms polygonArgument_eq_on_component
#print axioms edge_ratio_mem_slitPlane
#print axioms continuousOn_polygonArgument
#print axioms polygonArgument_multiple_two_pi

end Erdos99Local
