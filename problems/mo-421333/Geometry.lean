import OMAReductions.R_mo_421333_R1

/-! The reference lattice for MO 421333. -/
namespace TrianglePacking
open OMA.S_mo_421333 Set MeasureTheory Metric
open scoped ENNReal
noncomputable section

abbrev Frame := AffineBasis (Fin 3) ℝ Plane
def tile (b : Frame) := convexHull ℝ (range b)
def l (b : Frame) (i : Fin 3) := (b.coord i).linear

theorem frame {T : Set Plane} (h : IsUnitAreaTriangle T) : ∃ b : Frame, T = tile b := by
  obtain ⟨⟨v, rfl⟩, area⟩ := h
  have full : affineSpan ℝ (range v) = ⊤ := by
    by_contra hn
    have hz := Measure.addHaar_affineSubspace volume _ hn
    have sub := convexHull_min (subset_affineSpan ℝ (range v))
      (affineSpan ℝ (range v)).convex
    exact one_ne_zero (area.symm.trans (measure_mono_null sub hz))
  have hi : AffineIndependent ℝ v := by
    rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ v (n := 2) (by decide),
      ← direction_affineSpan, full, AffineSubspace.direction_top]
    simp [Plane]
  exact ⟨⟨v, hi, full⟩, rfl⟩

theorem diff (b : Frame) (i : Fin 3) (x y : Plane) :
    l b i (x - y) = b.coord i x - b.coord i y :=
  (b.coord i).linearMap_vsub x y

theorem sum_coord (b : Frame) (x : Plane) :
    b.coord 0 x + b.coord 1 x + b.coord 2 x = 1 := by
  simpa only [Fin.sum_univ_three] using b.sum_coord_apply_eq_one x

theorem sum_l (b : Frame) (x : Plane) : l b 0 x + l b 1 x + l b 2 x = 0 := by
  have eq (i : Fin 3) : l b i x = b.coord i x - b.coord i 0 := by
    simpa using diff b i x 0
  simp only [eq]
  linarith [sum_coord b x, sum_coord b 0]

theorem expand (b : Frame) (x : Plane) :
    x = l b 1 x • (b 1 - b 0) + l b 2 x • (b 2 - b 0) := by
  have h := congrArg₂ (· - ·) (b.linear_combination_coord_eq_self x)
    (b.linear_combination_coord_eq_self 0)
  rw [sub_zero, ← Finset.sum_sub_distrib] at h
  simp only [← sub_smul, ← diff, sub_zero, Fin.sum_univ_three] at h
  have eq : l b 0 x = -(l b 1 x + l b 2 x) := by linarith [sum_l b x]
  rw [eq] at h
  exact h.symm.trans (by module)

def lattice (b : Frame) : AddSubgroup Plane where
  carrier := {u | ∀ i, ∃ z : ℤ, l b i u = z}
  zero_mem' := fun i => ⟨0, by simp⟩
  add_mem' := by
    intro x y hx hy i
    obtain ⟨m, hm⟩ := hx i
    obtain ⟨n, hn⟩ := hy i
    exact ⟨m+n, by simp [hm, hn]⟩
  neg_mem' := by
    intro x hx i
    obtain ⟨m, hm⟩ := hx i
    exact ⟨-m, by simp [hm]⟩

theorem edge (b : Frame) (i j : Fin 3) : b i - b j ∈ lattice b := by
  intro k
  refine ⟨(if k = i then 1 else 0) - (if k = j then 1 else 0), ?_⟩
  simp [diff, AffineBasis.coord_apply]

theorem locallyFinite (b : Frame) (r : ℝ) :
    {u : Plane | u ∈ lattice b ∧ ‖u‖ ≤ r}.Finite := by
  let S (i : Fin 3) := ((↑) : ℤ → ℝ) ⁻¹' (l b i '' closedBall 0 r)
  have fs (i : Fin 3) : (S i).Finite :=
    (Int.isClosedEmbedding_coe_real.isCompact_preimage
      ((isCompact_closedBall _ _).image (l b i).continuous_of_finiteDimensional)).finite_of_discrete
  refine (((fs 1).prod (fs 2)).image (fun p : ℤ × ℤ =>
    (p.1 : ℝ) • (b 1 - b 0) + (p.2 : ℝ) • (b 2 - b 0))).subset ?_
  rintro x ⟨hx, hr⟩
  obtain ⟨m, hm⟩ := hx 1
  obtain ⟨n, hn⟩ := hx 2
  have h : x ∈ closedBall (0 : Plane) r := by simpa using hr
  exact ⟨(m,n), ⟨⟨x,h,hm⟩, ⟨x,h,hn⟩⟩, by simpa only [hm, hn] using (expand b x).symm⟩

def cell (b : Frame) := tile b ∪ (fun y => b 1 + b 2 - y) '' tile b

theorem areaIso {f : Plane → Plane} (hf : Isometry f) (s : Set Plane) :
    volume (f '' s) = volume s := by
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  exact hf.euclideanHausdorffMeasure_image s

theorem cellArea (b : Frame) (h : volume (tile b) = 1) : volume (cell b) ≤ 2 := by
  have iso : Isometry (fun y => b 1 + b 2 - y) := by
    refine Isometry.of_dist_eq fun x y => ?_
    simp only [dist_eq_norm]
    rw [show b 1 + b 2 - x - (b 1 + b 2 - y) = -(x - y) by abel, norm_neg]
  refine (measure_union_le _ _).trans ?_
  rw [areaIso iso, h, one_add_one_eq_two]

theorem cellCompact (b : Frame) : IsCompact (cell b) := by
  have h : IsCompact (tile b) := (finite_range b).isCompact_convexHull ℝ
  exact h.union (h.image (continuous_const.sub continuous_id))

theorem covered (b : Frame) (x : Plane) :
    ∃ u ∈ lattice b, ∃ y ∈ cell b, y + u = x := by
  let m := ⌊b.coord 1 x⌋
  let n := ⌊b.coord 2 x⌋
  let u := m • (b 1 - b 0) + n • (b 2 - b 0)
  have hu : u ∈ lattice b := (lattice b).add_mem
    ((lattice b).zsmul_mem (edge b 1 0) m) ((lattice b).zsmul_mem (edge b 2 0) n)
  let y := x - u
  refine ⟨u, hu, y, ?_, sub_add_cancel _ _⟩
  have step (i : Fin 3) : b.coord i y = b.coord i x - l b i u := by
    have hh := diff b i x y
    rw [show x - y = u by unfold y; abel] at hh
    linarith
  have e1 : b.coord 1 y = Int.fract (b.coord 1 x) := by
    rw [step, ← Int.self_sub_floor]
    simp [u, m, diff]
  have e2 : b.coord 2 y = Int.fract (b.coord 2 x) := by
    rw [step, ← Int.self_sub_floor]
    simp [u, n, diff]
  by_cases h : 0 ≤ b.coord 0 y
  · left
    rw [tile, b.convexHull_eq_nonneg_coord]
    intro i
    fin_cases i
    · exact h
    · exact e1.ge.trans' (Int.fract_nonneg _)
    · exact e2.ge.trans' (Int.fract_nonneg _)
  · right
    refine ⟨b 1 + b 2 - y, ?_, by abel⟩
    rw [tile, b.convexHull_eq_nonneg_coord]
    intro i
    have eq := diff b i (b 1 + b 2 - y) (b 1)
    rw [show b 1 + b 2 - y - b 1 = b 2 - y by abel, diff] at eq
    fin_cases i <;> simp at eq ⊢ <;>
      linarith [Int.fract_lt_one (b.coord 1 x), Int.fract_lt_one (b.coord 2 x)]

abbrev Change := Plane ≃L[ℝ] Plane

def moved (b : Frame) (F : Change) :=
  (lattice b).map F.toLinearEquiv.toLinearMap.toAddMonoidHom

theorem transport (b : Frame) (F : Change) (area : volume (tile b) = 1)
    (σ : ℝ≥0∞) (slack : σ * ENNReal.ofReal |LinearMap.det F.toLinearEquiv.toLinearMap| ≤ 1) :
    (∀ r : ℝ, {u : Plane | u ∈ moved b F ∧ ‖u‖ ≤ r}.Finite) ∧
    Bornology.IsBounded (F '' cell b) ∧ σ * volume (F '' cell b) ≤ 2 ∧
    (∀ x : Plane, ∃ u ∈ moved b F, x ∈ ((fun y => y + u) '' (F '' cell b))) := by
  refine ⟨?_, ((cellCompact b).image F.continuous).isBounded, ?_, ?_⟩
  · intro r
    obtain ⟨s, hs⟩ := ((isCompact_closedBall (0 : Plane) r).image
      F.symm.continuous).isBounded.subset_ball 0
    refine ((locallyFinite b s).image F).subset ?_
    rintro _ ⟨⟨u, hu, rfl⟩, hr⟩
    change ‖F u‖ ≤ r at hr
    have hu' : u ∈ ball (0 : Plane) s :=
      hs ⟨F u, by simpa using hr, F.symm_apply_apply _⟩
    exact ⟨u, ⟨hu, (show ‖u‖ < s by simpa using hu').le⟩, rfl⟩
  · change σ * volume (F.toLinearEquiv.toLinearMap '' cell b) ≤ 2
    rw [Measure.addHaar_image_linearMap, ← mul_assoc]
    exact (mul_le_mul_left slack _).trans (by simpa using cellArea b area)
  · intro x
    obtain ⟨u, hu, y, hy, he⟩ := covered b (F.symm x)
    refine ⟨F u, ⟨u, hu, rfl⟩, F y, ⟨y, hy, rfl⟩, ?_⟩
    dsimp only
    rw [← map_add, he, F.apply_symm_apply]

/-- It suffices to test differences of centres with one tile at the origin. -/
theorem pairs (b : Frame) (F : Change) (A B : Set Plane) (u v : Plane)
    (hu : u ∈ moved b F) (hv : v ∈ moved b F)
    (h : ∀ w ∈ lattice b, F w = v - u →
      (A ∩ ((fun y => y + F w) '' B)).Subsingleton) :
    (((fun y => y + u) '' A) ∩ ((fun y => y + v) '' B)).Subsingleton := by
  obtain ⟨w, hw, eq⟩ := (moved b F).sub_mem hv hu
  have key := h w hw eq
  change F w = v - u at eq
  rw [eq] at key
  rintro _ ⟨⟨x, hx, rfl⟩, y, hy, hxy⟩ _ ⟨⟨a, ha, rfl⟩, c, hc, hac⟩
  dsimp only at hxy hac
  have e : y + (v - u) = x := by rw [← add_sub_assoc, hxy, add_sub_cancel_right]
  have f : c + (v - u) = a := by rw [← add_sub_assoc, hac, add_sub_cancel_right]
  exact congrArg (· + u) (key (show x ∈ _ from ⟨hx, y, hy, e⟩) (show a ∈ _ from ⟨ha, c, hc, f⟩))

open Filter Topology

/-- Uniformly for pairs in a compact tile, a small continuous deformation
cannot create any new lattice-valued differences. -/
theorem stable (b : Frame) (g : ℝ → Plane × Plane → Plane)
    (hg : ∀ p : Plane × Plane, ContinuousAt (fun z : ℝ × Plane × Plane => g z.1 z.2) (0,p)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p ∈ tile b ×ˢ tile b, g t p ∈ lattice b →
      ∃ q ∈ tile b ×ˢ tile b, g t p = g 0 q := by
  have hc : IsCompact (tile b) := (finite_range b).isCompact_convexHull ℝ
  apply (hc.prod hc).eventually_forall_of_forall_eventually
  intro p hp
  let a := g 0 p
  let S := {u : Plane | u ∈ lattice b ∧ ‖u‖ ≤ ‖a‖ + 1} \ {a}
  have closed : IsClosed S := ((locallyFinite b (‖a‖ + 1)).sdiff (t := {a})).isClosed
  have outside : Sᶜ ∈ 𝓝 a := closed.isOpen_compl.mem_nhds (by simp [S])
  have small : ball (0 : Plane) (‖a‖ + 1) ∈ 𝓝 a :=
    isOpen_ball.mem_nhds (by simp)
  filter_upwards [hg p outside, hg p small] with z h1 h2 hz
  refine ⟨p, hp, ?_⟩
  by_contra hn
  exact h1 ⟨⟨hz, (show ‖g z.1 z.2‖ < ‖a‖ + 1 by simpa using h2).le⟩, hn⟩

theorem limits {b : Frame} {x : Plane} (hx : x ∈ tile b) (i : Fin 3) :
    0 ≤ b.coord i x ∧ b.coord i x ≤ 1 := by
  rw [tile, b.convexHull_eq_nonneg_coord] at hx
  refine ⟨hx i, ?_⟩
  fin_cases i <;> simp only <;> linarith! [sum_coord b x, hx 0, hx 1, hx 2]

theorem sameCases (b : Frame) {w : Plane} (hw : w ∈ lattice b) (hne : w ≠ 0)
    {x y : Plane} (hx : x ∈ tile b) (hy : y ∈ tile b) (eq : w = x - y) :
    ∃ i : Fin 3, w = b i - b (i+1) ∨ w = -(b i - b (i+1)) := by
  obtain ⟨m, hm⟩ := hw 1
  obtain ⟨n, hn⟩ := hw 2
  have rep := expand b w
  rw [hm, hn] at rep
  have bd (i : Fin 3) : -1 ≤ l b i w ∧ l b i w ≤ 1 := by
    rw [eq, diff]
    constructor <;> linarith [(limits hx i).1, (limits hx i).2, (limits hy i).1, (limits hy i).2]
  have aux : (-1 : ℤ) ≤ m ∧ m ≤ 1 ∧ -1 ≤ n ∧ n ≤ 1 ∧ -1 ≤ m+n ∧ m+n ≤ 1 := by
    have hh : (-1 : ℝ) ≤ m ∧ (m : ℝ) ≤ 1 ∧ -1 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 1 ∧
        -1 ≤ (m : ℝ)+n ∧ (m : ℝ)+n ≤ 1 := by
      have := sum_l b w
      obtain ⟨a,c⟩ := bd 0
      obtain ⟨d,e⟩ := bd 1
      obtain ⟨f,g⟩ := bd 2
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    exact_mod_cast hh
  have cases : (m = 0 ∧ n = 0) ∨ (m = -1 ∧ n = 0) ∨ (m = 1 ∧ n = 0) ∨
      (m = 1 ∧ n = -1) ∨ (m = -1 ∧ n = 1) ∨ (m = 0 ∧ n = 1) ∨ (m = 0 ∧ n = -1) := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [hne] at rep
  · exact ⟨0, .inl (rep.trans (by norm_num))⟩
  · exact ⟨0, .inr (rep.trans (by norm_num))⟩
  · exact ⟨1, .inl (rep.trans (by norm_num; abel))⟩
  · exact ⟨1, .inr (rep.trans (by norm_num; abel))⟩
  · exact ⟨2, .inl (rep.trans (by norm_num; abel))⟩
  · exact ⟨2, .inr (rep.trans (by norm_num; abel))⟩

theorem crossCases (b : Frame) {w : Plane} (hw : w ∈ lattice b)
    {x y : Plane} (hx : x ∈ tile b) (hy : y ∈ tile b)
    (eq : w = x + y - (b 1 + b 2)) :
    ∃ i : Fin 3, w = b 0 - b i ∨ w = b i + b i - (b 1 + b 2) := by
  obtain ⟨m, hm⟩ := hw 1
  obtain ⟨n, hn⟩ := hw 2
  have rep := expand b w
  rw [hm, hn] at rep
  have lb (i : Fin 3) : -(b.coord i (b 1) + b.coord i (b 2)) ≤ l b i w := by
    rw [eq, show x + y - (b 1 + b 2) = (x - b 1) + (y - b 2) by abel,
      map_add, diff, diff]
    linarith [(limits hx i).1, (limits hy i).1]
  have aux : (-1 : ℤ) ≤ m ∧ -1 ≤ n ∧ m+n ≤ 0 := by
    have a := lb 0
    have c := lb 1
    have d := lb 2
    simp at a c d
    have e := sum_l b w
    have hh : (-1 : ℝ) ≤ m ∧ -1 ≤ (n : ℝ) ∧ (m : ℝ)+n ≤ 0 :=
      ⟨by linarith, by linarith, by linarith⟩
    exact_mod_cast hh
  have cases : (m = 0 ∧ n = 0) ∨ (m = -1 ∧ n = 0) ∨ (m = 0 ∧ n = -1) ∨
      (m = -1 ∧ n = -1) ∨ (m = 1 ∧ n = -1) ∨ (m = -1 ∧ n = 1) := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨0, .inl (rep.trans (by norm_num))⟩
  · exact ⟨1, .inl (rep.trans (by norm_num))⟩
  · exact ⟨2, .inl (rep.trans (by norm_num))⟩
  · exact ⟨0, .inr (rep.trans (by norm_num; abel))⟩
  · exact ⟨1, .inr (rep.trans (by norm_num))⟩
  · exact ⟨2, .inr (rep.trans (by norm_num))⟩

end
end TrianglePacking
