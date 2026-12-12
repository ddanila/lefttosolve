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

def point (b : Frame) (i : Fin 3) (s : ℝ) :=
  AffineMap.lineMap (b (i+2)) (b (i+1)) s

theorem pointCoord (b : Frame) (i j : Fin 3) (s : ℝ) :
    b.coord j (point b i s) =
      (1-s) * (if j = i+2 then 1 else 0) + s * (if j = i+1 then 1 else 0) := by
  rw [point, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
    AffineBasis.coord_apply, AffineBasis.coord_apply, smul_eq_mul, smul_eq_mul]

theorem pointZero (b : Frame) (i : Fin 3) (s : ℝ) : b.coord i (point b i s) = 0 := by
  rw [pointCoord]
  rw [if_neg (show i ≠ i+2 by fin_cases i <;> decide), if_neg (show i ≠ i+1 by fin_cases i <;> decide)]
  ring

theorem inward (b : Frame) (z : Plane) (hz : z ≠ 0) : ∃ i, l b i z < 0 := by
  by_contra! h
  have e := sum_l b z
  have h1 : l b 1 z = 0 := by linarith [h 0, h 1, h 2]
  have h2 : l b 2 z = 0 := by linarith [h 0, h 1, h 2]
  exact hz ((expand b z).trans (by rw [h1,h2]; simp))

theorem blocks (b : Frame) {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (L : AddSubgroup Plane) (B : Set Plane)
    (contact : ∀ i, ∃ v ∈ L, point b i s ∈ closure (interior ((fun y => y + v) '' B))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : Plane, z ≠ 0 → ‖z‖ < δ →
      ∃ v ∈ L, ∃ x ∈ interior (tile b), x + z ∈ closure (interior ((fun y => y + v) '' B)) := by
  have small : ∀ᶠ z in 𝓝 (0 : Plane), ∀ j, l b j z < min s (1-s) := by
    rw [eventually_all]
    intro j
    refine (l b j).continuous_of_finiteDimensional.continuousAt.eventually (p := fun y => y < min s (1-s)) ?_
    exact eventually_lt_nhds (by simpa using lt_min hs (sub_pos.mpr hs'))
  obtain ⟨δ, hδ, ball⟩ := Metric.eventually_nhds_iff_ball.mp small
  refine ⟨δ, hδ, ?_⟩
  intro z hz hδz
  obtain ⟨i, hi⟩ := inward b z hz
  obtain ⟨v, hv, hp⟩ := contact i
  refine ⟨v, hv, point b i s - z, ?_, by rwa [sub_add_cancel]⟩
  rw [tile, b.interior_convexHull]
  intro j
  have eq := diff b j (point b i s) (point b i s - z)
  rw [sub_sub_cancel] at eq
  by_cases e : j = i
  · subst j
    rw [pointZero] at eq
    linarith
  have lt := ball z (show z ∈ Metric.ball (0 : Plane) δ by simpa using hδz) j
  rw [lt_min_iff] at lt
  rw [pointCoord] at eq
  have cases : (j = i+1 ∧ j ≠ i+2) ∨ (j = i+2 ∧ j ≠ i+1) := by
    fin_cases i <;> fin_cases j <;> first | decide | exact (e rfl).elim
  rcases cases with ⟨a,c⟩|⟨a,c⟩ <;> rw [if_pos a, if_neg c] at eq <;> linarith [lt.1, lt.2]

abbrev Turn := Plane ≃ₗᵢ[ℝ] Plane

def offset (b : Frame) (R : Turn) (s : ℝ) (i : Fin 3) :=
  point b i s + R (b (i+1))

theorem exposed (b : Frame) (k : Fin 3) (f : Plane →ₗ[ℝ] ℝ)
    (vert : ∀ j, j ≠ k → 0 < f (b j - b k)) {y : Plane} (hy : y ∈ tile b) :
    y = b k ∨ 0 < f (y - b k) := by
  let S := {x : Plane | x = b k ∨ 0 < f (x - b k)}
  have sub : range b ⊆ S := by
    rintro _ ⟨j,rfl⟩
    by_cases h : j = k
    · exact .inl (congrArg b h)
    exact .inr (vert j h)
  have hc : Convex ℝ S := by
    refine convex_iff_forall_pos.mpr ?_
    intro x hx z hz a c ha hc he
    have eq : a • x + c • z - b k = a • (x - b k) + c • (z - b k) := by
      conv_lhs => rhs; rw [← one_smul ℝ (b k), ← he]
      module
    change x = b k ∨ 0 < f (x - b k) at hx
    change z = b k ∨ 0 < f (z - b k) at hz
    rcases hx with rfl|hx <;> rcases hz with rfl|hz
    · exact .inl (by rw [← add_smul, he, one_smul])
    all_goals
      right
      rw [eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      try simp only [sub_self, map_zero, mul_zero, zero_add, add_zero]
      positivity
  exact convexHull_min sub hc hy

theorem uniquePoint (b : Frame) (R : Turn) (s : ℝ) (i : Fin 3)
    (vert : ∀ j, j ≠ i+1 → 0 < l b i (R (b j - b (i+1))))
    {x y : Plane} (hx : x ∈ tile b) (hy : y ∈ tile b)
    (eq : x + R y = offset b R s i) : x = point b i s := by
  rcases exposed b (i+1) ((l b i).comp R.toLinearEquiv.toLinearMap) vert hy with h|h
  · rw [h, offset] at eq
    exact add_right_cancel eq
  · change 0 < l b i (R (y - b (i+1))) at h
    rw [offset] at eq
    have e : R (y - b (i+1)) = point b i s - x := by
      rw [map_sub, sub_eq_sub_iff_add_eq_add, add_comm, eq]
    rw [e, diff, pointZero] at h
    linarith [(limits hx i).1]

def second (b : Frame) (R : Turn) (s : ℝ) :=
  (fun y => offset b R s 0 - R y) '' tile b

theorem touch (b : Frame) (R : Turn) (s : ℝ) (i : Fin 3) (v : Plane)
    (hv : v = offset b R s i - offset b R s 0) :
    point b i s ∈ closure (interior ((fun y => y + v) '' second b R s)) := by
  let e : Plane ≃ₜ Plane := ((R.toHomeomorph.trans (Homeomorph.neg Plane)).trans
    (Homeomorph.addLeft (offset b R s 0))).trans (Homeomorph.addRight v)
  have eq : (fun y => y + v) '' second b R s = e '' tile b := by
    rw [second, image_image]
    simp only [sub_eq_add_neg]
    rfl
  rw [eq, ← e.image_interior, ← e.image_closure]
  refine ⟨b (i+1), ?_, ?_⟩
  · have hc : Convex ℝ (tile b) := convex_convexHull _ _
    rw [hc.closure_interior_eq_closure_of_nonempty_interior
      ⟨_, b.centroid_mem_interior_convexHull⟩]
    exact subset_closure (subset_convexHull ℝ _ (mem_range_self _))
  · change offset b R s 0 + -R (b (i+1)) + v = _
    rw [hv]
    unfold offset
    abel

open scoped EuclideanSpace
abbrev Facing := Orientation ℝ Plane (Fin 2)

def slope (b : Frame) (o : Facing) (i : Fin 3) :=
  l b i (o.rightAngleRotation (b (i+2) - b (i+1)))

/-- The three transverse velocities have the same strict sign. -/
theorem facing (b : Frame) : ∃ o : Facing, ∀ i, 0 < slope b o i := by
  let o : Facing := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  let J := o.rightAngleRotation
  let e := b 1 - b 0
  let f := b 2 - b 0
  let A := l b 1 (J e)
  let B := l b 1 (J f)
  let C := l b 2 (J e)
  let D := l b 2 (J f)
  have he : J e = A • e + C • f := expand b _
  have proj (i : Fin 3) : A * l b i (J e) + C * l b i (J f) = -l b i e := by
    have hh : J (J e) = -e := o.rightAngleRotation_rightAngleRotation _
    rw [he, map_add, map_smul, map_smul] at hh
    simpa only [map_add, map_smul, smul_eq_mul, map_neg] using congrArg (l b i) hh
  have h1 : A*A+C*B = -1 := by
    have h := proj 1
    rw [show l b 1 e = 1 by simp [e, diff]] at h
    exact h
  have h2 : A*C+C*D = 0 := by
    have h := proj 2
    rw [show l b 2 e = 0 by simp [e, diff], neg_zero] at h
    exact h
  have cn : C ≠ 0 := by intro h; rw [h] at h1; nlinarith
  have hd : D = -A := by apply mul_left_cancel₀ cn; linarith
  have s0 : slope b o 0 = A + C - B - D := by
    change l b 0 (J (b 2 - b 1)) = _
    rw [show b 2 - b 1 = f - e by unfold f e; abel, map_sub, map_sub]
    unfold A C B D
    linarith [sum_l b (J e), sum_l b (J f)]
  have s1 : slope b o 1 = -B := by
    change l b 1 (J (b 0 - b 2)) = _
    rw [← neg_sub, map_neg, map_neg]
  have s2 : slope b o 2 = C := rfl
  have pos (i : Fin 3) : 0 < C * slope b o i := by
    fin_cases i
    · change 0 < C * slope b o 0
      rw [s0, hd]
      nlinarith [sq_nonneg (A+C)]
    · change 0 < C * slope b o 1
      rw [s1]
      nlinarith
    · exact mul_self_pos.mpr cn
  rcases cn.lt_or_gt with neg|pos'
  · refine ⟨-o, fun i => ?_⟩
    rw [slope, Orientation.rightAngleRotation_neg_orientation, map_neg, neg_pos]
    exact neg_of_mul_pos_right (pos i) neg.le
  · exact ⟨o, fun i => pos_of_mul_pos_right (pos i) pos'.le⟩

end
end TrianglePacking
