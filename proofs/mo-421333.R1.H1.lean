import OMAReductions.R_mo_421333_R1

/-! Two triangle orbits with one small positive rotation and a smaller
slide. Barycentric coordinates control the lattice, the strict gaps and
the three edge contacts. Earlier two-orientation construction by
@jdnsjxhbsjdhj, LTS note #1895230 citing #1851852 and #1851879.
Source: https://mathoverflow.net/questions/421333 -/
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
theorem stable {X : Type} [TopologicalSpace X] [Zero X] (b : Frame) (g : X → Plane × Plane → Plane)
    (hg : ∀ p : Plane × Plane, ContinuousAt (fun z : X × Plane × Plane => g z.1 z.2) (0,p)) :
    ∀ᶠ t in 𝓝 (0 : X), ∀ p ∈ tile b ×ˢ tile b, g t p ∈ lattice b →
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

def rot (o : Facing) (t : ℝ) : Turn := o.rotation t

@[simp] theorem rotZero (o : Facing) (x : Plane) : rot o 0 x = x := by
  simp [rot]

theorem rotFormula (o : Facing) (t : ℝ) (x : Plane) :
    rot o t x = Real.cos t • x + Real.sin t • o.rightAngleRotation x := by
  rfl

theorem rotContinuous (o : Facing) : Continuous (fun p : ℝ × Plane => rot o p.1 p.2) := by
  simp only [rotFormula]
  fun_prop

theorem transverse (b : Frame) (o : Facing) (ho : ∀ i, 0 < slope b o i)
    {t : ℝ} (ht : 0 < t) (ht' : t < Real.pi) (i : Fin 3) :
    0 < l b i (rot o t (b (i+2) - b (i+1))) ∧
    l b i ((rot o t).symm (b (i+2) - b (i+1))) < 0 := by
  have eq : l b i (b (i+2) - b (i+1)) = 0 := by
    rw [diff, AffineBasis.coord_apply_ne _ (by fin_cases i <;> decide),
      AffineBasis.coord_apply_ne _ (by fin_cases i <;> decide), sub_zero]
  have pos := mul_pos (Real.sin_pos_of_pos_of_lt_pi ht ht') (ho i)
  have inv : ∀ x, (rot o t).symm x =
      Real.cos t • x - Real.sin t • o.rightAngleRotation x := fun x => o.rotation_symm_apply t x
  rw [rotFormula, inv]
  simp only [map_add, map_sub (l b i) (Real.cos t • _) _, map_smul, smul_eq_mul, eq,
    mul_zero, zero_add, zero_sub, neg_lt_zero]
  exact ⟨pos, pos⟩

def good (b : Frame) (R : Turn) (s : ℝ) (i : Fin 3) : Prop :=
  l b i (offset b R s i - offset b R s (i+1)) < -1 ∧
  1 < l b (i+1) (R.symm (offset b R s i - offset b R s (i+1))) ∧
  0 < l b (i+1) (offset b R s i + offset b R s (i+2) - offset b R s (i+1) -
    (b (i+1) + R (b (i+1))))

theorem gaps (b : Frame) (R : Turn)
    (tr : ∀ i, 0 < l b i (R (b (i+2) - b (i+1))) ∧
      l b i (R.symm (b (i+2) - b (i+1))) < 0) (i : Fin 3) :
    good b R 0 i := by
  have c1 : i + 1 + 2 = i := by fin_cases i <;> decide
  have c2 : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
  have c3 : i + 2 + 2 = i + 1 := by fin_cases i <;> decide
  have c4 : i + 2 + 1 = i := by fin_cases i <;> decide
  have e : offset b R 0 i - offset b R 0 (i+1) =
      (b (i+2) - b i) - R (b (i+2) - b (i+1)) := by
    simp only [offset, point, AffineMap.lineMap_apply_module, sub_zero, one_smul,
      zero_smul, add_zero, c1, c2, map_sub]
    abel
  have eq : offset b R 0 i + offset b R 0 (i+2) - offset b R 0 (i+1) -
      (b (i+1) + R (b (i+1))) = R (b i - b (i+2)) - (b i - b (i+2)) := by
    simp only [offset, point, AffineMap.lineMap_apply_module, sub_zero, one_smul,
      zero_smul, add_zero, c1, c2, c3, c4, map_sub]
    abel
  have h := tr (i+1)
  rw [c1,c2] at h
  have d : l b i (b (i+2) - b i) = -1 := by
    rw [diff, b.coord_apply_ne (by fin_cases i <;> decide), b.coord_apply_eq, zero_sub]
  have f : l b (i+1) (b i - b (i+2)) = 0 := by
    rw [diff, b.coord_apply_ne (by fin_cases i <;> decide),
      b.coord_apply_ne (by fin_cases i <;> decide), sub_zero]
  have g : l b (i+1) (b (i+2) - b (i+1)) = -1 := by
    rw [diff, b.coord_apply_ne (by fin_cases i <;> decide), b.coord_apply_eq, zero_sub]
  unfold good
  rw [e, eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [map_sub, d]
    exact sub_lt_self _ (tr i).1
  · rw [map_sub, R.symm_apply_apply, ← neg_sub (b i), map_neg, map_sub, map_neg, g]
    linarith [h.2]
  · rw [map_sub, f, sub_zero]
    exact h.1

abbrev Params := ℝ × ℝ
abbrev Op := Plane →L[ℝ] Plane

def d (b : Frame) (o : Facing) (p : Params) (i : Fin 3) := offset b (rot o p.1) p.2 i

theorem dc (b : Frame) (o : Facing) (i : Fin 3) : Continuous (fun p => d b o p i) := by
  simp only [d, offset, point, AffineMap.lineMap_apply_module, rotFormula]
  fun_prop

theorem d0 (b : Frame) (o : Facing) (i : Fin 3) :
    d b o 0 i = b (i+2) + b (i+1) := by simp [d, offset, point]

def deform (b : Frame) (o : Facing) (p : Params) : Op :=
  (l b 1).toContinuousLinearMap.smulRight (d b o p 0 - d b o p 1) +
  (l b 2).toContinuousLinearMap.smulRight (d b o p 0 - d b o p 2)

theorem deformApply (b : Frame) (o : Facing) (p : Params) (x : Plane) :
    deform b o p x = l b 1 x • (d b o p 0 - d b o p 1) +
      l b 2 x • (d b o p 0 - d b o p 2) := rfl

theorem deformEdge (b : Frame) (o : Facing) (p : Params) (i : Fin 3) :
    deform b o p (b 0 - b i) = d b o p i - d b o p 0 := by
  fin_cases i <;> simp [deformApply, diff]

theorem deformZero (b : Frame) (o : Facing) : deform b o 0 = 1 := by
  ext x : 1
  change deform b o 0 x = x
  rw [deformApply, d0, d0, d0]
  have e : b (0+2) + b (0+1) - (b (1+2) + b (1+1)) = b 1 - b 0 := by
    change b 2 + b 1 - (b 0 + b 2) = _
    abel
  have f : b (0+2) + b (0+1) - (b (2+2) + b (2+1)) = b 2 - b 0 := by
    change b 2 + b 1 - (b 1 + b 0) = _
    abel
  rw [e,f]
  exact (expand b x).symm

theorem deformCont (b : Frame) (o : Facing) : Continuous (deform b o) := by
  exact ((ContinuousLinearMap.smulRightL ℝ Plane Plane (l b 1).toContinuousLinearMap).continuous.comp
    ((dc b o 0).sub (dc b o 1))).add
    ((ContinuousLinearMap.smulRightL ℝ Plane Plane (l b 2).toContinuousLinearMap).continuous.comp
    ((dc b o 0).sub (dc b o 2)))

theorem invCont (b : Frame) (o : Facing) :
    ContinuousAt (fun p => (deform b o p).inverse) 0 := by
  have h : ContinuousAt (ContinuousLinearMap.inverse : Op → Op) (deform b o 0) := by
    rw [deformZero, ← ContinuousLinearMap.ringInverse_eq_inverse]
    exact NormedRing.inverse_continuousAt (1 : Opˣ)
  exact h.comp (deformCont b o).continuousAt

theorem slack (b : Frame) (o : Facing) {σ : ℝ≥0∞} (h : σ < 1) :
    ∀ᶠ p in 𝓝 (0 : Params), (deform b o p).det ≠ 0 ∧
      σ * ENNReal.ofReal |(deform b o p).det| ≤ 1 := by
  have hd := (ContinuousLinearMap.continuous_det.comp (deformCont b o)).continuousAt
    (x := (0 : Params))
  have he : (deform b o 0).det = 1 := by rw [deformZero]; exact LinearMap.det_id
  have ne := hd.eventually_ne (y := 0) (by simp [he])
  have ht := ENNReal.Tendsto.const_mul (a := σ)
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hd.abs) (.inr (by exact h.ne_top))
  have lt := ht.eventually (gt_mem_nhds (a := 1) (by simpa [he] using h))
  exact ne.and (lt.mono fun _ hr => le_of_lt hr)

def square (b : Frame) := tile b ×ˢ tile b

def controlled (b : Frame) (o : Facing) (p : Params)
    (g : Params → Plane × Plane → Plane) : Prop :=
  ∀ q ∈ square b, ∀ w ∈ lattice b, deform b o p w = g p q →
    ∃ r ∈ square b, w = g 0 r

theorem control (b : Frame) (o : Facing) (g : Params → Plane × Plane → Plane)
    (hg : Continuous (fun z : Params × Plane × Plane => g z.1 z.2)) :
    ∀ᶠ p in 𝓝 (0 : Params), controlled b o p g := by
  let f (p : Params) (q : Plane × Plane) := (deform b o p).inverse (g p q)
  have hc : ∀ q, ContinuousAt (fun z : Params × Plane × Plane => f z.1 z.2) (0,q) := by
    intro q
    have h : ContinuousAt (fun p => (deform b o p).inverse) (Prod.fst ((0 : Params), q)) := invCont b o
    exact (h.comp continuousAt_fst).clm_apply hg.continuousAt
  filter_upwards [stable b f hc, slack b o (show (0 : ℝ≥0∞) < 1 by simp)] with p hp hn
  intro q hq w hw eq
  have inv : f p q = w := by
    let F := ((deform b o p).toLinearMap.equivOfDetNeZero hn.1).toContinuousLinearEquiv
    unfold f
    rw [← eq]
    change (F : Op).inverse (F w) = w
    rw [ContinuousLinearMap.inverse_equiv]
    exact F.symm_apply_apply _
  obtain ⟨r, hr, e⟩ := hp q hq (by rwa [inv])
  rw [inv] at e
  refine ⟨r, hr, e.trans ?_⟩
  unfold f
  rw [deformZero]
  change ((ContinuousLinearEquiv.refl ℝ Plane : Change) : Op).inverse _ = _
  rw [ContinuousLinearMap.inverse_equiv]
  rfl

theorem neighbourhood (b : Frame) (o : Facing) :
    ∀ᶠ p in 𝓝 (0 : Params),
      controlled b o p (fun _ q => q.1 - q.2) ∧
      controlled b o p (fun u q => rot o u.1 (q.1 - q.2)) ∧
      controlled b o p (fun u q => q.1 + rot o u.1 q.2 - d b o u 0) := by
  refine (control _ _ _ ?_).and ((control _ _ _ ?_).and (control _ _ _ ?_))
  · fun_prop
  · simp only [rotFormula]
    fun_prop
  · apply Continuous.sub
    · simp only [rotFormula]
      fun_prop
    · exact (dc b o 0).comp continuous_fst

def supports (b : Frame) (R : Turn) : Prop :=
  ∀ i j, j ≠ i → l b i (R (b j - b i)) < 0

def corners (b : Frame) (R : Turn) : Prop :=
  ∀ i j, j ≠ i+1 → 0 < l b i (R (b j - b (i+1)))

set_option maxHeartbeats 600000 in
theorem chooseParams (b : Frame) (o : Facing) (ho : ∀ i, 0 < slope b o i)
    {P : Params → Prop} (hp : ∀ᶠ p in 𝓝 (0 : Params), P p) :
    ∃ t s : ℝ, P (t,s) ∧ 0 < s ∧ s < 1 ∧ supports b (rot o t) ∧
      corners b (rot o t) ∧ ∀ i, good b (rot o t) s i := by
  have sup : ∀ᶠ t : ℝ in 𝓝 0, supports b (rot o t) := by
    unfold supports
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases h : j = i
    · exact Eventually.of_forall (fun _ hn => (hn h).elim)
    have hc : Continuous (fun t => l b i (rot o t (b j - b i))) :=
      (l b i).continuous_of_finiteDimensional.comp
        (show Continuous (fun t : ℝ => rot o t (b j - b i)) by simp only [rotFormula]; fun_prop)
    have hh : l b i (rot o 0 (b j - b i)) < 0 := by
      rw [rotZero, diff, b.coord_apply_ne (Ne.symm h), b.coord_apply_eq]
      norm_num
    exact (hc.continuousAt.eventually (gt_mem_nhds hh)).mono (fun _ h' _ => h')
  have hp' : ∀ᶠ t : ℝ in 𝓝 0, ∀ᶠ s : ℝ in 𝓝 0, P (t,s) := by
    change ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), P p at hp
    rw [nhds_prod_eq] at hp
    exact hp.curry
  obtain ⟨t, ⟨⟨htP, htS⟩, htπ⟩, ht⟩ :=
    ((((hp'.and sup).and (gt_mem_nhds Real.pi_pos)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
  have tr := transverse b o ho (t := t) ht htπ
  have ge : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, good b (rot o t) s i := by
    rw [eventually_all]
    intro i
    have hc (j : Fin 3) : Continuous (fun s => offset b (rot o t) s j) :=
      by simp only [offset, point, AffineMap.lineMap_apply_module]; fun_prop
    obtain ⟨a,c,e⟩ := gaps b _ tr i
    have h1 := (l b i).continuous_of_finiteDimensional.comp ((hc i).sub (hc (i+1)))
    have h2 := (l b (i+1)).continuous_of_finiteDimensional.comp
      ((rot o t).symm.continuous.comp ((hc i).sub (hc (i+1))))
    have h3 := (l b (i+1)).continuous_of_finiteDimensional.comp
      ((((hc i).add (hc (i+2))).sub (hc (i+1))).sub
        (continuous_const (y := b (i+1) + rot o t (b (i+1)))))
    exact (h1.continuousAt.eventually (gt_mem_nhds a)).and
      ((h2.continuousAt.eventually (lt_mem_nhds c)).and (h3.continuousAt.eventually (lt_mem_nhds e)))
  obtain ⟨s, ⟨⟨hP, hG⟩, h1⟩, h0⟩ :=
    ((((htP.and ge).and (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
  refine ⟨t, s, hP, h0, h1, htS, ?_, hG⟩
  intro i j hj
  have cases : j = i ∨ j = i+2 := by
    fin_cases i <;> fin_cases j <;> first | decide | exact (hj rfl).elim
  rcases cases with rfl|rfl
  · have hh := htS j (j+1) (by fin_cases j <;> decide)
    rw [← neg_sub, map_neg, map_neg, neg_pos]
    exact hh
  · exact (tr i).1

theorem noDiff (b : Frame) (o : Facing) (p : Params)
    (hg : ∀ i, good b (rot o p.1) p.2 i)
    {w : Plane} (hw : w ∈ lattice b) (hn : w ≠ 0)
    (ref : ∃ q ∈ square b, w = q.1 - q.2)
    {x y : Plane} (hx : x ∈ tile b) (hy : y ∈ tile b)
    (eq : deform b o p w = x - y ∨ deform b o p w = rot o p.1 (x - y)) : False := by
  obtain ⟨q, hq, hq'⟩ := ref
  obtain ⟨i, hi⟩ := sameCases b hw hn hq.1 hq.2 hq'
  let v := d b o p i - d b o p (i+1)
  have ex : deform b o p (b (i+1) - b i) = v := by
    rw [show b (i+1) - b i = (b 0 - b i) - (b 0 - b (i+1)) by abel,
      map_sub, deformEdge, deformEdge]
    unfold v
    abel
  have bad (a c : Plane) (ha : a ∈ tile b) (hc : c ∈ tile b)
      (he : v = a - c ∨ v = rot o p.1 (a - c)) : False := by
    have low : l b i v < -1 := (hg i).1
    have high : 1 < l b (i+1) ((rot o p.1).symm v) := (hg i).2.1
    rcases he with e|e
    · rw [e, diff] at low
      linarith [(limits ha i).1, (limits hc i).2]
    · rw [e, LinearIsometryEquiv.symm_apply_apply, diff] at high
      linarith [(limits ha (i+1)).2, (limits hc (i+1)).1]
  rcases hi with e|e
  · rw [e, ← neg_sub, map_neg, ex] at eq
    apply bad y x hy hx
    rw [← neg_sub x y, map_neg]
    exact eq.imp neg_eq_iff_eq_neg.mp neg_eq_iff_eq_neg.mp
  · rw [e, neg_sub, ex] at eq
    exact bad x y hx hy eq

theorem noDouble (b : Frame) (o : Facing) (p : Params)
    (hg : ∀ i, good b (rot o p.1) p.2 i) (hs : supports b (rot o p.1))
    (i : Fin 3) {x y : Plane} (hx : x ∈ tile b) (hy : y ∈ tile b)
    (eq : x + rot o p.1 y = d b o p 0 + deform b o p (b i + b i - (b 1 + b 2))) :
    False := by
  let k := i+2
  have ki : k+1 = i := by unfold k; fin_cases i <;> decide
  have e : b i + b i - (b 1 + b 2) =
      (b 0 - b k) + (b 0 - b (k+2)) - (b 0 - b (k+1)) := by
    unfold k
    fin_cases i
    · change b 0 + b 0 - (b 1 + b 2) = (b 0 - b 2) + (b 0 - b 1) - (b 0 - b 0)
      abel
    · change b 1 + b 1 - (b 1 + b 2) = (b 0 - b 0) + (b 0 - b 2) - (b 0 - b 1)
      abel
    · change b 2 + b 2 - (b 1 + b 2) = (b 0 - b 1) + (b 0 - b 0) - (b 0 - b 2)
      abel
  rw [e, map_sub, map_add, deformEdge, deformEdge, deformEdge] at eq
  have pos : 0 < l b (k+1) (d b o p k + d b o p (k+2) - d b o p (k+1) -
      (b (k+1) + rot o p.1 (b (k+1)))) := (hg k).2.2
  have e' : d b o p k + d b o p (k+2) - d b o p (k+1) = x + rot o p.1 y := by
    rw [eq]; abel
  rw [e', ki, add_sub_add_comm, ← map_sub (rot o p.1), map_add, diff, b.coord_apply_eq] at pos
  have hn : l b i (rot o p.1 (y - b i)) ≤ 0 := by
    let f := (l b i).comp (rot o p.1).toLinearEquiv.toLinearMap
    have vert : ∀ j, j ≠ i → 0 < (-f) (b j - b i) := by
      intro j hj
      exact neg_pos.mpr (hs i j hj)
    rcases exposed b i (-f) vert hy with rfl|h
    · simp
    · exact (neg_pos.mp h).le
  linarith [(limits hx i).2]

set_option maxHeartbeats 1500000 in
theorem solve : OMA.R_mo_421333_R1.H1 := by
  intro T ht σ hσ
  obtain ⟨b, rfl⟩ := frame ht
  obtain ⟨o, ho⟩ := facing b
  obtain ⟨t,s, ⟨⟨ca, cb, cc⟩, hn, ha⟩, hs, hs', sup, cor, hg⟩ :=
    chooseParams b o ho ((neighbourhood b o).and (slack b o hσ))
  let p := (t,s)
  let R := rot o t
  let F : Change := ((deform b o p).toLinearMap.equivOfDetNeZero hn).toContinuousLinearEquiv
  obtain ⟨lf, bd, area, cover⟩ := transport b F ht.2 σ ha
  have iso : Isometry (fun y => d b o p 0 - R y) := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [dist_sub_left, R.isometry.dist_eq]
  let e : Plane ≃ᵢ Plane := ⟨Equiv.ofBijective _ ⟨iso.injective, by
    intro x
    exact ⟨R.symm (d b o p 0 - x), by simp⟩⟩, iso⟩
  refine ⟨moved b F, second b R s, F '' cell b, ⟨e, rfl⟩, (areaIso iso _).trans ht.2,
    lf, bd, area, cover, ?_, ?_, ?_⟩
  · intro u hu v hv hne
    have ne (w : Plane) (eq : F w = v - u) : w ≠ 0 := by
      rintro rfl
      rw [map_zero] at eq
      exact hne (sub_eq_zero.mp eq.symm).symm
    constructor
    · apply pairs b F _ _ u v hu hv
      intro w hw he
      rintro x ⟨hx, y, hy, rfl⟩
      have eq : deform b o p w = y + F w - y := by
        rw [add_sub_cancel_left]; rfl
      exact (noDiff b o p hg hw (ne _ he) (ca (y + F w,y) ⟨hx,hy⟩ _ hw eq)
        hx hy (.inl eq)).elim
    · apply pairs b F _ _ u v hu hv
      intro w hw he
      rintro _ ⟨⟨x,hx,rfl⟩, _, ⟨y,hy,rfl⟩, eq⟩
      change d b o p 0 - R y + F w = d b o p 0 - R x at eq
      have e' : deform b o p w = R (y - x) := by
        change F w = _
        rw [map_sub]
        exact add_left_cancel (a := d b o p 0 - R y) (eq.trans (by abel))
      obtain ⟨q,hq,eq'⟩ := cb (y,x) ⟨hy,hx⟩ w hw e'
      change w = rot o 0 (q.1 - q.2) at eq'
      rw [rotZero] at eq'
      exact (noDiff b o p hg hw (ne _ he) ⟨q,hq,eq'⟩ hy hx (.inr e')).elim
  · intro u hu v hv
    apply pairs b F _ _ u v hu hv
    intro w hw he
    have test {x : Plane} (hx : x ∈ tile b ∩ ((fun y => y + F w) '' second b R s)) :
        ∃ i : Fin 3, w = b 0 - b i ∧ x = point b i s := by
      obtain ⟨hx, _, ⟨y,hy,rfl⟩, eq⟩ := hx
      change d b o p 0 - R y + F w = x at eq
      have eq' : deform b o p w = x + R y - d b o p 0 := by
        change F w = _
        rw [← eq]; abel
      obtain ⟨q,hq,hq'⟩ := cc (x,y) ⟨hx,hy⟩ w hw eq'
      change w = q.1 + rot o 0 q.2 - d b o 0 0 at hq'
      rw [rotZero, d0, add_comm (b (0+2))] at hq'
      obtain ⟨i,hi⟩ := crossCases b hw hq.1 hq.2 hq'
      have e' : x + R y = d b o p 0 + deform b o p w := by rw [eq']; abel
      rcases hi with h|h
      · refine ⟨i, h, uniquePoint b R s i (cor i) hx hy ?_⟩
        rw [e', h, deformEdge, add_sub_cancel]
        rfl
      · rw [h] at e'
        exact (noDouble b o p hg sup i hx hy e').elim
    intro x hx y hy
    obtain ⟨i,hi,ex⟩ := test hx
    obtain ⟨j,hj,ey⟩ := test hy
    have h := hi.symm.trans hj
    rw [sub_eq_add_neg, sub_eq_add_neg] at h
    have eq := b.ind.injective (neg_injective (add_left_cancel h))
    rw [ex,ey,eq]
  · apply blocks b hs hs'
    intro i
    exact ⟨F (b 0 - b i), ⟨_, edge b 0 i, rfl⟩, touch b R s i _ (deformEdge b o p i)⟩

end
end TrianglePacking

theorem OMA.solution : OMA.R_mo_421333_R1.H1 := TrianglePacking.solve
