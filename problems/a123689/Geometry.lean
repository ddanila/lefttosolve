import Mathlib

namespace A123689
open Set

def centers (p : ℤ × ℤ) (r : ℝ) : Set (ℝ × ℝ) :=
  {c | ((p.1 : ℝ) - c.1)^2 + ((p.2 : ℝ) - c.2)^2 ≤ r^2}

/-- A lattice point covered at every vertex is covered throughout the cell. -/
theorem centers_convex (p : ℤ × ℤ) (r : ℝ) : Convex ℝ (centers p r) := by
  intro x hx y hy a b ha hb hab
  simp only [centers, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at hx hy ⊢
  have h := mul_nonneg (mul_nonneg ha hb)
    (add_nonneg (sq_nonneg (x.1 - y.1)) (sq_nonneg (x.2 - y.2)))
  have he (z u v : ℝ) :
      (z - (a*u + b*v))^2 =
        a*(z-u)^2 + b*(z-v)^2 - a*b*(u-v)^2 := by
    linear_combination
      (a*u^2 + b*v^2 - z^2) * hab
  rw [he, he]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
    congrArg (fun t : ℝ => t * r^2) hab]

theorem covers_cell {p : ℤ × ℤ} {r : ℝ} {verts : Set (ℝ × ℝ)} {c : ℝ × ℝ}
    (hv : verts ⊆ centers p r) (hc : c ∈ convexHull ℝ verts) : c ∈ centers p r :=
  convexHull_min hv (centers_convex p r) hc

def covered (r : ℝ) (c : ℝ × ℝ) : Set (ℤ × ℤ) := {p | c ∈ centers p r}

noncomputable def count (r : ℝ) (c : ℝ × ℝ) : ℕ := (covered r c).ncard

private theorem count_equiv (r : ℝ) (c d : ℝ × ℝ) (e : (ℤ × ℤ) ≃ (ℤ × ℤ))
    (h : ∀ p, c ∈ centers p r ↔ d ∈ centers (e p) r) : count r c = count r d := by
  have he : covered r c = e ⁻¹' covered r d := Set.ext h
  change (covered r c).ncard = (covered r d).ncard
  rw [he]
  exact Set.ncard_preimage_of_injective_subset_range e.injective (fun p _ => e.surjective p)

theorem count_translate (r : ℝ) (c : ℝ × ℝ) (k : ℤ) :
    count r c = count r (c.1 - k, c.2) := by
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) := {
    toFun := fun p => (p.1 - k, p.2)
    invFun := fun p => (p.1 + k, p.2)
    left_inv := fun p => by simp
    right_inv := fun p => by simp }
  apply count_equiv r c _ e
  intro p
  simp only [centers, mem_ofPred_eq, e, Equiv.coe_fn_mk, Int.cast_sub]
  rw [show (p.1 : ℝ) - k - (c.1 - k) = p.1 - c.1 by ring]

theorem count_reflect (r : ℝ) (c : ℝ × ℝ) :
    count r c = count r (-c.1, c.2) := by
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) := {
    toFun := fun p => (-p.1, p.2)
    invFun := fun p => (-p.1, p.2)
    left_inv := fun p => by simp
    right_inv := fun p => by simp }
  apply count_equiv r c _ e
  intro p
  simp only [centers, mem_ofPred_eq, e, Equiv.coe_fn_mk, Int.cast_neg]
  rw [show -(p.1 : ℝ) - -c.1 = -((p.1 : ℝ) - c.1) by ring, neg_sq]

theorem count_swap (r : ℝ) (c : ℝ × ℝ) : count r c = count r c.swap := by
  apply count_equiv r c _ (Equiv.prodComm _ _)
  intro p
  simp [centers, add_comm]

private theorem normalizeFirst (r : ℝ) (c : ℝ × ℝ) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1/2 ∧ count r c = count r (x, c.2) := by
  let k := ⌊c.1 + 1/2⌋
  let x := c.1 - k
  have hlo : -(1/2) ≤ x := by
    have h := Int.floor_le (c.1 + 1/2)
    change (k : ℝ) ≤ c.1 + (1 : ℝ)/2 at h
    change -((1 : ℝ)/2) ≤ c.1 - (k : ℝ)
    linarith only [h]
  have hhi : x ≤ 1/2 := by
    have h := Int.lt_floor_add_one (c.1 + 1/2)
    change c.1 + (1 : ℝ)/2 < (k : ℝ) + 1 at h
    change c.1 - (k : ℝ) ≤ (1 : ℝ)/2
    linarith only [h]
  have h := count_translate r c k
  by_cases hx : 0 ≤ x
  · exact ⟨x, hx, hhi, h⟩
  · exact ⟨-x, by linarith, by linarith, h.trans (count_reflect r _)⟩

/-- Each real center has the same count as a center in the fundamental triangle. -/
theorem normalize_center (r : ℝ) (c : ℝ × ℝ) :
    ∃ x y : ℝ, 0 ≤ x ∧ x ≤ y ∧ y ≤ 1/2 ∧ count r c = count r (x, y) := by
  obtain ⟨x,hx,hX,he⟩ := normalizeFirst r c
  obtain ⟨y,hy,hY,hf⟩ := normalizeFirst r (c.2, x)
  have hg := he.trans ((count_swap r (x,c.2)).trans hf)
  by_cases h : x ≤ y
  · exact ⟨x,y,hx,h,hY,hg.trans (count_swap r _)⟩
  · exact ⟨y,x,hy,le_of_not_ge h,hX,hg⟩

def axisWindow (n : ℕ) : Finset ℤ :=
  (Finset.range (2*(n/2)+2)).map ⟨fun i : ℕ => (i : ℤ) - ((n/2 : ℕ) : ℤ),
    fun i j h => by
      change (i : ℤ) - ((n/2 : ℕ) : ℤ) = (j : ℤ) - ((n/2 : ℕ) : ℤ) at h
      omega⟩

theorem mem_axisWindow (n : ℕ) (p : ℤ) :
    p ∈ axisWindow n ↔ -((n/2 : ℕ) : ℤ) ≤ p ∧ p ≤ ((n/2 : ℕ) : ℤ) + 1 := by
  simp only [axisWindow, Finset.mem_map, Finset.mem_range]
  let m : ℤ := ((n/2 : ℕ) : ℤ)
  constructor
  · rintro ⟨i,hi,rfl⟩
    change -m ≤ (i : ℤ) - m ∧ (i : ℤ) - m ≤ m + 1
    dsimp [m]
    omega
  · intro h
    refine ⟨(p + m).toNat, ?_, ?_⟩
    · dsimp [m]
      omega
    · change ((p + m).toNat : ℤ) - m = p
      dsimp [m]
      omega

def window (n : ℕ) : Finset (ℤ × ℤ) :=
  (axisWindow n).product (axisWindow n)

theorem covered_in_window (n : ℕ) (c : ℝ × ℝ)
    (hx : 0 ≤ c.1) (hxy : c.1 ≤ c.2) (hy : c.2 ≤ 1/2) :
    covered ((n : ℝ) / 2) c ⊆ (window n : Set (ℤ × ℤ)) := by
  let m : ℕ := n / 2
  have hnm : n ≤ 2*m+1 := by dsimp [m]; omega
  have hr : (n : ℝ)/2 ≤ (m : ℝ) + 1/2 := by
    have h : (n : ℝ) ≤ 2*(m : ℝ)+1 := by exact_mod_cast hnm
    linarith
  have coord (a : ℤ) (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x ≤ 1/2)
      (hd : ((a : ℝ) - x)^2 ≤ ((n : ℝ)/2)^2) :
      a ∈ axisWindow n := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h : |(a : ℝ) - x| ≤ (n : ℝ)/2 := by
      simpa only [abs_of_nonneg (div_nonneg hn (by norm_num : (0 : ℝ) ≤ 2))] using sq_le_sq.mp hd
    rw [abs_le] at h
    have hlo : (-(m : ℝ) - 1) < a := by linarith [h.1]
    have hhi : (a : ℝ) ≤ m + 1 := by linarith [h.2]
    have hlo' : -(m : ℤ) - 1 < a := by exact_mod_cast hlo
    have hhi' : a ≤ (m : ℤ) + 1 := by exact_mod_cast hhi
    apply (mem_axisWindow n a).mpr
    exact ⟨by omega, hhi'⟩
  intro p hp
  change ((p.1 : ℝ)-c.1)^2 + ((p.2 : ℝ)-c.2)^2 ≤ ((n : ℝ)/2)^2 at hp
  exact Finset.mem_product.mpr
    ⟨coord p.1 c.1 hx (hxy.trans hy) (by linarith [sq_nonneg ((p.2 : ℝ)-c.2)]),
      coord p.2 c.2 (hx.trans hxy) hy (by linarith [sq_nonneg ((p.1 : ℝ)-c.1)])⟩

open scoped Classical in
theorem count_eq_window_filter (n : ℕ) (c : ℝ × ℝ)
    (hx : 0 ≤ c.1) (hxy : c.1 ≤ c.2) (hy : c.2 ≤ 1/2) :
    count ((n : ℝ) / 2) c =
      ((window n).filter (fun p => c ∈ centers p ((n : ℝ) / 2))).card := by
  rw [← Set.ncard_coe_finset]
  unfold count
  congr 1
  ext p
  simp only [Finset.mem_coe, Finset.mem_filter]
  exact ⟨fun hp => ⟨covered_in_window n c hx hxy hy hp, hp⟩, And.right⟩

noncomputable def rationalCenter (q : ℕ) (u : ℤ × ℤ) : ℝ × ℝ :=
  (u.1 / (q : ℝ), u.2 / (q : ℝ))

def scaledCovered (n q : ℕ) (u p : ℤ × ℤ) : Prop :=
  (2*((q : ℤ)*p.1 - u.1))^2 + (2*((q : ℤ)*p.2 - u.2))^2 ≤
    ((n : ℤ)*q)^2

instance (n q : ℕ) (u p : ℤ × ℤ) : Decidable (scaledCovered n q u p) :=
  by unfold scaledCovered; infer_instance

/-- The arithmetic test for a rational center uses only integer comparisons. -/
theorem scaledCovered_iff (n q : ℕ) (hq : 0 < q) (u p : ℤ × ℤ) :
    scaledCovered n q u p ↔ rationalCenter q u ∈ centers p ((n : ℝ)/2) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have he :
      ((p.1 : ℝ) - u.1 / (q : ℝ))^2 + ((p.2 : ℝ) - u.2 / (q : ℝ))^2 =
        (((q : ℝ)*p.1 - u.1)^2 + ((q : ℝ)*p.2 - u.2)^2) / (q : ℝ)^2 := by
    field_simp
  unfold scaledCovered
  rw [← Int.cast_le (R := ℝ)]
  push_cast
  change _ ≤ _ ↔ ((p.1 : ℝ) - u.1 / (q : ℝ))^2 +
    ((p.2 : ℝ) - u.2 / (q : ℝ))^2 ≤ ((n : ℝ)/2)^2
  rw [he, div_le_iff₀ (sq_pos_of_pos hqr)]
  constructor <;> intro h <;> nlinarith only [h]

/-- Covered endpoints of a lattice row certify every intermediate lattice point. -/
theorem row_between (n q : ℕ) (u : ℤ × ℤ) (x lo y hi : ℤ)
    (hl : lo ≤ y) (hh : y ≤ hi)
    (hlo : scaledCovered n q u (x,lo)) (hhi : scaledCovered n q u (x,hi)) :
    scaledCovered n q u (x,y) := by
  let z (t : ℤ) := 2*((q : ℤ)*t-u.2)
  have hlo' : z lo ≤ z y := by
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg q)) _) (by decide)
  have hhi' : z y ≤ z hi := by
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg q)) _) (by decide)
  change (2*((q : ℤ)*x-u.1))^2 + (z y)^2 ≤ ((n : ℤ)*q)^2
  change (2*((q : ℤ)*x-u.1))^2 + (z lo)^2 ≤ ((n : ℤ)*q)^2 at hlo
  change (2*((q : ℤ)*x-u.1))^2 + (z hi)^2 ≤ ((n : ℤ)*q)^2 at hhi
  by_cases h : 0 ≤ z y
  · have hs : (z y)^2 ≤ (z hi)^2 := (sq_le_sq₀ h (h.trans hhi')).mpr hhi'
    exact (add_le_add le_rfl hs).trans hhi
  · have h' : z y ≤ 0 := (lt_of_not_ge h).le
    have hs : (z y)^2 ≤ (z lo)^2 := by
      rw [← neg_sq (z y), ← neg_sq (z lo)]
      exact (sq_le_sq₀ (neg_nonneg.mpr h') (neg_nonneg.mpr (hlo'.trans h'))).mpr
        (neg_le_neg hlo')
    exact (add_le_add le_rfl hs).trans hlo

theorem count_rational (n q : ℕ) (hq : 0 < q) (u : ℤ × ℤ)
    (hx : 0 ≤ (rationalCenter q u).1)
    (hxy : (rationalCenter q u).1 ≤ (rationalCenter q u).2)
    (hy : (rationalCenter q u).2 ≤ 1/2) :
    count ((n : ℝ)/2) (rationalCenter q u) =
      ((window n).filter (scaledCovered n q u)).card := by
  classical
  rw [count_eq_window_filter n _ hx hxy hy]
  congr 1
  apply Finset.filter_congr
  intro p _
  exact (scaledCovered_iff n q hq u p).symm

def vertexPoints (n q : ℕ) (vertices : List (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (window n).filter (fun p => vertices.all (fun u => decide (scaledCovered n q u p)))

theorem vertexPoints_le_count (n q : ℕ) (hq : 0 < q) (vertices : List (ℤ × ℤ)) (c : ℝ × ℝ)
    (hx : 0 ≤ c.1) (hxy : c.1 ≤ c.2) (hy : c.2 ≤ 1/2)
    (hc : c ∈ convexHull ℝ (rationalCenter q '' {u | u ∈ vertices})) :
    (vertexPoints n q vertices).card ≤ count ((n : ℝ)/2) c := by
  classical
  rw [count_eq_window_filter n c hx hxy hy]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hpw, hpc⟩ := Finset.mem_filter.mp hp
  apply Finset.mem_filter.mpr
  refine ⟨hpw, covers_cell ?_ hc⟩
  rintro _ ⟨u,hu,rfl⟩
  have he : decide (scaledCovered n q u p) = true := List.all_eq_true.mp hpc u hu
  exact (scaledCovered_iff n q hq u p).mp (of_decide_eq_true he)

def upperCases : List (ℕ × (ℤ × ℤ) × ℕ) :=
  [(21, (489, 496), 332), (22, (0, 1), 374), (23, (225, 500), 408), (24, (0, 1), 438),
   (25, (248, 498), 484), (26, (0, 1), 522), (27, (491, 497), 560), (28, (0, 125), 608),
   (29, (492, 492), 648), (30, (0, 484), 698), (31, (492, 499), 740), (32, (0, 1), 794),
   (33, (125, 500), 846), (34, (0, 1), 894), (35, (493, 495), 952), (36, (0, 1), 1006),
   (37, (494, 497), 1060), (38, (0, 83), 1124), (39, (443, 495), 1184), (40, (0, 365), 1248)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem upperCases_checked :
    upperCases.all (fun (n, u, target) =>
      decide (((window n).filter (scaledCovered n 1000 u)).card = target)) = true := by
  decide +kernel

private theorem upperCoords_checked :
    upperCases.all (fun (_, u, _) => decide (0 ≤ u.1 ∧ u.1 ≤ u.2 ∧ u.2 ≤ 500)) = true := by
  decide +kernel

theorem upper_witness (n : ℕ) (u : ℤ × ℤ) (target : ℕ)
    (h : (n,u,target) ∈ upperCases) :
    count ((n : ℝ)/2) (rationalCenter 1000 u) = target := by
  have hb : 0 ≤ u.1 ∧ u.1 ≤ u.2 ∧ u.2 ≤ 500 :=
    of_decide_eq_true (List.all_eq_true.mp upperCoords_checked (n,u,target) h)
  have he : ((window n).filter (scaledCovered n 1000 u)).card = target :=
    of_decide_eq_true (List.all_eq_true.mp upperCases_checked (n,u,target) h)
  rw [count_rational n 1000 (by decide) u, he]
  · have hh : (0 : ℝ) ≤ u.1 := by exact_mod_cast hb.1
    exact div_nonneg hh (by norm_num)
  · have hh : (u.1 : ℝ) ≤ u.2 := by exact_mod_cast hb.2.1
    exact div_le_div_of_nonneg_right hh (by norm_num)
  · have hh : (u.2 : ℝ) ≤ 500 := by exact_mod_cast hb.2.2
    change (u.2 : ℝ)/1000 ≤ 1/2
    linarith

open scoped BigOperators in
private theorem triangleCombination (p q r : ℝ × ℝ) (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c = 1) :
    a • p + b • q + c • r ∈ convexHull ℝ ({p,q,r} : Set (ℝ × ℝ)) := by
  let w : Fin 3 → ℝ := ![a,b,c]
  let z : Fin 3 → ℝ × ℝ := ![p,q,r]
  have h := (convex_convexHull ℝ ({p,q,r} : Set (ℝ × ℝ))).sum_mem
    (t := Finset.univ) (w := w) (z := z)
    (fun i _ => by fin_cases i <;> assumption)
    (by simpa [w,Fin.sum_univ_succ,add_assoc] using hs)
    (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp [z]))
  simpa [w,z,Fin.sum_univ_succ,add_assoc] using h

/-- A triangle with one base point and two endpoints at the same height. -/
theorem mem_triangle (x y a b h : ℝ) (c : ℝ × ℝ)
    (hh : 0 < h) (hab : a < b) (hy1 : c.2 ≤ y+h)
    (ha : a*((c.2-y)/h) ≤ c.1-x) (hb : c.1-x ≤ b*((c.2-y)/h)) :
    c ∈ convexHull ℝ ({(x,y),(x+a,y+h),(x+b,y+h)} : Set (ℝ × ℝ)) := by
  let u := (c.2-y)/h
  let v := (c.1-x-a*u)/(b-a)
  have hu : u ≤ 1 := (div_le_iff₀ hh).mpr (by linarith)
  have hv : 0 ≤ v := div_nonneg (by linarith only [ha]) (sub_nonneg.mpr hab.le)
  have hvu : v ≤ u := (div_le_iff₀ (sub_pos.mpr hab)).mpr (by
    change c.1-x-a*u ≤ u*(b-a)
    nlinarith only [hb])
  have hm := triangleCombination (x,y) (x+a,y+h) (x+b,y+h)
    (1-u) (u-v) v (by linarith) (by linarith) hv (by ring)
  have he : (1-u) • (x,y) + (u-v) • (x+a,y+h) + v • (x+b,y+h) = c := by
    have hu' : u*h = c.2-y := div_mul_cancel₀ _ hh.ne'
    have hv' : v*(b-a) = c.1-x-a*u := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
    apply Prod.ext
    · change (1-u)*x+(u-v)*(x+a)+v*(x+b) = c.1
      linear_combination hv'
    · change (1-u)*y+(u-v)*(y+h)+v*(y+h) = c.2
      linear_combination hu'
  rwa [he] at hm

theorem mem_rectangle (x y X Y : ℝ) (c : ℝ × ℝ)
    (hx : x ≤ c.1) (hX : c.1 ≤ X) (hy : y ≤ c.2) (hY : c.2 ≤ Y) :
    c ∈ convexHull ℝ ({(x,y),(x,Y),(X,y),(X,Y)} : Set (ℝ × ℝ)) := by
  have he : ({x,X} : Set ℝ) ×ˢ ({y,Y} : Set ℝ) = {(x,y),(x,Y),(X,y),(X,Y)} := by
    ext ⟨a,b⟩
    simp only [mem_prod,mem_insert_iff,mem_singleton_iff,Prod.mk.injEq]
    tauto
  rw [← he,convexHull_prod,convexHull_pair,convexHull_pair,
    segment_eq_Icc (hx.trans hX),segment_eq_Icc (hy.trans hY)]
  exact ⟨⟨hx,hX⟩,⟨hy,hY⟩⟩

def scale : ℕ := 65536

noncomputable def axis (x : ℕ) : ℝ := x / (scale : ℝ)

theorem axis_add (x y : ℕ) : axis (x+y) = axis x + axis y := by
  simp [axis,add_div]

theorem axis_mono : Monotone axis := by
  intro x y h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

def cellVertices (x y w : ℕ) : List (ℤ × ℤ) :=
  if x = y then [(x,y),(x,y+w),(x+w,y+w)]
  else [(x,y),(x,y+w),(x+w,y),(x+w,y+w)]

def nearLeft : List (ℤ × ℤ) := [(0,0),(0,512),(128,512)]
def nearRight : List (ℤ × ℤ) := [(0,0),(128,512),(512,512)]

private theorem image_list {α β : Type*} (f : α → β) (l : List α) :
    f '' {u | u ∈ l} = {v | v ∈ l.map f} := by
  ext v
  simp [List.mem_map]

private theorem listSet_cons {α : Type*} (a : α) (l : List α) :
    {v | v ∈ a :: l} = insert a {v | v ∈ l} := by
  ext v
  simp

private theorem listSet_nil {α : Type*} : {v : α | v ∈ ([] : List α)} = ∅ := by
  simp

theorem in_cell_hull (x y w : ℕ) (hw : 0 < w) (c : ℝ × ℝ)
    (hx : axis x ≤ c.1) (hX : c.1 ≤ axis (x+w))
    (hy : axis y ≤ c.2) (hY : c.2 ≤ axis (y+w)) (hxy : c.1 ≤ c.2) :
    c ∈ convexHull ℝ (rationalCenter scale '' {u | u ∈ cellVertices x y w}) := by
  by_cases he : x = y
  · subst y
    have hh : 0 < axis w := by unfold axis scale; positivity
    have hm := mem_triangle (axis x) (axis x) 0 (axis w) (axis w) c hh hh
      (by simpa only [axis_add] using hY)
      (by simpa using sub_nonneg.mpr hx)
      (by rw [mul_div_cancel₀ _ hh.ne']; linarith)
    rw [cellVertices, if_pos rfl, image_list]
    simp only [List.map_cons,List.map_nil,listSet_cons,listSet_nil]
    simpa [rationalCenter,axis,add_div] using hm
  · have hm := mem_rectangle (axis x) (axis y) (axis (x+w)) (axis (y+w)) c hx hX hy hY
    rw [cellVertices, if_neg he, image_list]
    simp only [List.map_cons,List.map_nil,listSet_cons,listSet_nil]
    simpa [rationalCenter,axis] using hm

theorem in_near_hull (c : ℝ × ℝ) (hx : 0 ≤ c.1) (hxy : c.1 ≤ c.2)
    (hy : c.2 ≤ axis 512) :
    c ∈ convexHull ℝ (rationalCenter scale '' {u | u ∈ nearLeft}) ∨
    c ∈ convexHull ℝ (rationalCenter scale '' {u | u ∈ nearRight}) := by
  have ht : c.2 ≤ (1 : ℝ)/128 := by norm_num [axis,scale] at hy ⊢; exact hy
  by_cases h : c.1 ≤ c.2/4
  · left
    have hm := mem_triangle 0 0 0 (1/512) (1/128) c (by norm_num) (by norm_num)
      (by simpa using ht) (by simpa using hx) (by norm_num; linarith)
    rw [nearLeft, image_list]
    simp only [List.map_cons,List.map_nil,listSet_cons,listSet_nil]
    norm_num [rationalCenter,scale] at hm ⊢
    exact hm
  · right
    have hm := mem_triangle 0 0 (1/512) (1/128) (1/128) c (by norm_num) (by norm_num)
      (by simpa using ht) (by norm_num; linarith) (by norm_num; linarith)
    rw [nearRight, image_list]
    simp only [List.map_cons,List.map_nil,listSet_cons,listSet_nil]
    norm_num [rationalCenter,scale] at hm ⊢
    exact hm

/-- Find a candidate vertical interval using the integer square root of the remaining radius. -/
def verticalInterval (n q : ℕ) (x : ℤ) (u : ℤ × ℤ) : ℤ × ℤ :=
  let rem := ((n : ℤ)*q/2)^2 - ((q : ℤ)*x-u.1)^2
  if rem < 0 then (1,0) else
    let reach := Int.sqrt rem
    (-((reach-u.2)/q), (u.2+reach)/q)

private def proposedRow (n q : ℕ) (vertices : List (ℤ × ℤ)) (x : ℤ) : ℤ × ℤ :=
  let m : ℤ := (n/2 : ℕ)
  let bounds := vertices.foldl (fun (lo,hi) u =>
    let (a,b) := verticalInterval n q x u
    (max lo a, min hi b)) (-m, m+1)
  (max (-m) bounds.1, min (m+1) bounds.2)

private def rowEndpointsOK (n q : ℕ) (vertices : List (ℤ × ℤ)) (x : ℤ) : Bool :=
  let bounds := proposedRow n q vertices x
  vertices.all (fun u =>
    decide (scaledCovered n q u (x,bounds.1)) && decide (scaledCovered n q u (x,bounds.2)))

/-- The square-root search only proposes an interval. The checker verifies both endpoints. -/
def checkedRow (n q : ℕ) (vertices : List (ℤ × ℤ)) (x : ℤ) : ℤ × ℤ :=
  if rowEndpointsOK n q vertices x = true then proposedRow n q vertices x else (1,0)

private noncomputable def pointsInRow (n q : ℕ) (vertices : List (ℤ × ℤ)) (x : ℤ) :
    Finset (ℤ × ℤ) :=
  let (lo,hi) := checkedRow n q vertices x
  ({x} : Finset ℤ).product (Finset.Icc lo hi)

open scoped BigOperators in
def rowTotal (n q : ℕ) (vertices : List (ℤ × ℤ)) : ℕ :=
  ∑ x ∈ axisWindow n,
    let (lo,hi) := checkedRow n q vertices x
    (hi+1-lo).toNat

private theorem row_subset (n q : ℕ) (vertices : List (ℤ × ℤ)) (x : ℤ)
    (hx : x ∈ axisWindow n) :
    pointsInRow n q vertices x ⊆ vertexPoints n q vertices := by
  intro p hp
  rcases p with ⟨a,y⟩
  rw [pointsInRow] at hp
  have ha := Finset.mem_product.mp hp
  have he : a = x := Finset.mem_singleton.mp ha.1
  subst a
  have hb : (checkedRow n q vertices x).1 ≤ y ∧
      y ≤ (checkedRow n q vertices x).2 := Finset.mem_Icc.mp ha.2
  by_cases h : rowEndpointsOK n q vertices x = true
  · have hb' : (proposedRow n q vertices x).1 ≤ y ∧
        y ≤ (proposedRow n q vertices x).2 := by simpa only [checkedRow, if_pos h] using hb
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨hx, (mem_axisWindow n y).mpr ?_⟩, ?_⟩
    · exact ⟨(le_max_left _ _).trans hb'.1, hb'.2.trans (min_le_left _ _)⟩
    · apply List.all_eq_true.mpr
      intro u hu
      unfold rowEndpointsOK at h
      have hh := List.all_eq_true.mp h u hu
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
      exact decide_eq_true (row_between n q u x _ y _ hb'.1 hb'.2 hh.1 hh.2)
  · have hh : (1 : ℤ) ≤ y ∧ y ≤ 0 := by
      simpa only [checkedRow, if_neg h] using hb
    omega

theorem rowTotal_le_vertexPoints (n q : ℕ) (vertices : List (ℤ × ℤ)) :
    rowTotal n q vertices ≤ (vertexPoints n q vertices).card := by
  classical
  have hd : ((axisWindow n : Finset ℤ) : Set ℤ).PairwiseDisjoint (pointsInRow n q vertices) := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hp' : p.1 = x := Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
    have hq' : p.1 = y := Finset.mem_singleton.mp (Finset.mem_product.mp hq).1
    exact hxy (hp'.symm.trans hq')
  have hs : (axisWindow n).biUnion (pointsInRow n q vertices) ⊆ vertexPoints n q vertices := by
    intro p hp
    obtain ⟨x,hx,hp'⟩ := Finset.mem_biUnion.mp hp
    exact row_subset n q vertices x hx hp'
  have hc := Finset.card_le_card hs
  rw [Finset.card_biUnion hd] at hc
  simpa [pointsInRow, rowTotal, Finset.card_product, Int.card_Icc] using hc

def nearGood (n target : ℕ) : Bool :=
  decide (target ≤ rowTotal n scale nearLeft) &&
  decide (target ≤ rowTotal n scale nearRight)

def acceptCell (n target : ℕ) (near : Bool) (x y w : ℕ) : Bool :=
  (decide (y < x) || (decide (y+w ≤ 512) && near)) ||
    decide (target ≤ rowTotal n scale (cellVertices x y w))

def children (x y w : ℕ) : List (ℕ × ℕ) :=
  [(x,y), (x+w,y), (x,y+w), (x+w,y+w)]

def certify (n target : ℕ) (near : Bool) : ℕ → ℕ → ℕ → Bool
  | 0, x, y => acceptCell n target near x y 1
  | k+1, x, y =>
      acceptCell n target near x y (2^(k+1)) ||
        (children x y (2^k)).all (fun (a,b) => certify n target near k a b)

theorem accept_leaf {n target : ℕ} {near : Bool} {k x y : ℕ}
    (h : acceptCell n target near x y (2^k) = true) :
    certify n target near k x y = true := by
  cases k with
  | zero => exact h
  | succ k =>
    rw [certify,Bool.or_eq_true]
    exact Or.inl h

theorem accept_children {n target : ℕ} {near : Bool} {k x y : ℕ}
    (h00 : certify n target near k x y = true)
    (h10 : certify n target near k (x+2^k) y = true)
    (h01 : certify n target near k x (y+2^k) = true)
    (h11 : certify n target near k (x+2^k) (y+2^k) = true) :
    certify n target near (k+1) x y = true := by
  rw [certify,Bool.or_eq_true]
  exact Or.inr (by simp [children,h00,h10,h01,h11])

private theorem acceptCell_sound (n target : ℕ) (x y w : ℕ) (hw : 0 < w) (c : ℝ × ℝ)
    (horder : x ≤ y) (hx : axis x ≤ c.1) (hX : c.1 ≤ axis (x+w))
    (hy : axis y ≤ c.2) (hY : c.2 ≤ axis (y+w))
    (hx0 : 0 ≤ c.1) (hxy : c.1 ≤ c.2) (hy0 : c.2 ≤ 1/2)
    (h : acceptCell n target (nearGood n target) x y w = true) :
    target ≤ count ((n : ℝ)/2) c := by
  simp only [acceptCell, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (hlt | ⟨hs,hn⟩) | hb
  · omega
  · have hg := in_near_hull c hx0 hxy (hY.trans (axis_mono hs))
    simp only [nearGood, Bool.and_eq_true, decide_eq_true_eq] at hn
    rcases hg with hL | hR
    · exact hn.1.trans ((rowTotal_le_vertexPoints _ _ _).trans (vertexPoints_le_count n scale (by decide) _ c hx0 hxy hy0 hL))
    · exact hn.2.trans ((rowTotal_le_vertexPoints _ _ _).trans (vertexPoints_le_count n scale (by decide) _ c hx0 hxy hy0 hR))
  · exact hb.trans ((rowTotal_le_vertexPoints _ _ _).trans (vertexPoints_le_count n scale (by decide) _ c hx0 hxy hy0
      (in_cell_hull x y w hw c hx hX hy hY hxy)))

theorem certify_sound (n target k x y : ℕ) (c : ℝ × ℝ)
    (hgap : x = y ∨ x+2^k ≤ y)
    (hx : axis x ≤ c.1) (hX : c.1 ≤ axis (x+2^k))
    (hy : axis y ≤ c.2) (hY : c.2 ≤ axis (y+2^k))
    (hx0 : 0 ≤ c.1) (hxy : c.1 ≤ c.2) (hy0 : c.2 ≤ 1/2)
    (h : certify n target (nearGood n target) k x y = true) :
    target ≤ count ((n : ℝ)/2) c := by
  induction k generalizing x y with
  | zero =>
    exact acceptCell_sound n target x y 1 (by decide) c (by omega) hx hX hy hY hx0 hxy hy0 h
  | succ k ih =>
    have hwSucc : 0 < (2 : ℕ)^(k+1) := by positivity
    have horder : x ≤ y := hgap.elim le_of_eq (fun h => le_trans (Nat.le_add_right _ _) h)
    rw [certify, Bool.or_eq_true] at h
    rcases h with ha | hs
    · exact acceptCell_sound n target x y (2^(k+1)) hwSucc c horder
        hx hX hy hY hx0 hxy hy0 ha
    · let w := 2^k
      have hw : 0 < w := by dsimp [w]; positivity
      let X := if c.1 ≤ axis (x+w) then x else x+w
      let Y := if c.2 ≤ axis (y+w) then y else y+w
      have twice : 2^(k+1) = w+w := by simp [w,pow_succ,Nat.mul_two]
      have halves (s : ℕ) (t : ℝ) (hl : axis s ≤ t) (hu : t ≤ axis (s+2^(k+1))) :
          let a := if t ≤ axis (s+w) then s else s+w
          axis a ≤ t ∧ t ≤ axis (a+w) := by
        dsimp
        rw [twice, ← add_assoc] at hu
        split_ifs with h
        · exact ⟨hl, h⟩
        · exact ⟨le_of_not_ge h, hu⟩
      have hg : X = Y ∨ X+w ≤ Y := by
        rcases hgap with rfl | hg
        · by_cases h₁ : c.1 ≤ axis (x+w)
          · by_cases h₂ : c.2 ≤ axis (x+w)
            · simp [X,Y,h₁,h₂]
            · simp [X,Y,h₁,h₂]
          · have h₂ : ¬ c.2 ≤ axis (x+w) := fun h₂ => h₁ (hxy.trans h₂)
            simp [X,Y,h₁,h₂]
        · rw [twice, ← add_assoc] at hg
          by_cases h₁ : c.1 ≤ axis (x+w) <;> by_cases h₂ : c.2 ≤ axis (y+w) <;>
            simp only [X,Y,h₁,h₂,if_true,if_false] <;> omega
      have hm : (X,Y) ∈ children x y w := by
        by_cases h₁ : c.1 ≤ axis (x+w) <;> by_cases h₂ : c.2 ≤ axis (y+w) <;>
          simp [X,Y,h₁,h₂,children]
      have hnext := List.all_eq_true.mp hs (X,Y) hm
      exact ih X Y hg (halves x c.1 hx hX).1 (halves x c.1 hx hX).2
        (halves y c.2 hy hY).1 (halves y c.2 hy hY).2 hnext

theorem lower_of_checked (n target : ℕ)
    (h : certify n target (nearGood n target) 15 0 0 = true) (c : ℝ × ℝ) :
    target ≤ count ((n : ℝ)/2) c := by
  obtain ⟨x,y,hx,hxy,hy,he⟩ := normalize_center ((n : ℝ)/2) c
  rw [he]
  have hz : axis 0 = 0 := by simp [axis]
  have hhalf : axis (0+2^15) = 1/2 := by norm_num [axis,scale]
  apply certify_sound n target 15 0 0 (x,y) (Or.inl rfl)
  · simpa only [hz] using hx
  · simpa only [hhalf] using hxy.trans hy
  · simpa only [hz] using hx.trans hxy
  · simpa only [hhalf] using hy
  · exact hx
  · exact hxy
  · exact hy
  · exact h

theorem minimum_of_checked (n target : ℕ)
    (h : certify n target (nearGood n target) 15 0 0 = true)
    (hc : ∃ c, count ((n : ℝ)/2) c = target) :
    sInf (range (count ((n : ℝ)/2))) = target := by
  refine le_antisymm (csInf_le' hc) ?_
  apply le_csInf (range_nonempty _)
  rintro _ ⟨c,rfl⟩
  exact lower_of_checked n target h c

end A123689
