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

end A123689
