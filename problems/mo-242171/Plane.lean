import Pappus

/-! Plane and diameter as in OMA.S_mo_242171. The squared distance
calculation follows cartesian_square in the upstream R1 reduction. -/
noncomputable section
namespace Pappus
open Finset
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def DiamLeOne (S : Set Plane) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1

def pt (p : Pt) : Plane := !₂[(p.1 : ℝ)/10^14, (p.2 : ℝ)/10^14]

lemma metric (p q : Pt) : dist (pt p) (pt q)^2 * 10^28 = (ds p q : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, pt, ds]
  ring

lemma small {p q : Pt} (h : ds p q < unitSq) : dist (pt p) (pt q) ≤ 1 := by
  have h' : (ds p q : ℝ) < 10^28 := by unfold unitSq at h; exact_mod_cast h
  nlinarith [metric p q, dist_nonneg (x := pt p) (y := pt q)]

lemma large {p q : Pt} (h : unitSq < ds p q) : 1 < dist (pt p) (pt q) := by
  have h' : (10:ℝ)^28 < ds p q := by unfold unitSq at h; exact_mod_cast h
  nlinarith [metric p q, dist_nonneg (x := pt p) (y := pt q)]

lemma apart {p q : Pt} (h : 0 < ds p q) : pt p ≠ pt q := by
  have h' : (0:ℝ) < ds p q := by exact_mod_cast h
  intro e
  have := metric p q
  rw [e, dist_self] at this
  norm_num at this
  linarith

def X := pt ∘ A
def Y := pt ∘ B
def U := pt ∘ C
def V := pt ∘ E

lemma classify (i : I) (j : J) :
    (dist (X i) (Y j) ≤ 1 ↔ near i j = true) ∧
    (1 < dist (U i) (V j) ↔ near i j = true) := by
  have t := (cross i j).2.2
  split at t
  · rename_i h
    exact ⟨iff_of_true (small t.1) h, iff_of_true (large t.2) h⟩
  · rename_i h
    exact ⟨iff_of_false (not_le_of_gt (large t.1)) h, iff_of_false (not_lt_of_ge (small t.2)) h⟩

lemma injX : Function.Injective X := by
  intro i j e
  exact by_contra fun h => apart (rows i j h).1 e

lemma injY : Function.Injective Y := by
  intro i j e
  exact by_contra fun h => apart (cols i j h).1 e

open Classical in
def leftSet := univ.image X
open Classical in
def rightSet := univ.image Y

lemma left {x : Plane} : x ∈ leftSet ↔ ∃ i, X i = x := by simp [leftSet]
lemma right {y : Plane} : y ∈ rightSet ↔ ∃ j, Y j = y := by simp [rightSet]

lemma disj : Disjoint leftSet rightSet := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,rfl⟩ := left.mp hx
  obtain ⟨j,h⟩ := right.mp hy
  exact apart (cross i j).1 h.symm

theorem noLine : ¬ ∃ u a v b : Plane → ℝ, ∀ i ∈ leftSet, ∀ j ∈ rightSet,
    (dist i j ≤ 1 → 0 < a i + b j + u i*v j) ∧
    (1 < dist i j → a i + b j + u i*v j < 0) := by
  rintro ⟨u,a,v,b,h⟩
  apply noScores (u ∘ X) (a ∘ X) (v ∘ Y) (b ∘ Y)
  intro i j
  have t := h (X i) (left.mpr ⟨i,rfl⟩) (Y j) (right.mpr ⟨j,rfl⟩)
  exact ⟨fun e => t.1 ((classify i j).1.mpr e), fun e =>
    t.2 (lt_of_not_ge fun g => Bool.false_ne_true (e.symm.trans ((classify i j).1.mp g)))⟩

theorem input : Disjoint leftSet rightSet ∧ DiamLeOne (leftSet : Set Plane) ∧
    DiamLeOne (rightSet : Set Plane) ∧ leftSet.card = 9 ∧ rightSet.card = 46 := by
  refine ⟨disj, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨i,rfl⟩ := left.mp hx
    obtain ⟨j,rfl⟩ := left.mp hy
    by_cases h : i = j
    · simp [h]
    exact small (rows i j h).2.1
  · intro x hx y hy
    obtain ⟨i,rfl⟩ := right.mp hx
    obtain ⟨j,rfl⟩ := right.mp hy
    by_cases h : i = j
    · simp [h]
    exact small (cols i j h).2.1
  · rw [leftSet, card_image_of_injective _ injX, card_univ, Fintype.card_fin]
  · rw [rightSet, card_image_of_injective _ injY, card_univ, Fintype.card_fin]

set_option maxHeartbeats 3200000 in
lemma different : (∀ i k : I, (∀ j, near i j = near k j) → i = k) ∧
    (∀ j l : J, (∀ i, near i j = near i l) → j = l) ∧
    (∀ l : J, ∃ i, near i 10 = near i l) := by decide

theorem reduced :
    (∀ j ∈ rightSet, ∀ t ∈ rightSet,
      (∀ i ∈ leftSet, dist i j ≤ 1 ↔ dist i t ≤ 1) → j=t) ∧
    (∀ i ∈ leftSet, ∀ t ∈ leftSet,
      (∀ j ∈ rightSet, dist j i ≤ 1 ↔ dist j t ≤ 1) → i=t) ∧
    ¬ (∀ j ∈ rightSet, ∃ t ∈ rightSet, ∀ i ∈ leftSet, dist i j ≤ 1 ↔ 1 < dist i t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy z hz h
    obtain ⟨j,rfl⟩ := right.mp hy
    obtain ⟨k,rfl⟩ := right.mp hz
    apply congrArg Y
    apply different.2.1
    intro i
    have e := h (X i) (left.mpr ⟨i,rfl⟩)
    rw [(classify i j).1, (classify i k).1] at e
    simpa using e
  · intro x hx z hz h
    obtain ⟨i,rfl⟩ := left.mp hx
    obtain ⟨k,rfl⟩ := left.mp hz
    apply congrArg X
    apply different.1
    intro j
    have e := h (Y j) (right.mpr ⟨j,rfl⟩)
    rw [dist_comm (Y j) (X i), dist_comm (Y j) (X k), (classify i j).1, (classify k j).1] at e
    simpa using e
  · intro h
    obtain ⟨z,hz,g⟩ := h (Y 10) (right.mpr ⟨10,rfl⟩)
    obtain ⟨j,rfl⟩ := right.mp hz
    obtain ⟨i,e⟩ := different.2.2 j
    have bad := g (X i) (left.mpr ⟨i,rfl⟩)
    rw [← not_le, (classify i 10).1, (classify i j).1, e] at bad
    exact iff_not_self bad

open Classical in
/-- The same target works for any submatrix, with arbitrary repeated
rows and columns. No diameter assumption on the source is needed. -/
theorem pattern (S T : Finset Plane) (hd : Disjoint S T)
    (r : Plane → I) (s : Plane → J)
    (labels : ∀ x ∈ S, ∀ y ∈ T, dist x y ≤ 1 ↔ near (r x) (s y) = true) :
    ∃ f : Plane → Plane, DiamLeOne (f '' (S : Set Plane)) ∧
    DiamLeOne (f '' (T : Set Plane)) ∧
    ∀ x ∈ S, ∀ y ∈ T, (dist x y ≤ 1 ↔ 1 < dist (f x) (f y)) := by
  let f := fun x => if x ∈ S then U (r x) else V (s x)
  have fx (x) (hx : x ∈ S) : f x = U (r x) := if_pos hx
  have fy (y) (hy : y ∈ T) : f y = V (s y) :=
    if_neg (fun h => disjoint_left.mp hd h hy)
  refine ⟨f, ?_, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [fx x hx, fx y hy]
    by_cases h : r x = r y
    · simp [h]
    exact small (rows _ _ h).2.2.2
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [fy x hx, fy y hy]
    by_cases h : s x = s y
    · simp [h]
    exact small (cols _ _ h).2.2.2
  · intro x hx y hy
    rw [fx x hx, fy y hy, (classify _ _).2, labels x hx y hy]

theorem transform : ∃ f : Plane → Plane, DiamLeOne (f '' (leftSet : Set Plane)) ∧
    DiamLeOne (f '' (rightSet : Set Plane)) ∧
    ∀ x ∈ leftSet, ∀ y ∈ rightSet, (dist x y ≤ 1 ↔ 1 < dist (f x) (f y)) := by
  apply pattern _ _ disj (Function.invFun X) (Function.invFun Y)
  intro x hx y hy
  obtain ⟨i,rfl⟩ := left.mp hx
  obtain ⟨j,rfl⟩ := right.mp hy
  rw [Function.leftInverse_invFun injX i, Function.leftInverse_invFun injY j]
  exact (classify i j).1

/-- All premises of MO 242171 R1.H2 and its conclusion hold simultaneously. -/
theorem meets : ∃ A B : Finset Plane, (Disjoint A B ∧ DiamLeOne (A:Set Plane) ∧ DiamLeOne (B:Set Plane)) ∧ 5≤A.card ∧
  A.card≤B.card ∧ B.card≤1+A.card+A.card.choose 2 ∧
  (∀ j ∈ B, ∀ t ∈ B, (∀ i ∈ A, dist i j ≤ 1 ↔ dist i t ≤ 1) → j=t) ∧
  (∀ j ∈ A, ∀ t ∈ A, (∀ i ∈ B, dist i j ≤ 1 ↔ dist i t ≤ 1) → j=t) ∧
  (¬ (∃ u a v b : Plane → ℝ, ∀ i ∈ A, ∀ j ∈ B,
    (dist i j ≤ 1 → 0 < a i + b j + u i*v j) ∧
    (1 < dist i j → a i + b j + u i*v j < 0))) ∧
  (¬(∀ j ∈ B, ∃ t ∈ B, ∀ i ∈ A, dist i j ≤ 1 ↔ 1 < dist i t)) ∧
  (∃ f : Plane → Plane, DiamLeOne (f '' (A : Set Plane)) ∧
    DiamLeOne (f '' (B : Set Plane)) ∧
    ∀ i ∈ A, ∀ j ∈ B, (dist i j ≤ 1 ↔ 1 < dist (f i) (f j))) := by
  obtain ⟨d,hA,hB,ca,cb⟩ := Pappus.input
  exact ⟨leftSet,rightSet,⟨d,hA,hB⟩,by rw [ca]; decide,by rw [ca,cb]; decide,
    by rw [ca,cb]; decide,Pappus.reduced.1,Pappus.reduced.2.1,Pappus.noLine,
    Pappus.reduced.2.2,Pappus.transform⟩
#print axioms meets

#print axioms pattern
#print axioms input
#print axioms reduced
#print axioms noLine
#print axioms transform
end Pappus
