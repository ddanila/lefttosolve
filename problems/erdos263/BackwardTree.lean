import BranchRelations

/-! Compactness and simultaneous character obstructions for backward branches. -/
namespace BackwardTree263
open Finset

section
variable {α : Type} (child : α → Bool → α) (expand : α → Prop)

def Path : ℕ → α → Prop
  | 0, _ => True
  | n+1, x => expand x ∧ ∃ c, Path n (child x c)

theorem truncate {x : α} {n m : ℕ} (le : m ≤ n) (p : Path child expand n x) :
    Path child expand m x := by
  induction n generalizing m x with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact p
  | succ n ih =>
    cases m with
    | zero => trivial
    | succ m =>
      rw [Path] at p ⊢
      obtain ⟨e,c,h⟩ := p
      exact ⟨e,c,ih (by omega) h⟩

def Live (x : α) := ∀ n, Path child expand n x

theorem extend {x : α} (p : Live child expand x) :
    expand x ∧ ∃ c, Live child expand (child x c) := by
  refine ⟨(by have t := p 1; rw [Path] at t; exact t.1),?_⟩
  by_contra! no
  obtain ⟨a,u⟩ := not_forall.mp (no false)
  obtain ⟨b,v⟩ := not_forall.mp (no true)
  have h := p (max a b+1)
  rw [Path] at h
  obtain ⟨_,c,t⟩ := h
  cases c
  · exact u (truncate child expand (le_max_left _ _) t)
  · exact v (truncate child expand (le_max_right _ _) t)

theorem infinitePath {x : α} (p : Live child expand x) :
    ∃ f : ℕ → α, f 0 = x ∧ ∀ n, expand (f n) ∧ ∃ c, f (n+1) = child (f n) c := by
  classical
  let V := {z : α // Live child expand z}
  let choose (v : V) := Classical.choose (extend child expand v.property).2
  let step (v : V) : V :=
    ⟨child v.val (choose v), Classical.choose_spec (extend child expand v.property).2⟩
  let f : ℕ → V := Nat.rec ⟨x,p⟩ (fun _ z => step z)
  exact ⟨fun n => (f n).val,rfl,fun n =>
    ⟨(extend child expand (f n).property).1,choose (f n),rfl⟩⟩
end

section
variable {K : Type} [Field K]

theorem backward (a b z t : K) (two : (2:K) ≠ 0) :
    z*(z+a) = b*t ↔ ∃ w, w^2 = a^2+4*b*t ∧ z = (w-a)/2 := by
  constructor
  · intro h
    exact ⟨2*z+a,BranchRelations263.edge b a z t h,by field_simp; ring⟩
  · rintro ⟨w,h,rfl⟩
    field_simp
    linear_combination h

theorem swap (u v : K) (e : u^2 = v^2) : u = v ∨ u = -v :=
  sq_eq_sq_iff_eq_or_eq_neg.mp e
end

theorem odd {ι : Type} (s : Finset ι) (χ : ι → ℤ)
    (flipped : ∀ i ∈ s, χ i = -1) (parity : Odd s.card)
    (relation : ∏ i ∈ s, χ i = 1) : False := by
  have t := prod_congr (rfl : s = s) flipped
  rw [prod_const,parity.neg_one_pow] at t
  rw [relation] at t
  norm_num at t

theorem common {ι π : Type} (places : Finset π) (labels : Finset ι)
    (allow : π → ι → Bool) (x : ι) (mem : x ∈ labels)
    (good : ∀ p ∈ places, allow p x = true)
    (empty : labels.filter (fun y => ∀ p ∈ places, allow p y = true) = ∅) : False := by
  have h : x ∈ labels.filter (fun y => ∀ p ∈ places, allow p y = true) :=
    mem_filter.mpr ⟨mem,good⟩
  simp [empty] at h

#print axioms truncate
#print axioms extend
#print axioms infinitePath
#print axioms backward
#print axioms swap
#print axioms odd
#print axioms common
end BackwardTree263
