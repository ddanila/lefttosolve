import Mathlib

/-!
A finite version of the earlier-parent argument in the merged A333400 proof
(https://github.com/lefttosolve2/open-math-agents/blob/7b7da81fbfa3850412ed1d5ae24dc2c9a9d97d3a/proofs/oeis-a333400.lean).
Reflect positions if the omitted move is negative. The positions 0 through
n-1 all have a subsequent move. Position n need not have an earlier parent.
-/
namespace GreedyWalk
open Finset

def move (p : ℕ → ℤ) (i : ℕ) := p (i+1) - p i

theorem deadline (p : ℕ → ℤ) (n : ℕ) (L U d : ℤ)
    (hd : 0 < d) (hLU : L ≤ U)
    (inj : Function.Injective p) (steps : Function.Injective (move p))
    (parent : ∀ i < n, p i < L ∨ U < p i → ∃ j < i, p j = p i + d)
    (greedy : ∀ i < n, ∀ b : ℤ, 0 < b →
      (∀ j < i, move p j ≠ -b) → (∀ j < i, p j ≠ p i - b) →
      -b ≤ move p i ∧ move p i ≤ b) :
    (n : ℤ) ≤ (U-L+1) + 2*(U-L+3)*d*d := by
  have up : ∀ i < n, p i ≤ U := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      by_contra! h
      obtain ⟨j,hj,e⟩ := parent i hi (.inr h)
      have := ih j hj (by omega)
      omega
  have chain (k : ℕ) : ∀ i < n, p i + k*d < L →
      ∃ j : ℕ, j+k ≤ i ∧ p j = p i + k*d := by
    induction k with
    | zero => intro i _ _; exact ⟨i,by simp,by simp⟩
    | succ k ih =>
      intro i hi h
      rw [Nat.cast_succ, add_mul, one_mul] at h ⊢
      have := mul_nonneg (Int.natCast_nonneg k) hd.le
      obtain ⟨r,hr,er⟩ := parent i hi (.inl (by omega))
      obtain ⟨j,hj,ej⟩ := ih r (by omega) (by omega)
      exact ⟨j,by omega,by omega⟩
  let W := (U-L+1).toNat
  have hw : (W : ℤ) = U-L+1 := by unfold W; omega
  let T := (range n).filter (fun i => L ≤ p i)
  have size : T.card ≤ W := by
    have sub : T.image p ⊆ Icc L U := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_Icc.mpr ⟨(mem_filter.mp hi).2,up i (mem_range.mp (mem_filter.mp hi).1)⟩
    have h := card_le_card sub
    rw [card_image_of_injective _ inj, Int.card_Icc] at h
    omega
  have gap : ∃ k ∈ Icc 2 (W+2), ∀ i : ℕ, i+1 < n → move p i ≠ -((k:ℤ)*d) := by
    by_contra! bad
    let f := fun k : ℕ => -((k:ℤ)*d)
    have sub : (Icc 2 (W+2)).image f ⊆ T.image (move p) := by
      intro y hy
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
      obtain ⟨i,hi,he⟩ := bad k hk
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,he⟩
      by_contra! below
      unfold move at he
      obtain ⟨j,hj,ej⟩ := chain k (i+1) hi (by omega)
      have eq := inj (show p j = p i by omega)
      have := (mem_Icc.mp hk).1
      omega
    have hf : Function.Injective f := by
      intro x y he
      have h := mul_right_cancel₀ hd.ne' (neg_injective he : (x:ℤ)*d = (y:ℤ)*d)
      omega
    have h := (card_le_card sub).trans card_image_le
    rw [card_image_of_injective _ hf, Nat.card_Icc] at h
    omega
  obtain ⟨k,hk,miss⟩ := gap
  let b := (k:ℤ)*d
  have hb : 0 < b := mul_pos (by have := (mem_Icc.mp hk).1; omega) hd
  let S := (range n).filter (fun i => -b ≤ move p i ∧ move p i ≤ b)
  have sc : (S.card:ℤ) ≤ 2*b := by
    have sub : S.image (move p) ⊆ (Icc (-b) b).erase 0 := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      refine mem_erase.mpr ⟨?_,mem_Icc.mpr (mem_filter.mp hi).2⟩
      exact sub_ne_zero.mpr (inj.ne (Nat.succ_ne_self i))
    have h := card_le_card sub
    rw [card_image_of_injective _ steps,card_erase_of_mem (mem_Icc.mpr (by omega)),Int.card_Icc] at h
    omega
  let count := fun i : ℕ => (S ∩ range (i+1)).card
  have lower : ∀ i < n, L ≤ p i + (count i:ℤ)*d := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have sub (j : ℕ) (hj : j < i) : S ∩ range (j+1) ⊆ S ∩ range (i+1) :=
        inter_subset_inter (Subset.refl _) (range_mono (by omega))
      by_cases old : ∃ j < i, p j ≤ p i
      · obtain ⟨j,hj,h⟩ := old
        have hle : count j ≤ count i := card_le_card (sub j hj)
        have := mul_le_mul_of_nonneg_right (show (count j:ℤ) ≤ count i by omega) hd.le
        have := ih j hj (by omega)
        omega
      push Not at old
      by_cases hl : L ≤ p i
      · exact hl.trans (le_add_of_nonneg_right (by positivity))
      obtain ⟨j,hj,ej⟩ := parent i hi (.inl (by omega))
      have hs : i ∈ S := mem_filter.mpr ⟨mem_range.mpr hi,
        greedy i hi b hb (fun t ht => miss t (by omega))
          (fun t ht => by have := old t ht; omega)⟩
      have clt : count j < count i := by
        apply card_lt_card
        refine ⟨sub j hj,fun rev => ?_⟩
        have := mem_range.mp (mem_inter.mp (rev (mem_inter.mpr ⟨hs,mem_range.mpr (by omega)⟩))).2
        omega
      have hmul := mul_le_mul_of_nonneg_right (show (count j:ℤ)+1 ≤ count i by omega) hd.le
      rw [add_mul,one_mul] at hmul
      have := ih j hj (by omega)
      omega
  have sub : (range n).image p ⊆ Icc (L-2*b*d) U := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have le : count i ≤ S.card := card_le_card inter_subset_left
    have := mul_le_mul_of_nonneg_right (show (count i:ℤ) ≤ 2*b by omega) hd.le
    have := lower i (mem_range.mp hi)
    exact mem_Icc.mpr ⟨by omega,up i (mem_range.mp hi)⟩
  have h := card_le_card sub
  rw [card_image_of_injective _ inj, card_range, Int.card_Icc] at h
  have hkb := (mem_Icc.mp hk).2
  have hle : b ≤ (U-L+3)*d := mul_le_mul_of_nonneg_right (by omega) hd.le
  have hh := mul_le_mul_of_nonneg_right hle hd.le
  nlinarith [show (n:ℤ) ≤ U-(L-2*b*d)+1 by
    have hpos : 0 ≤ 2*b*d := by positivity
    omega]

/-- The order may break equal-magnitude ties either way, so reflection
of the walk is permitted. Position zero is the first occupied vertex. -/
def FirstLegal (p : ℕ → ℤ) (cost : ℤ → ℕ) : Prop :=
  ∀ i t, t ≠ 0 → (∀ j < i, move p j ≠ t) → (∀ j ≤ i, p j ≠ p i + t) →
    cost (move p i) ≤ cost t

/-- After a prefix in [L,U] has used all moves cheaper than d, this
bounds the absolute index at which d must have appeared. -/
theorem waiting (p : ℕ → ℤ) (cost : ℤ → ℕ) (M : ℕ) (L U d : ℤ)
    (hd : 0 < d) (hLU : L ≤ U)
    (inj : Function.Injective p) (steps : Function.Injective (move p))
    (distinct : Function.Injective cost)
    (order : ∀ a b, |a| < |b| → cost a < cost b)
    (first : FirstLegal p cost)
    (span : ∀ i ≤ M, L ≤ p i ∧ p i ≤ U)
    (prior : ∀ t, t ≠ 0 → cost t < cost d → ∃ j < M, move p j = t) :
    ∃ i : ℕ, (i:ℤ) ≤ (U-L+1) + 2*(U-L+3)*d*d ∧ move p i = d := by
  let B := U-L+1 + 2*(U-L+3)*d*d
  have pos : 0 ≤ B := by
    have := mul_nonneg (mul_nonneg (show 0 ≤ 2*(U-L+3) by omega) hd.le) hd.le
    unfold B
    omega
  by_contra! no
  have result : ((B.toNat+1 : ℕ) : ℤ) ≤ B := by
    apply deadline p _ L U d hd hLU inj steps
    · intro i hi outside
      have late : M < i := by
        by_contra! le
        have := span i le
        omega
      have absent : ∀ j ≤ i, move p j ≠ d := by
        intro j hj
        exact no j (show (j:ℤ) ≤ B by omega)
      by_contra! blocked
      have cheap := first i d hd.ne' (fun j hj => absent j hj.le) (by
        intro j hj
        rcases hj.eq_or_lt with rfl|lt
        · omega
        · exact blocked j lt)
      have ne : cost (move p i) ≠ cost d := fun e => absent i le_rfl (distinct e)
      obtain ⟨j,hj,he⟩ := prior (move p i) (sub_ne_zero.mpr (inj.ne (Nat.succ_ne_self i)))
        (lt_of_le_of_ne cheap ne)
      have := steps he
      omega
    · intro i _ b hb unused free
      have le := first i (-b) (by omega) unused (by
        intro j hj
        rcases hj.eq_or_lt with rfl|lt
        · omega
        · simpa only [sub_eq_add_neg] using free j lt)
      have h := le_of_not_gt (fun h => (not_lt_of_ge le) (order (-b) (move p i) h))
      rw [abs_neg, abs_of_pos hb] at h
      exact abs_le.mp h
  omega

end GreedyWalk
#print axioms GreedyWalk.waiting
