import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A383586: last sums with a prescribed four-vessel pouring diameter

Source: https://oeis.org/A383586 (Karl Desfontaines, December 14, 2025).
Definitions: Jager and Lehtila, arXiv:2504.03039, Definitions 1, 2 and 4(d).
Credit: @hulkholden

A state has four labeled nonnegative integer entries. A legal move doubles
one entry and subtracts its old value from a distinct entry at least as large.
A zero entry already solves the puzzle. The diameter at sum S is the worst
minimum number of moves among all states of sum S; it is not graph diameter
between arbitrary pairs of states.

We translate last sum with diameter d literally: the diameter is exactly d
at the listed sum, and is never exactly d at a larger sum. This is h-prime
in Definition 4(d), extended to d = 0. We do not assume the separate h =
h-prime conjecture discussed in Question 1 of that paper. The source example
for d = 1 is consistent: sums above 3 cannot have diameter zero.
-/

namespace OMA.S_oeis_a383586

abbrev State := Fin 4 → ℕ

def total (a : State) : ℕ := ∑ i, a i

def hasZero (a : State) : Prop := ∃ i, a i = 0

def pour (a b : State) : Prop :=
  ∃ i j : Fin 4, i ≠ j ∧ a i ≤ a j ∧
    b = Function.update (Function.update a i (2 * a i)) j (a j - a i)

-- Recursive bounded reachability permits stopping as soon as a zero occurs.
def canEmptyWithin : ℕ → State → Prop
  | 0, a => hasZero a
  | d + 1, a => hasZero a ∨ ∃ b, pour a b ∧ canEmptyWithin d b

def diameterAtMost (S d : ℕ) : Prop :=
  ∀ a : State, total a = S → canEmptyWithin d a

-- Exact least uniform bound; no default value for an empty infimum is used.
def hasDiameter (S d : ℕ) : Prop :=
  diameterAtMost S d ∧ ∀ e < d, ¬ diameterAtMost S e

def conjecturedLastSums : List (ℕ × ℕ) :=
  [(0, 3), (1, 9), (2, 19), (3, 39), (4, 86), (5, 204),
   (6, 472), (7, 1180), (8, 2876), (9, 6880), (10, 17496)]


end OMA.S_oeis_a383586
namespace OMA.S_oeis_a383586

def canEmptyCheck : ℕ → State → Bool
  | 0, a => decide (∃ i : Fin 4, a i = 0)
  | d + 1, a =>
    decide (∃ i : Fin 4, a i = 0) ||
      (List.finRange 4).any fun i =>
        (List.finRange 4).any fun j =>
          decide (i ≠ j ∧ a i ≤ a j) &&
            canEmptyCheck d
              (Function.update (Function.update a i (2 * a i)) j (a j - a i))

theorem canEmptyCheck_spec (d : ℕ) (a : State) :
    canEmptyCheck d a = true ↔ canEmptyWithin d a := by
  induction d generalizing a with
  | zero => simp [canEmptyCheck, canEmptyWithin, hasZero]
  | succ d ih =>
    simp only [canEmptyCheck, canEmptyWithin, hasZero, Bool.or_eq_true,
      decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, ih, pour]
    constructor
    · rintro (zero | ⟨i, j, legal, reachable⟩)
      · exact Or.inl zero
      · exact Or.inr ⟨_, ⟨i, j, legal.1, legal.2, rfl⟩, reachable⟩
    · rintro (zero | ⟨b, ⟨i, j, distinct, ordered, rfl⟩, reachable⟩)
      · exact Or.inl zero
      · exact Or.inr ⟨i, j, ⟨distinct, ordered⟩, reachable⟩

theorem canEmptyWithin_scale (d k : ℕ) (hk : 0 < k) (a : State) :
    canEmptyWithin d (fun i => k * a i) ↔ canEmptyWithin d a := by
  have zero_iff (s : State) : hasZero (fun i => k * s i) ↔ hasZero s := by
    simp [hasZero, Nat.ne_of_gt hk]
  have scale_update (s : State) (i : Fin 4) (v : ℕ) :
      Function.update (fun j => k * s j) i (k * v) =
        fun j => k * Function.update s i v j := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]
  induction d generalizing a with
  | zero => exact zero_iff a
  | succ d ih =>
    simp only [canEmptyWithin, zero_iff, pour]
    constructor
    · rintro (zero | ⟨b, ⟨i, j, distinct, ordered, rfl⟩, reachable⟩)
      · exact Or.inl zero
      · rw [mul_left_comm 2 k, ← Nat.mul_sub, scale_update, scale_update] at reachable
        exact Or.inr ⟨_, ⟨i, j, distinct, (Nat.mul_le_mul_left_iff hk).mp ordered, rfl⟩,
          (ih _).mp reachable⟩
    · rintro (zero | ⟨b, ⟨i, j, distinct, ordered, rfl⟩, reachable⟩)
      · exact Or.inl zero
      · refine Or.inr ⟨_, ⟨i, j, distinct, Nat.mul_le_mul_left k ordered, rfl⟩, ?_⟩
        rw [mul_left_comm 2 k, ← Nat.mul_sub, scale_update, scale_update]
        exact (ih _).mpr reachable

theorem not_diameterAtMost_scale (S d k : ℕ) (hk : 0 < k)
    (h : ¬ diameterAtMost S d) : ¬ diameterAtMost (k * S) d := by
  intro scaled
  apply h
  intro a ha
  apply (canEmptyWithin_scale d k hk a).mp
  apply scaled
  simpa [total, Finset.mul_sum] using congrArg (k * ·) ha

theorem canEmptyWithin_relabel (d : ℕ) (a : State) (e : Equiv.Perm (Fin 4))
    (h : canEmptyWithin d a) : canEmptyWithin d (a ∘ e) := by
  have zero_relabel (s : State) (hz : hasZero s) : hasZero (s ∘ e) := by
    obtain ⟨i, hi⟩ := hz
    exact ⟨e.symm i, by simpa [Function.comp_def] using hi⟩
  have update_relabel (s : State) (i : Fin 4) (v : ℕ) :
      Function.update s i v ∘ e = Function.update (s ∘ e) (e.symm i) v := by
    funext j
    by_cases hj : j = e.symm i
    · subst j
      simp [Function.comp_def]
    · have hne : e j ≠ i := fun he => hj (by simpa using congrArg e.symm he)
      simp [Function.comp_def, Function.update_of_ne hj, Function.update_of_ne hne]
  induction d generalizing a with
  | zero => exact zero_relabel a h
  | succ d ih =>
    rw [canEmptyWithin] at h ⊢
    obtain zero | ⟨b, ⟨i, j, distinct, ordered, rfl⟩, reachable⟩ := h
    · exact Or.inl (zero_relabel a zero)
    · refine Or.inr ⟨_ ∘ e, ⟨e.symm i, e.symm j, fun he => distinct (e.symm.injective he),
        ?_, ?_⟩, ih _ reachable⟩
      · simpa [Function.comp_def] using ordered
      · simp [update_relabel, Function.comp_def]

theorem canEmptyWithin_relabel_iff (d : ℕ) (a : State) (e : Equiv.Perm (Fin 4)) :
    canEmptyWithin d (a ∘ e) ↔ canEmptyWithin d a := by
  constructor
  · intro h
    simpa [Function.comp_def] using canEmptyWithin_relabel d (a ∘ e) e.symm h
  · exact canEmptyWithin_relabel d a e

theorem diameterAtMost_iff_sorted (S d : ℕ) :
    diameterAtMost S d ↔
      ∀ a : State, Monotone a → total a = S → canEmptyWithin d a := by
  constructor
  · intro h a _ ha
    exact h a ha
  · intro h a ha
    apply (canEmptyWithin_relabel_iff d a (Tuple.sort a)).mp
    apply h _ (Tuple.monotone_sort a)
    simpa [total, Function.comp_def, Equiv.sum_comp] using ha

theorem diameterAtMost_iff_triples (S d : ℕ) :
    diameterAtMost S d ↔
      ∀ a b c : ℕ, a ≤ b → b ≤ c → a + b + 2 * c ≤ S →
        canEmptyWithin d ![a, b, c, S - a - b - c] := by
  rw [diameterAtMost_iff_sorted]
  constructor
  · intro h a b c hab hbc hsum
    apply h
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all <;> omega
    · simp [total, Fin.sum_univ_succ]
      omega
  · intro h a hsorted htotal
    have hab := hsorted (show (0 : Fin 4) ≤ 1 by decide)
    have hbc := hsorted (show (1 : Fin 4) ≤ 2 by decide)
    have hcd := hsorted (show (2 : Fin 4) ≤ 3 by decide)
    have hsum : a 0 + a 1 + a 2 + a 3 = S := by
      simpa [total, Fin.sum_univ_four, add_assoc] using htotal
    have heq : ![a 0, a 1, a 2, S - a 0 - a 1 - a 2] = a := by
      funext i
      fin_cases i <;> simp
      omega
    rw [← heq]
    exact h _ _ _ hab hbc (by omega)

def predecessor (b : State) (i j : Fin 4) : State :=
  Function.update (Function.update b i (b i / 2)) j (b j + b i / 2)

theorem pour_iff_predecessor (a b : State) :
    pour a b ↔ ∃ i j : Fin 4, i ≠ j ∧ b i % 2 = 0 ∧ a = predecessor b i j := by
  constructor
  · rintro ⟨i, j, distinct, ordered, rfl⟩
    have hji : j ≠ i := Ne.symm distinct
    refine ⟨i, j, distinct, ?_, ?_⟩
    · simp [Function.update_of_ne distinct]
    · funext k
      by_cases ki : k = i
      · subst k
        simp [predecessor, Function.update_of_ne distinct]
      · by_cases kj : k = j
        · subst k
          simp [predecessor, Function.update_of_ne distinct]
          omega
        · simp [predecessor, Function.update_of_ne ki, Function.update_of_ne kj]
  · rintro ⟨i, j, distinct, even, rfl⟩
    have hji : j ≠ i := Ne.symm distinct
    refine ⟨i, j, distinct, ?_, ?_⟩
    · simp [predecessor, Function.update_of_ne distinct]
    · funext k
      by_cases ki : k = i
      · subst k
        simp [predecessor, Function.update_of_ne distinct]
        omega
      · by_cases kj : k = j
        · subst k
          simp [predecessor, Function.update_of_ne distinct]
        · simp [predecessor, Function.update_of_ne ki, Function.update_of_ne kj]

def reverseLayer : ℕ → Set State
  | 0 => {a | hasZero a}
  | d + 1 => reverseLayer d ∪
      {a | ∃ b ∈ reverseLayer d, ∃ i j : Fin 4,
        i ≠ j ∧ b i % 2 = 0 ∧ a = predecessor b i j}

theorem canEmptyWithin_succ {d : ℕ} {a : State} (h : canEmptyWithin d a) :
    canEmptyWithin (d + 1) a := by
  induction d generalizing a with
  | zero => exact Or.inl h
  | succ d ih =>
    obtain zero | ⟨b, move, reach⟩ := h
    · exact Or.inl zero
    · exact Or.inr ⟨b, move, ih reach⟩

theorem mem_reverseLayer_iff (d : ℕ) (a : State) :
    a ∈ reverseLayer d ↔ canEmptyWithin d a := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    simp only [reverseLayer, Set.mem_union, Set.mem_ofPred_eq, ih]
    constructor
    · rintro (reach | ⟨b, reach, move⟩)
      · exact canEmptyWithin_succ reach
      · exact Or.inr ⟨b, (pour_iff_predecessor a b).mpr move, reach⟩
    · rintro (zero | ⟨b, move, reach⟩)
      · left
        cases d with
        | zero => exact zero
        | succ d => exact Or.inl zero
      · exact Or.inr ⟨b, reach, (pour_iff_predecessor a b).mp move⟩

theorem total_update_add (a : State) (i : Fin 4) (v : ℕ) :
    total (Function.update a i v) + a i = total a + v := by
  unfold total
  rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
  rw [← Finset.sum_erase_add _ a (Finset.mem_univ i)]
  simp only [Finset.sdiff_singleton_eq_erase]
  omega

theorem total_eq_of_pour {a b : State} (h : pour a b) : total b = total a := by
  obtain ⟨i, j, hne, hle, rfl⟩ := h
  have hi := total_update_add a i (2 * a i)
  have hj := total_update_add (Function.update a i (2 * a i)) j (a j - a i)
  rw [Function.update_of_ne (Ne.symm hne)] at hj
  omega

def reverseLayerAt (S : ℕ) : ℕ → Set State
  | 0 => {a | total a = S ∧ hasZero a}
  | d + 1 => reverseLayerAt S d ∪
      {a | ∃ b ∈ reverseLayerAt S d, ∃ i j : Fin 4,
        i ≠ j ∧ b i % 2 = 0 ∧ a = predecessor b i j}

theorem mem_reverseLayerAt_iff (S d : ℕ) (a : State) :
    a ∈ reverseLayerAt S d ↔ total a = S ∧ canEmptyWithin d a := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    simp only [reverseLayerAt, Set.mem_union, Set.mem_ofPred_eq, ih]
    constructor
    · rintro (⟨hs, reach⟩ | ⟨b, ⟨hs, reach⟩, move⟩)
      · exact ⟨hs, canEmptyWithin_succ reach⟩
      · have hp := (pour_iff_predecessor a b).mpr move
        exact ⟨(total_eq_of_pour hp).symm.trans hs, Or.inr ⟨b, hp, reach⟩⟩
    · rintro ⟨hs, zero | ⟨b, move, reach⟩⟩
      · left
        refine ⟨hs, ?_⟩
        cases d with
        | zero => exact zero
        | succ d => exact Or.inl zero
      · exact Or.inr ⟨b, ⟨(total_eq_of_pour move).trans hs, reach⟩,
          (pour_iff_predecessor a b).mp move⟩

def sortedReverseLayer (S : ℕ) : ℕ → Set State
  | 0 => {a | Monotone a ∧ total a = S ∧ hasZero a}
  | d + 1 => sortedReverseLayer S d ∪
      {a | ∃ b ∈ sortedReverseLayer S d, ∃ i j : Fin 4,
        i ≠ j ∧ b i % 2 = 0 ∧
          a = predecessor b i j ∘ Tuple.sort (predecessor b i j)}

theorem predecessor_relabel (b : State) (e : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    predecessor (b ∘ e) (e.symm i) (e.symm j) = predecessor b i j ∘ e := by
  have update_relabel (s : State) (k : Fin 4) (v : ℕ) :
      Function.update (s ∘ e) (e.symm k) v = Function.update s k v ∘ e := by
    funext l
    by_cases h : l = e.symm k
    · subst l
      simp [Function.comp_def]
    · have hne : e l ≠ k := fun he => h (by simpa using congrArg e.symm he)
      simp [Function.comp_def, Function.update_of_ne h, Function.update_of_ne hne]
  simp only [predecessor, Function.comp_apply, Equiv.apply_symm_apply, update_relabel]

theorem mem_sortedReverseLayer_iff (S d : ℕ) (a : State) :
    a ∈ sortedReverseLayer S d ↔ Monotone a ∧ total a = S ∧ canEmptyWithin d a := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    simp only [sortedReverseLayer, Set.mem_union, Set.mem_ofPred_eq, ih]
    constructor
    · rintro (⟨hsort, hsum, reach⟩ | ⟨b, ⟨_, hsum, reach⟩, i, j, hne, heven, rfl⟩)
      · exact ⟨hsort, hsum, canEmptyWithin_succ reach⟩
      · have hp : pour (predecessor b i j) b :=
          (pour_iff_predecessor _ _).mpr ⟨i, j, hne, heven, rfl⟩
        refine ⟨Tuple.monotone_sort _, ?_, canEmptyWithin_relabel _ _ _ (Or.inr ⟨b, hp, reach⟩)⟩
        simpa [total, Function.comp_def, Equiv.sum_comp] using (total_eq_of_pour hp).symm.trans hsum
    · rintro ⟨hsort, hsum, hz | ⟨b, hp, reach⟩⟩
      · left
        refine ⟨hsort, hsum, ?_⟩
        cases d with
        | zero => exact hz
        | succ d => exact Or.inl hz
      · obtain ⟨i, j, hne, heven, hpre⟩ := (pour_iff_predecessor a b).mp hp
        let e := Tuple.sort b
        right
        refine ⟨b ∘ e, ⟨Tuple.monotone_sort b, ?_, canEmptyWithin_relabel d b e reach⟩,
          e.symm i, e.symm j, fun he => hne (e.symm.injective he), ?_, ?_⟩
        · simpa [total, Function.comp_def, Equiv.sum_comp] using (total_eq_of_pour hp).trans hsum
        · simpa [Function.comp_def] using heven
        · rw [predecessor_relabel, ← hpre, Tuple.comp_perm_comp_sort_eq_comp_sort,
            (Tuple.sort_eq_refl_iff_monotone).mpr hsort]
          rfl

def boundaryRowWidth (S a b : ℕ) : ℕ := (S - a - b) / 2 - b + 1

/-- Within a fixed pair of smallest amounts, the third amount is indexed from zero. -/
def boundaryRowEquiv (S a b : ℕ) (hrow : a + 3 * b ≤ S) :
    {c : ℕ // b ≤ c ∧ a + b + 2 * c ≤ S} ≃ Fin (boundaryRowWidth S a b) where
  toFun c := ⟨c.val - b, by
    have := c.property.1
    have := c.property.2
    unfold boundaryRowWidth
    omega⟩
  invFun i := ⟨b + i.val, by
    have := i.isLt
    unfold boundaryRowWidth at this
    constructor <;> omega⟩
  left_inv c := by
    apply Subtype.ext
    have := c.property.1
    change b + (c.val - b) = c.val
    omega
  right_inv i := by
    apply Fin.ext
    change b + i.val - b = i.val
    omega

/-- Offset of a row in a packed array, given the widths of earlier rows. -/
def boundaryOffset (width : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => boundaryOffset width r + width r

theorem boundaryOffset_mono (width : ℕ → ℕ) : Monotone (boundaryOffset width) :=
  monotone_nat_of_le_succ fun r => Nat.le_add_right (boundaryOffset width r) (width r)

theorem boundaryRank_lt {width : ℕ → ℕ} {r n j : ℕ}
    (hr : r < n) (hj : j < width r) :
    boundaryOffset width r + j < boundaryOffset width n := by
  have h := boundaryOffset_mono width (show r + 1 ≤ n from hr)
  rw [boundaryOffset] at h
  omega

theorem boundaryRank_unique {width : ℕ → ℕ} {r s j k : ℕ}
    (hj : j < width r) (hk : k < width s)
    (h : boundaryOffset width r + j = boundaryOffset width s + k) :
    r = s ∧ j = k := by
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · have := boundaryRank_lt hrs hj
    omega
  · exact ⟨rfl, by omega⟩
  · have := boundaryRank_lt hsr hk
    omega

theorem boundaryRank_exists (width : ℕ → ℕ) (n k : ℕ)
    (hk : k < boundaryOffset width n) :
    ∃ r < n, ∃ j < width r, boundaryOffset width r + j = k := by
  induction n with
  | zero => simp [boundaryOffset] at hk
  | succ n ih =>
    by_cases h : k < boundaryOffset width n
    · obtain ⟨r, hr, j, hj, he⟩ := ih h
      exact ⟨r, by omega, j, hj, he⟩
    · rw [boundaryOffset] at hk
      exact ⟨n, by omega, k - boundaryOffset width n, by omega, by omega⟩

/-- The nonempty rows in the packed boundary check, in lexicographic order. -/
def boundaryRows (S : ℕ) : List (ℕ × ℕ) :=
  (List.range (S / 4 + 1)).flatMap fun a =>
    (List.range' a ((S - a) / 3 + 1 - a)).map fun b => (a, b)

theorem mem_boundaryRows_iff (S a b : ℕ) :
    (a, b) ∈ boundaryRows S ↔ a ≤ b ∧ a + 3 * b ≤ S := by
  simp only [boundaryRows, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_range'_1,
    Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, y, ⟨hxy, hy⟩, rfl, rfl⟩
    constructor <;> omega
  · rintro ⟨hab, hsum⟩
    exact ⟨a, by omega, b, ⟨hab, by omega⟩, rfl, rfl⟩

theorem diameterAtMost_iff_boundaryRows (S d : ℕ) :
    diameterAtMost S d ↔
      ∀ a b : ℕ, (a, b) ∈ boundaryRows S →
        ∀ j : Fin (boundaryRowWidth S a b),
          canEmptyWithin d ![a, b, b + j.val, S - a - b - (b + j.val)] := by
  rw [diameterAtMost_iff_triples]
  constructor
  · intro h a b hrow j
    obtain ⟨hab, hsum⟩ := (mem_boundaryRows_iff S a b).mp hrow
    exact h a b _ hab ((boundaryRowEquiv S a b hsum).symm j).property.1
      ((boundaryRowEquiv S a b hsum).symm j).property.2
  · intro h a b c hab hbc hsum
    let row := boundaryRowEquiv S a b (by omega)
    have reach := h a b ((mem_boundaryRows_iff S a b).mpr ⟨hab, by omega⟩)
      (row ⟨c, hbc, hsum⟩)
    change canEmptyWithin d ![a, b, b + (c - b), S - a - b - (b + (c - b))] at reach
    rwa [Nat.add_sub_of_le hbc] at reach


end OMA.S_oeis_a383586
namespace OMA.S_oeis_a383586

def replayIntPours (a : Fin 4 → ℤ) : List (Fin 4 × Fin 4) → Bool
  | [] => decide (∃ i : Fin 4, a i = 0)
  | (i, j) :: moves =>
    decide (i ≠ j ∧ a i ≤ a j) &&
      replayIntPours (Function.update (Function.update a i (2 * a i)) j (a j - a i)) moves

theorem replayIntPours_sound (a : State) (moves : List (Fin 4 × Fin 4))
    (checked : replayIntPours (fun k => (a k : ℤ)) moves = true) :
    canEmptyWithin moves.length a := by
  induction moves generalizing a with
  | nil => simpa [replayIntPours, canEmptyWithin, hasZero] using checked
  | cons move moves ih =>
    obtain ⟨i, j⟩ := move
    simp only [replayIntPours, Bool.and_eq_true, decide_eq_true_eq, Int.ofNat_le] at checked
    let b := Function.update (Function.update a i (2 * a i)) j (a j - a i)
    have cast : (fun k => (b k : ℤ)) =
        Function.update (Function.update (fun k => (a k : ℤ)) i (2 * a i)) j
          ((a j : ℤ) - a i) := by
      funext k
      by_cases hj : k = j
      · subst k
        simp [b, Int.ofNat_sub checked.1.2]
      · by_cases hi : k = i
        · subst k
          simp [b, hj]
        · simp [b, hi, hj]
    exact Or.inr ⟨b, ⟨i, j, checked.1.1, checked.1.2, rfl⟩, ih b (by simpa only [cast] using checked.2)⟩

end OMA.S_oeis_a383586
namespace OMA.S_oeis_a383586

abbrev AffineAmount := ℤ × ℤ

def affineAmountAt (x : ℤ) (f : AffineAmount) : ℤ := f.1 * x + f.2

def affinePourConstraints (a : Fin 4 → AffineAmount) (zero : Fin 4) :
    List (Fin 4 × Fin 4) → Option (List AffineAmount × AffineAmount)
  | [] => some ([], a zero)
  | (i, j) :: moves =>
    if i = j then none
    else
      let r := a i
      let s := a j
      let gap := (s.1 - r.1, s.2 - r.2)
      let doubled := (2 * r.1, 2 * r.2)
      (affinePourConstraints (Function.update (Function.update a i doubled) j gap) zero moves).map
        (fun (gaps, last) => (gap :: gaps, last))

theorem affinePourConstraints_sound (x : ℤ) (a : Fin 4 → AffineAmount)
    (zero : Fin 4) (moves : List (Fin 4 × Fin 4)) (gaps : List AffineAmount)
    (last : AffineAmount) (constraints : affinePourConstraints a zero moves = some (gaps, last))
    (legal : ∀ f ∈ gaps, 0 ≤ affineAmountAt x f) (empty : affineAmountAt x last = 0) :
    replayIntPours (fun k => affineAmountAt x (a k)) moves = true := by
  induction moves generalizing a gaps last with
  | nil =>
    simp [affinePourConstraints] at constraints
    apply decide_eq_true
    refine ⟨zero, ?_⟩
    change affineAmountAt x (a zero) = 0
    rwa [constraints.2]
  | cons move moves ih =>
    obtain ⟨i, j⟩ := move
    by_cases distinct : i = j
    · simp [affinePourConstraints, distinct] at constraints
    let gap : AffineAmount := ((a j).1 - (a i).1, (a j).2 - (a i).2)
    let doubled : AffineAmount := (2 * (a i).1, 2 * (a i).2)
    let next := Function.update (Function.update a i doubled) j gap
    rw [affinePourConstraints, if_neg distinct] at constraints
    change (affinePourConstraints next zero moves).map _ = some (gaps, last) at constraints
    cases h : affinePourConstraints next zero moves with
    | none => simp [h] at constraints
    | some result =>
      obtain ⟨rest, final⟩ := result
      simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at constraints
      obtain ⟨rfl, rfl⟩ := constraints
      have ordered : affineAmountAt x (a i) ≤ affineAmountAt x (a j) := by
        have nonneg := legal gap (List.mem_cons_self)
        simp only [gap, affineAmountAt, sub_mul] at nonneg ⊢
        omega
      have update :
          (fun k => affineAmountAt x (next k)) =
            Function.update (Function.update (fun k => affineAmountAt x (a k)) i
              (2 * affineAmountAt x (a i))) j (affineAmountAt x (a j) - affineAmountAt x (a i)) := by
        funext k
        by_cases hj : k = j
        · subst k
          simp [next, gap, affineAmountAt]
          ring
        · by_cases hi : k = i
          · subst k
            simp [next, doubled, hj, affineAmountAt]
            ring
          · simp [next, hi, hj]
      simp only [replayIntPours, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨distinct, ordered⟩, update ▸ ih next rest final h
        (fun f hf => legal f (List.mem_cons_of_mem _ hf)) empty⟩

end OMA.S_oeis_a383586
namespace OMA.S_oeis_a383586

theorem affineAmount_nonneg_between (f : AffineAmount) {l x h : ℤ}
    (lx : l ≤ x) (xh : x ≤ h) (atLeft : 0 ≤ affineAmountAt l f)
    (atRight : 0 ≤ affineAmountAt h f) : 0 ≤ affineAmountAt x f := by
  by_cases positive : 0 ≤ f.1
  · apply atLeft.trans
    simpa [affineAmountAt, add_comm] using add_le_add_right (mul_le_mul_of_nonneg_left lx positive) f.2
  · apply atRight.trans
    simpa [affineAmountAt, add_comm] using
      add_le_add_right (mul_le_mul_of_nonpos_left xh (le_of_not_ge positive)) f.2

theorem affinePourConstraints_interval (a : Fin 4 → AffineAmount)
    (zero : Fin 4) (moves : List (Fin 4 × Fin 4)) (gaps : List AffineAmount)
    (last : AffineAmount) (constraints : affinePourConstraints a zero moves = some (gaps, last))
    {l x h : ℤ} (lx : l ≤ x) (xh : x ≤ h)
    (left : ∀ f ∈ gaps, 0 ≤ affineAmountAt l f)
    (right : ∀ f ∈ gaps, 0 ≤ affineAmountAt h f)
    (zeroLeft : affineAmountAt l last = 0) (zeroRight : affineAmountAt h last = 0) :
    replayIntPours (fun k => affineAmountAt x (a k)) moves = true := by
  apply affinePourConstraints_sound x a zero moves gaps last constraints
  · exact fun f hf => affineAmount_nonneg_between f lx xh (left f hf) (right f hf)
  · have nonneg := affineAmount_nonneg_between last lx xh
      (le_of_eq zeroLeft.symm) (le_of_eq zeroRight.symm)
    have nonpos : affineAmountAt x last ≤ 0 := by
      have negated := affineAmount_nonneg_between (-last.1, -last.2) lx xh
        (by simp only [affineAmountAt, neg_mul] at zeroLeft ⊢; omega)
        (by simp only [affineAmountAt, neg_mul] at zeroRight ⊢; omega)
      simp only [affineAmountAt, neg_mul] at negated ⊢
      omega
    exact le_antisymm nonpos nonneg

end OMA.S_oeis_a383586
namespace OMA.S_oeis_a383586

def affineReplayIntervalCheck (a : Fin 4 → AffineAmount) (zero : Fin 4)
    (moves : List (Fin 4 × Fin 4)) (lo hi : ℤ) : Bool :=
  match affinePourConstraints a zero moves with
  | none => false
  | some (gaps, last) =>
    gaps.all (fun f => decide (0 ≤ affineAmountAt lo f ∧ 0 ≤ affineAmountAt hi f)) &&
      decide (affineAmountAt lo last = 0 ∧ affineAmountAt hi last = 0)

theorem affineReplayIntervalCheck_sound (a : Fin 4 → AffineAmount) (zero : Fin 4)
    (moves : List (Fin 4 × Fin 4)) {lo x hi : ℤ}
    (checked : affineReplayIntervalCheck a zero moves lo hi = true)
    (lower : lo ≤ x) (upper : x ≤ hi) :
    replayIntPours (fun k => affineAmountAt x (a k)) moves = true := by
  cases h : affinePourConstraints a zero moves with
  | none => simp [affineReplayIntervalCheck, h] at checked
  | some result =>
    obtain ⟨gaps, last⟩ := result
    simp only [affineReplayIntervalCheck, h, Bool.and_eq_true, decide_eq_true_eq] at checked
    have endpoints (f : AffineAmount) (hf : f ∈ gaps) :=
      of_decide_eq_true (List.all_eq_true.mp checked.1 f hf)
    exact affinePourConstraints_interval a zero moves gaps last h lower upper
      (fun f hf => (endpoints f hf).1) (fun f hf => (endpoints f hf).2) checked.2.1 checked.2.2

def boundaryAffineAmounts (S a b : ℕ) : Fin 4 → AffineAmount :=
  ![(0, a), (0, b), (1, 0), (-1, (S : ℤ) - a - b)]

theorem boundaryAffineInterval_sound (S a b c lo hi : ℕ) (zero : Fin 4)
    (moves : List (Fin 4 × Fin 4))
    (checked : affineReplayIntervalCheck (boundaryAffineAmounts S a b) zero moves lo hi = true)
    (lower : lo ≤ c) (upper : c ≤ hi) (sumBound : a + b + c ≤ S) :
    canEmptyWithin moves.length ![a, b, c, S - a - b - c] := by
  apply replayIntPours_sound _ moves
  have amounts : (fun k => affineAmountAt c (boundaryAffineAmounts S a b k)) =
      (fun k => (![a, b, c, S - a - b - c] k : ℤ)) := by
    funext k
    fin_cases k <;> simp [boundaryAffineAmounts, affineAmountAt]
    rw [Int.ofNat_sub (by omega), Int.ofNat_sub (by omega), Int.ofNat_sub (by omega)]
    ring
  rw [← amounts]
  exact affineReplayIntervalCheck_sound _ zero moves checked (by exact_mod_cast lower)
    (by exact_mod_cast upper)

end OMA.S_oeis_a383586
namespace OMA.S_oeis_a383586

def unpackPourMoves : ℕ → ℕ → List (Fin 4 × Fin 4)
  | 0, _ => []
  | fuel + 1, packed =>
    if packed = 0 then []
    else
      let code := packed % 16
      (Fin.ofNat 4 (code / 4), Fin.ofNat 4 code) :: unpackPourMoves fuel (packed >>> 4)

theorem unpackPourMoves_length (fuel packed : ℕ) :
    (unpackPourMoves fuel packed).length ≤ fuel := by
  induction fuel generalizing packed with
  | zero => simp [unpackPourMoves]
  | succ fuel ih =>
    by_cases empty : packed = 0
    · simp [unpackPourMoves, empty]
    · simpa [unpackPourMoves, empty] using Nat.succ_le_succ (ih (packed >>> 4))

structure FullRowCertificate where
  first : ℕ
  second : ℕ
  packed : ℕ
  emptyVessel : Fin 4

def fullRowCertificateCheck (S fuel : ℕ) (cert : FullRowCertificate) : Bool :=
  affineReplayIntervalCheck (boundaryAffineAmounts S cert.first cert.second)
    cert.emptyVessel (unpackPourMoves fuel cert.packed)
    cert.second (((S - cert.first - cert.second) / 2 : ℕ) : ℤ)

theorem fullRowCertificate_sound (S fuel : ℕ) (cert : FullRowCertificate)
    (checked : fullRowCertificateCheck S fuel cert = true)
    (c : ℕ) (ordered : cert.second ≤ c) (bound : cert.first + cert.second + 2*c ≤ S) :
    canEmptyWithin fuel ![cert.first, cert.second, c, S - cert.first - cert.second - c] := by
  let moves := unpackPourMoves fuel cert.packed
  have reached := boundaryAffineInterval_sound S cert.first cert.second c cert.second
    ((S - cert.first - cert.second) / 2) cert.emptyVessel moves checked ordered (by omega) (by omega)
  have lengthBound : moves.length ≤ fuel := unpackPourMoves_length fuel cert.packed
  have larger (n : ℕ) : canEmptyWithin (moves.length + n)
      ![cert.first, cert.second, c, S - cert.first - cert.second - c] := by
    induction n with
    | zero => exact reached
    | succ n ih => exact canEmptyWithin_succ ih
  have full := larger (fuel - moves.length)
  rwa [Nat.add_sub_of_le lengthBound] at full

end OMA.S_oeis_a383586
namespace OMA.S_oeis_a383586

def intervalMask (width lo hi : ℕ) : BitVec width :=
  if lo ≤ hi ∧ hi < width then
    (BitVec.allOnes width >>> (width - (hi - lo + 1))) <<< lo
  else 0

theorem intervalMask_bit (width lo hi i : ℕ) :
    (intervalMask width lo hi).getLsbD i = true ↔ lo ≤ hi ∧ hi < width ∧ lo ≤ i ∧ i ≤ hi := by
  by_cases bounds : lo ≤ hi ∧ hi < width
  · rw [intervalMask, if_pos bounds]
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  · simp [intervalMask, bounds, ← and_assoc]

def intervalCoverMask (width : ℕ) : List (ℕ × ℕ) → BitVec width
  | [] => 0
  | (lo, hi) :: rest => intervalMask width lo hi ||| intervalCoverMask width rest

theorem intervalCoverMask_bit (width i : ℕ) (intervals : List (ℕ × ℕ)) :
    (intervalCoverMask width intervals).getLsbD i = true ↔
      ∃ p ∈ intervals, p.1 ≤ p.2 ∧ p.2 < width ∧ p.1 ≤ i ∧ i ≤ p.2 := by
  induction intervals with
  | nil => simp [intervalCoverMask]
  | cons pair tail ih =>
    obtain ⟨lo, hi⟩ := pair
    simp only [intervalCoverMask, BitVec.getLsbD_or, Bool.or_eq_true, intervalMask_bit, ih,
      List.mem_cons]
    constructor
    · rintro (inside | ⟨p, hp, inside⟩)
      · exact ⟨(lo, hi), Or.inl rfl, inside⟩
      · exact ⟨p, Or.inr hp, inside⟩
    · rintro ⟨p, (rfl | hp), inside⟩
      · exact Or.inl inside
      · exact Or.inr ⟨p, hp, inside⟩

theorem intervalCoverMask_complete (width i : ℕ) (intervals : List (ℕ × ℕ))
    (checked : intervalCoverMask width intervals = BitVec.allOnes width) (index : i < width) :
      ∃ p ∈ intervals, p.1 ≤ p.2 ∧ p.2 < width ∧ p.1 ≤ i ∧ i ≤ p.2 := by
  apply (intervalCoverMask_bit width i intervals).mp
  simp [checked, index]

end OMA.S_oeis_a383586
namespace OMA.S_oeis_a383586

structure RowIntervalSequence where
  low : ℕ
  high : ℕ
  packed : ℕ
  emptyVessel : Fin 4

def rowIntervalSequenceCheck (S a b fuel : ℕ) (cert : RowIntervalSequence) : Bool :=
  affineReplayIntervalCheck (boundaryAffineAmounts S a b) cert.emptyVessel
    (unpackPourMoves fuel cert.packed) ((b + cert.low : ℕ) : ℤ)
    ((b + cert.high : ℕ) : ℤ)

def rowIntervalCover (S a b fuel : ℕ) (certs : List RowIntervalSequence) : Bool :=
  let intervals := (certs.filter (rowIntervalSequenceCheck S a b fuel)).map
    fun cert => (cert.low, cert.high)
  let width := boundaryRowWidth S a b
  decide (intervalCoverMask width intervals = BitVec.allOnes width)

theorem rowIntervalCover_sound (S a b fuel : ℕ) (certs : List RowIntervalSequence)
    (row : (a, b) ∈ boundaryRows S) (index : Fin (boundaryRowWidth S a b))
    (checked : rowIntervalCover S a b fuel certs = true) :
    canEmptyWithin fuel ![a, b, b + index.val, S - a - b - (b + index.val)] := by
  let intervals := (certs.filter (rowIntervalSequenceCheck S a b fuel)).map
    fun cert => (cert.low, cert.high)
  have covers : intervalCoverMask (boundaryRowWidth S a b) intervals =
      BitVec.allOnes (boundaryRowWidth S a b) := of_decide_eq_true checked
  obtain ⟨pair, member, _, _, lo, hi⟩ :=
    intervalCoverMask_complete _ index.val intervals covers index.isLt
  obtain ⟨cert, selected, rfl⟩ := List.mem_map.mp member
  have valid := (List.mem_filter.mp selected).2
  obtain ⟨_, rowBound⟩ := (mem_boundaryRows_iff S a b).mp row
  have colBound := ((boundaryRowEquiv S a b rowBound).symm index).property.2
  change a + b + 2 * (b + index.val) ≤ S at colBound
  let moves := unpackPourMoves fuel cert.packed
  have reached := boundaryAffineInterval_sound S a b (b + index.val)
    (b + cert.low) (b + cert.high) cert.emptyVessel moves valid (by omega) (by omega) (by omega)
  have lengthBound : moves.length ≤ fuel := unpackPourMoves_length fuel cert.packed
  have larger (n : ℕ) : canEmptyWithin (moves.length + n)
      ![a, b, b + index.val, S - a - b - (b + index.val)] := by
    induction n with
    | zero => exact reached
    | succ n ih => exact canEmptyWithin_succ ih
  have full := larger (fuel - moves.length)
  rwa [Nat.add_sub_of_le lengthBound] at full

end OMA.S_oeis_a383586
namespace OMA.S_oeis_a383586

theorem depthSixRow_one_156 (index : Fin (boundaryRowWidth 472 1 156)) :
    canEmptyWithin 6 ![1, 156, 156 + index.val, 472 - 1 - 156 - (156 + index.val)] := by
  exact rowIntervalCover_sound 472 1 156 6
    [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x62, 2⟩] (by decide) index (by decide)

end OMA.S_oeis_a383586
namespace OMA.S_oeis_a383586

private def restrictAffineNonneg (bounds : ℤ × ℤ) (f : AffineAmount) : ℤ × ℤ :=
  if 0 < f.1 then (max bounds.1 (-(f.2 / f.1)), bounds.2)
  else if f.1 < 0 then (bounds.1, min bounds.2 (f.2 / (-f.1)))
  else if f.2 < 0 then (1, 0)
  else bounds

def inferRowInterval (S a b fuel packed : ℕ) (emptyVessel : Fin 4) :
    Option RowIntervalSequence := do
  let moves := unpackPourMoves fuel packed
  let (gaps, last) ← affinePourConstraints (boundaryAffineAmounts S a b) emptyVessel moves
  let upper : ℕ := (S - a - b) / 2
  let (lo, hi) := (last :: (-last.1, -last.2) :: gaps).foldl restrictAffineNonneg
    ((b : ℤ), (upper : ℤ))
  if (b : ℤ) ≤ lo ∧ lo ≤ hi ∧ hi ≤ (upper : ℤ) then
    some ⟨(lo - b).toNat, (hi - b).toNat, packed, emptyVessel⟩
  else none

def inferredRowCover (S a b fuel : ℕ) (paths : List (ℕ × Fin 4)) : Bool :=
  rowIntervalCover S a b fuel (paths.filterMap fun (packed, emptyVessel) =>
    inferRowInterval S a b fuel packed emptyVessel)

theorem inferredRowCover_sound (S a b fuel : ℕ) (paths : List (ℕ × Fin 4))
    (row : (a, b) ∈ boundaryRows S) (index : Fin (boundaryRowWidth S a b))
    (checked : inferredRowCover S a b fuel paths = true) :
    canEmptyWithin fuel ![a, b, b + index.val, S - a - b - (b + index.val)] :=
  rowIntervalCover_sound S a b fuel _ row index checked

theorem depthSixRow_one_156_inferred (index : Fin (boundaryRowWidth 472 1 156)) :
    canEmptyWithin 6 ![1, 156, 156 + index.val, 472 - 1 - 156 - (156 + index.val)] := by
  exact inferredRowCover_sound 472 1 156 6 [(0x6, 2), (0x62, 2)]
    (by decide) index (by decide)

end OMA.S_oeis_a383586
namespace OMA.S_oeis_a383586

def affineEndpointsCheck (gaps : List AffineAmount) (last : AffineAmount) (lo hi : ℤ) : Bool :=
  gaps.all (fun f => decide (0 ≤ affineAmountAt lo f ∧ 0 ≤ affineAmountAt hi f)) &&
    decide (affineAmountAt lo last = 0 ∧ affineAmountAt hi last = 0)

def inferCheckedRowInterval (S a b fuel packed : ℕ) (emptyVessel : Fin 4) :
    Option RowIntervalSequence :=
  match affinePourConstraints (boundaryAffineAmounts S a b) emptyVessel
      (unpackPourMoves fuel packed) with
  | none => none
  | some (gaps, last) =>
    let upper : ℕ := (S - a - b) / 2
    let (lo, hi) := (last :: (-last.1, -last.2) :: gaps).foldl restrictAffineNonneg
      ((b : ℤ), (upper : ℤ))
    if (b : ℤ) ≤ lo ∧ lo ≤ hi ∧ hi ≤ (upper : ℤ) then
      let low := (lo - b).toNat
      let high := (hi - b).toNat
      if affineEndpointsCheck gaps last ((b + low : ℕ) : ℤ) ((b + high : ℕ) : ℤ) then
        some ⟨low, high, packed, emptyVessel⟩
      else none
    else none

theorem inferCheckedRowInterval_valid (S a b fuel packed : ℕ) (emptyVessel : Fin 4)
    (cert : RowIntervalSequence)
    (found : inferCheckedRowInterval S a b fuel packed emptyVessel = some cert) :
    rowIntervalSequenceCheck S a b fuel cert = true := by
  unfold inferCheckedRowInterval at found
  cases h : affinePourConstraints (boundaryAffineAmounts S a b) emptyVessel
      (unpackPourMoves fuel packed) with
  | none => simp [h] at found
  | some result =>
    obtain ⟨gaps, last⟩ := result
    simp only [h] at found
    split at found
    · split at found
      · rename_i checked
        have eq := Option.some.inj found
        subst cert
        simpa [rowIntervalSequenceCheck, affineReplayIntervalCheck, affineEndpointsCheck, h] using checked
      · contradiction
    · contradiction


def inferredRowCoverSinglePass (S a b fuel : ℕ) (paths : List (ℕ × Fin 4)) : Bool :=
  let certs := paths.filterMap fun (packed, emptyVessel) =>
    inferCheckedRowInterval S a b fuel packed emptyVessel
  let width := boundaryRowWidth S a b
  decide (intervalCoverMask width (certs.map fun cert => (cert.low, cert.high)) =
    BitVec.allOnes width)

theorem inferredRowCoverSinglePass_sound (S a b fuel : ℕ) (paths : List (ℕ × Fin 4))
    (row : (a, b) ∈ boundaryRows S) (index : Fin (boundaryRowWidth S a b))
    (checked : inferredRowCoverSinglePass S a b fuel paths = true) :
    canEmptyWithin fuel ![a, b, b + index.val, S - a - b - (b + index.val)] := by
  let certs := paths.filterMap fun (packed, emptyVessel) =>
    inferCheckedRowInterval S a b fuel packed emptyVessel
  apply rowIntervalCover_sound S a b fuel certs row index
  have valid : certs.filter (rowIntervalSequenceCheck S a b fuel) = certs := by
    apply List.filter_eq_self.mpr
    intro cert member
    obtain ⟨⟨packed, emptyVessel⟩, _, found⟩ := List.mem_filterMap.mp member
    exact inferCheckedRowInterval_valid S a b fuel packed emptyVessel cert found
  unfold rowIntervalCover
  rw [valid]
  exact checked

end OMA.S_oeis_a383586
namespace OMA.S_oeis_a383586

def packedInferredPaths (dictionary : Array (Array ℕ)) (count packed : ℕ) :
    List (ℕ × Fin 4) :=
  (List.range count).map fun i =>
    let index := (packed >>> (12 * i)) % 4096
    let entry := (dictionary[index / 32]!)[index % 32]!
    (entry % 16777216, Fin.ofNat 4 (entry / 16777216))

def packedInferredFirstCheck (S a fuel : ℕ) (dictionary : Array (Array ℕ))
    (rows : Array (ℕ × ℕ)) : Bool :=
  (List.range' a ((S - a) / 3 + 1 - a)).all fun b =>
    let (count, packed) := rows[b - a]!
    inferredRowCover S a b fuel (packedInferredPaths dictionary count packed)

theorem packedInferredFirst_sound (S a b fuel : ℕ) (dictionary : Array (Array ℕ))
    (rows : Array (ℕ × ℕ)) (row : (a, b) ∈ boundaryRows S)
    (index : Fin (boundaryRowWidth S a b))
    (checked : packedInferredFirstCheck S a fuel dictionary rows = true) :
    canEmptyWithin fuel ![a, b, b + index.val, S - a - b - (b + index.val)] := by
  obtain ⟨ab, hrow⟩ := (mem_boundaryRows_iff S a b).mp row
  have hb : b ∈ List.range' a ((S - a) / 3 + 1 - a) :=
    List.mem_range'_1.mpr ⟨ab, by omega⟩
  have selected := List.all_eq_true.mp checked b hb
  exact inferredRowCover_sound S a b fuel _ row index selected

end OMA.S_oeis_a383586
namespace OMA.S_oeis_a383586

def packedInferredBlockCheck (S a fuel start : ℕ) (dictionary : Array (Array ℕ))
    (rows : Array (ℕ × ℕ)) : Bool :=
  (List.range' start rows.size).all fun b =>
    let (count, packed) := rows[b - start]!
    inferredRowCoverSinglePass S a b fuel (packedInferredPaths dictionary count packed)

theorem packedInferredBlock_sound (S a b fuel start : ℕ)
    (dictionary : Array (Array ℕ)) (rows : Array (ℕ × ℕ))
    (row : (a, b) ∈ boundaryRows S) (index : Fin (boundaryRowWidth S a b))
    (lower : start ≤ b) (upper : b < start + rows.size)
    (checked : packedInferredBlockCheck S a fuel start dictionary rows = true) :
    canEmptyWithin fuel ![a, b, b + index.val, S - a - b - (b + index.val)] := by
  have hb : b ∈ List.range' start rows.size := List.mem_range'_1.mpr ⟨lower, upper⟩
  exact inferredRowCoverSinglePass_sound S a b fuel _ row index (List.all_eq_true.mp checked b hb)

end OMA.S_oeis_a383586
namespace OMA.S_oeis_a383586

def boundaryRowsCovered (S fuel lo hi : ℕ) : Prop :=
  ∀ a b : ℕ, lo ≤ a → a ≤ hi → (a, b) ∈ boundaryRows S →
    ∀ index : Fin (boundaryRowWidth S a b),
      canEmptyWithin fuel ![a, b, b + index.val, S - a - b - (b + index.val)]

theorem depthSixUpper_of_ranges
    (first : boundaryRowsCovered 472 6 1 14)
    (second : boundaryRowsCovered 472 6 15 28)
    (third : boundaryRowsCovered 472 6 29 46)
    (fourth : boundaryRowsCovered 472 6 47 118) :
    diameterAtMost 472 6 := by
  rw [diameterAtMost_iff_boundaryRows]
  intro a b row index
  obtain ⟨ab, sumBound⟩ := (mem_boundaryRows_iff 472 a b).mp row
  have maxFirst : a ≤ 118 := by omega
  by_cases zero : a = 0
  · subst a
    exact Or.inl ⟨0, rfl⟩
  by_cases h14 : a ≤ 14
  · exact first a b (by omega) h14 row index
  by_cases h28 : a ≤ 28
  · exact second a b (by omega) h28 row index
  by_cases h46 : a ≤ 46
  · exact third a b (by omega) h46 row index
  · exact fourth a b (by omega) maxFirst row index

end OMA.S_oeis_a383586
