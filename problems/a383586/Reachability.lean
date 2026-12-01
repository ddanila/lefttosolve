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

/-- A word of the frontier contains precisely the current-layer states. -/
theorem packed_frontier_bit (low high : BitVec 64) (i : Fin 64) :
    (low &&& ~~~high).getLsbD i.val = true ↔
      low.getLsbD i.val = true ∧ high.getLsbD i.val = false := by
  simp [i.isLt, Bool.and_eq_true]

/-- Setting a high bit for an unseen state leaves the current frontier unchanged. -/
theorem packed_discover_frontier (low high mask : BitVec 64)
    (fresh : low &&& mask = 0) : low &&& ~~~(high ||| mask) = low &&& ~~~high := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hf := congrArg (fun w : BitVec 64 => w.getLsbD i) fresh
  simp only [BitVec.getLsbD_and] at hf
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or,
    hi, decide_true, Bool.true_and]
  cases hl : low.getLsbD i <;> cases hh : high.getLsbD i <;> cases hm : mask.getLsbD i <;>
    simp [hl, hm] at hf ⊢

/-- The layer transition keeps the reached set and makes the old next layer current. -/
theorem packed_promote (low high : BitVec 64) :
    ((low ||| high) ||| low = low ||| high) ∧
      ((low ||| high) &&& ~~~low = high &&& ~~~low) := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · simp only [BitVec.getLsbD_or]
    cases low.getLsbD i <;> cases high.getLsbD i <;> decide
  · simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or,
      hi, decide_true, Bool.true_and]
    cases low.getLsbD i <;> cases high.getLsbD i <;> decide

/-- A rank below the state count fits into the allocated 64-bit words. -/
theorem packed_address (rank count : ℕ) (h : rank < count) :
    rank / 64 < (count + 63) / 64 ∧ rank % 64 < 64 ∧
      64 * (rank / 64) + rank % 64 = rank := by
  omega

theorem packed_address_eq_iff (r s : ℕ) :
    r / 64 = s / 64 ∧ r % 64 = s % 64 ↔ r = s := by
  constructor
  · omega
  · intro h
    subst s
    exact ⟨rfl, rfl⟩

theorem packed_row_address (base width word bit : ℕ) (hb : bit < 64)
    (hfirst : base ≤ 64 * word + bit) (hlast : 64 * word + bit < base + width) :
    (64 * word + bit - base) < width ∧
      (base + (64 * word + bit - base)) / 64 = word ∧
      (base + (64 * word + bit - base)) % 64 = bit := by
  omega

def packedBit (words : Array (BitVec 64)) (rank : ℕ) (h : rank / 64 < words.size) : Bool :=
  words[rank / 64].getLsbD (rank % 64)

def packedInsert (words : Array (BitVec 64)) (rank : ℕ) (h : rank / 64 < words.size) :
    Array (BitVec 64) :=
  words.set (rank / 64) (words[rank / 64] ||| (1#64 <<< (rank % 64))) h

@[simp] theorem packedInsert_size (words : Array (BitVec 64)) (rank : ℕ)
    (h : rank / 64 < words.size) : (packedInsert words rank h).size = words.size := by
  simp [packedInsert]

theorem packedBit_insert (words : Array (BitVec 64)) (rank query : ℕ)
    (hr : rank / 64 < words.size) (hq : query / 64 < words.size) :
    packedBit (packedInsert words rank hr) query (by simpa using hq) =
      (packedBit words query hq || decide (query = rank)) := by
  by_cases hw : query / 64 = rank / 64
  · have hm : (1#64 <<< (rank % 64)).getLsbD (query % 64) =
        decide (query % 64 = rank % 64) := by
      by_cases h : query % 64 = rank % 64
      · simp [h, Nat.mod_lt]
      · simp [Nat.mod_lt, h]
        omega
    have he : (query % 64 = rank % 64) ↔ query = rank := by
      simpa [hw] using packed_address_eq_iff query rank
    unfold packedBit packedInsert
    simp [hw, hm, he]
  · have hn : query ≠ rank := fun h => hw (congrArg (· / 64) h)
    unfold packedBit packedInsert
    simp [Array.getElem_set, Ne.symm hw, hn]

def packedInsertMany (words : Array (BitVec 64)) : List ℕ → Array (BitVec 64)
  | [] => words
  | rank :: rest =>
    if h : rank / 64 < words.size then
      packedInsertMany (packedInsert words rank h) rest
    else
      packedInsertMany words rest

@[simp] theorem packedInsertMany_size (words : Array (BitVec 64)) (ranks : List ℕ) :
    (packedInsertMany words ranks).size = words.size := by
  induction ranks generalizing words with
  | nil => rfl
  | cons rank rest ih =>
    unfold packedInsertMany
    split <;> simp [ih]

theorem packedBit_insertMany (words : Array (BitVec 64)) (ranks : List ℕ) (query : ℕ)
    (hq : query / 64 < words.size) :
    packedBit (packedInsertMany words ranks) query (by simpa using hq) =
      (packedBit words query hq || decide (query ∈ ranks)) := by
  induction ranks generalizing words with
  | nil => simp [packedInsertMany]
  | cons rank rest ih =>
    unfold packedInsertMany
    split
    · rename_i h
      rw [ih (packedInsert words rank h) (by simpa using hq), packedBit_insert words rank query h hq]
      simp [List.mem_cons, Bool.or_assoc]
    · rename_i h
      have hne : query ≠ rank := by
        intro he
        subst rank
        exact h hq
      rw [ih words hq]
      simp [hne]

/-- Apply the discoveries from a snapshot of the frontier and promote the next layer. -/
def packedNextLow (low high : Array (BitVec 64)) (discoveries : List ℕ) :
    Array (BitVec 64) :=
  low.zipWith (· ||| ·) (packedInsertMany high discoveries)

theorem packedNextLow_size (low high : Array (BitVec 64)) (discoveries : List ℕ)
    (hsize : low.size = high.size) :
    (packedNextLow low high discoveries).size = low.size := by
  simp [packedNextLow, hsize]

theorem packedNextLow_spec (low high : Array (BitVec 64)) (discoveries : List ℕ)
    (hsize : low.size = high.size) (rank : ℕ) (hr : rank / 64 < low.size) :
    packedBit (packedNextLow low high discoveries) rank
        (by rwa [packedNextLow_size low high discoveries hsize]) =
      (packedBit low rank hr ||
        (packedBit high rank (by rwa [← hsize]) || decide (rank ∈ discoveries))) := by
  have hh : rank / 64 < high.size := by rwa [← hsize]
  have hi := packedBit_insertMany high discoveries rank hh
  unfold packedBit at hi ⊢
  simp only [packedNextLow, Array.getElem_zipWith, BitVec.getLsbD_or]
  rw [hi]

theorem sortedReverseLayer_succ_succ (S d : ℕ) :
    sortedReverseLayer S (d + 1 + 1) =
      sortedReverseLayer S (d + 1) ∪
        {a | ∃ b ∈ sortedReverseLayer S (d + 1) \ sortedReverseLayer S d,
          ∃ i j : Fin 4, i ≠ j ∧ b i % 2 = 0 ∧
            a = predecessor b i j ∘ Tuple.sort (predecessor b i j)} := by
  ext a
  change
    (a ∈ sortedReverseLayer S (d + 1) ∨ ∃ b ∈ sortedReverseLayer S (d + 1),
      ∃ i j : Fin 4, i ≠ j ∧ b i % 2 = 0 ∧
        a = predecessor b i j ∘ Tuple.sort (predecessor b i j)) ↔ _
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff]
  constructor
  · rintro (ha | ⟨b, hb, i, j, distinct, even, he⟩)
    · exact Or.inl ha
    · by_cases older : b ∈ sortedReverseLayer S d
      · exact Or.inl (Or.inr ⟨b, older, i, j, distinct, even, he⟩)
      · exact Or.inr ⟨b, ⟨hb, older⟩, i, j, distinct, even, he⟩
  · rintro (ha | ⟨b, ⟨hb, _⟩, i, j, distinct, even, he⟩)
    · exact Or.inl ha
    · exact Or.inr ⟨b, hb, i, j, distinct, even, he⟩

def sortedPredecessors (b : State) : List State :=
  (List.finRange 4).flatMap fun i =>
    (List.finRange 4).filterMap fun j =>
      if i ≠ j ∧ b i % 2 = 0 then
        let a := predecessor b i j
        some (a ∘ Tuple.sort a)
      else none

theorem mem_sortedPredecessors_iff (a b : State) :
    a ∈ sortedPredecessors b ↔ ∃ i j : Fin 4,
      i ≠ j ∧ b i % 2 = 0 ∧
        a = predecessor b i j ∘ Tuple.sort (predecessor b i j) := by
  simp only [sortedPredecessors, List.mem_flatMap, List.mem_filterMap,
    List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, j, hj⟩
    split at hj
    · rename_i h
      exact ⟨i, j, h.1, h.2, (Option.some.inj hj).symm⟩
    · contradiction
  · rintro ⟨i, j, distinct, even, rfl⟩
    exact ⟨i, j, if_pos ⟨distinct, even⟩⟩

def boundaryZeroStates (S : ℕ) : List State :=
  (List.range (S / 3 + 1)).flatMap fun b =>
    (List.range' b (boundaryRowWidth S 0 b)).map fun c => ![0, b, c, S - b - c]

theorem mem_boundaryZeroStates_iff (S : ℕ) (a : State) :
    a ∈ boundaryZeroStates S ↔ Monotone a ∧ total a = S ∧ hasZero a := by
  simp only [boundaryZeroStates, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_range'_1, boundaryRowWidth, Nat.sub_zero]
  constructor
  · rintro ⟨b, hb, c, ⟨hbc, hc⟩, rfl⟩
    refine ⟨?_, ?_, ⟨0, rfl⟩⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all <;> omega
    · simp [total, Fin.sum_univ_succ]
      omega
  · rintro ⟨hsort, hsum, i, hi⟩
    have hz : a 0 = 0 := by
      have := hsort (Fin.zero_le i)
      omega
    have hbc := hsort (show (1 : Fin 4) ≤ 2 by decide)
    have hcd := hsort (show (2 : Fin 4) ≤ 3 by decide)
    have hs : a 1 + a 2 + a 3 = S := by
      simpa [total, Fin.sum_univ_four, hz, add_assoc] using hsum
    refine ⟨a 1, by omega, a 2, ⟨hbc, by omega⟩, ?_⟩
    funext j
    fin_cases j <;> simp [hz]
    omega

def reverseStates (S : ℕ) : ℕ → List State
  | 0 => boundaryZeroStates S
  | d + 1 =>
    let reached := reverseStates S d
    reached ++ reached.flatMap sortedPredecessors

theorem mem_reverseStates_iff (S d : ℕ) (a : State) :
    a ∈ reverseStates S d ↔ a ∈ sortedReverseLayer S d := by
  induction d generalizing a with
  | zero => exact mem_boundaryZeroStates_iff S a
  | succ d ih =>
    simp only [reverseStates, List.mem_append, List.mem_flatMap,
      ih, mem_sortedPredecessors_iff, sortedReverseLayer, Set.mem_union, Set.mem_ofPred_eq]

def boundaryCheck (S d : ℕ) : Bool :=
  (boundaryRows S).all fun (a, b) =>
    (List.finRange (boundaryRowWidth S a b)).all fun j =>
      canEmptyCheck d ![a, b, b + j.val, S - a - b - (b + j.val)]

theorem boundaryCheck_spec (S d : ℕ) :
    boundaryCheck S d = true ↔ diameterAtMost S d := by
  rw [diameterAtMost_iff_boundaryRows]
  simp [boundaryCheck, List.all_eq_true, canEmptyCheck_spec]

theorem exactBoundary (S d : ℕ) (upper : diameterAtMost S (d + 1))
    (lower : ¬ diameterAtMost S d) : hasDiameter S (d + 1) := by
  refine ⟨upper, fun e he h => lower ?_⟩
  intro a ha
  have grow (n : ℕ) : canEmptyWithin (e + n) a := by
    induction n with
    | zero => exact h a ha
    | succ n ih => exact canEmptyWithin_succ ih
  simpa [Nat.add_sub_of_le (show e ≤ d by omega)] using grow (d - e)

theorem diameter_nine_one : hasDiameter 9 1 := by
  apply exactBoundary
  · exact (boundaryCheck_spec 9 1).mp (by decide)
  · intro h
    have reach := h ![1, 2, 3, 3] (by decide)
    exact (by decide : canEmptyCheck 0 ![1, 2, 3, 3] ≠ true)
      ((canEmptyCheck_spec _ _).mpr reach)

theorem diameter_nineteen_two : hasDiameter 19 2 := by
  apply exactBoundary
  · exact (boundaryCheck_spec 19 2).mp (by decide)
  · intro h
    have reach := h ![1, 2, 4, 12] (by decide)
    exact (by decide : canEmptyCheck 1 ![1, 2, 4, 12] ≠ true)
      ((canEmptyCheck_spec _ _).mpr reach)

theorem lastDiameter_zero :
    hasDiameter 3 0 ∧ ∀ S : ℕ, 3 < S → ¬ hasDiameter S 0 := by
  constructor
  · exact ⟨(boundaryCheck_spec 3 0).mp (by decide), fun e he => by omega⟩
  · intro S hs h
    let a : State := ![1, 1, 1, S - 3]
    have hsum : total a = S := by
      simp [a, total, Fin.sum_univ_four]
      omega
    obtain ⟨i, hi⟩ := h.1 a hsum
    fin_cases i <;> simp [a] at hi
    omega

theorem lastDiameter_one :
    hasDiameter 9 1 ∧ ∀ S : ℕ, 9 < S → ¬ hasDiameter S 1 := by
  refine ⟨diameter_nine_one, ?_⟩
  intro S hs h
  let a : State := ![1, 2, 3, S - 6]
  have hsum : total a = S := by
    simp [a, total, Fin.sum_univ_four]
    omega
  have positive (i : Fin 4) : 0 < a i := by
    fin_cases i <;> simp [a]
    omega
  have distinct : Function.Injective a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢ <;> omega
  obtain ⟨i, hi⟩ | ⟨b, ⟨i, j, hne, hle, rfl⟩, k, hk⟩ := h.1 a hsum
  · exact (Nat.ne_of_gt (positive i)) hi
  · by_cases hkj : k = j
    · subst k
      simp at hk
      exact hne (distinct (by omega))
    · by_cases hki : k = i
      · subst k
        simp [Function.update_of_ne hkj, Nat.ne_of_gt (positive i)] at hk
      · simp [Function.update_of_ne hkj, Function.update_of_ne hki,
          Nat.ne_of_gt (positive k)] at hk

theorem one_move_obstruction (a : State) (positive : ∀ i, 0 < a i)
    (distinct : Function.Injective a) : ¬ canEmptyWithin 1 a := by
  rintro (⟨i, hi⟩ | ⟨b, ⟨i, j, hne, hle, rfl⟩, k, hk⟩)
  · exact (Nat.ne_of_gt (positive i)) hi
  · by_cases hkj : k = j
    · subst k
      simp at hk
      exact hne (distinct (by omega))
    · by_cases hki : k = i
      · subst k
        simp [Function.update_of_ne hkj, Nat.ne_of_gt (positive i)] at hk
      · simp [Function.update_of_ne hkj, Function.update_of_ne hki,
          Nat.ne_of_gt (positive k)] at hk

set_option maxHeartbeats 1500000 in
theorem depthTwoTail (S : ℕ) (hs : 33 < S) : ¬ diameterAtMost S 2 := by
  intro upper
  let a : State := ![1, 4, 7, S - 12]
  have hsum : total a = S := by
    simp [a, total, Fin.sum_univ_four]
    omega
  obtain ⟨k, hk⟩ | ⟨b, ⟨i, j, distinct, ordered, rfl⟩, reach⟩ := upper a hsum
  · fin_cases k <;> simp [a] at hk
    omega
  · apply one_move_obstruction _ _ _ reach
    all_goals clear reach upper hsum
    · intro k
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp_all [a] <;> omega
    · intro k l he
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp_all [a] <;> omega

theorem lastDiameter_two :
    hasDiameter 19 2 ∧ ∀ S : ℕ, 19 < S → ¬ hasDiameter S 2 := by
  refine ⟨diameter_nineteen_two, ?_⟩
  intro S hs h
  by_cases tail : 33 < S
  · exact depthTwoTail S tail h.1
  have obstruct (a : State) (hsum : total a = S) (hn : canEmptyCheck 2 a = false) : False := by
    have reach := (canEmptyCheck_spec 2 a).mpr (h.1 a hsum)
    simp [hn] at reach
  interval_cases S <;> first
  | exact obstruct ![1, 4, 6, 9] (by decide) (by decide)
  | exact obstruct ![1, 4, 7, 9] (by decide) (by decide)
  | exact obstruct ![1, 4, 6, 11] (by decide) (by decide)
  | exact obstruct ![2, 3, 7, 11] (by decide) (by decide)
  | exact obstruct ![1, 4, 6, 13] (by decide) (by decide)
  | exact obstruct ![1, 4, 6, 14] (by decide) (by decide)
  | exact obstruct ![1, 4, 6, 15] (by decide) (by decide)
  | exact obstruct ![1, 4, 6, 16] (by decide) (by decide)

  | exact obstruct ![1, 4, 6, 17] (by decide) (by decide)
  | exact obstruct ![1, 4, 7, 17] (by decide) (by decide)
  | exact obstruct ![1, 4, 6, 19] (by decide) (by decide)
  | exact obstruct ![1, 4, 6, 20] (by decide) (by decide)
  | exact obstruct ![1, 4, 6, 21] (by decide) (by decide)
  | exact obstruct ![1, 4, 6, 22] (by decide) (by decide)
theorem not_diameterAtMost_of_check (S d : ℕ) (a : State)
    (hs : total a = S) (hn : canEmptyCheck d a = false) : ¬ diameterAtMost S d := by
  intro upper
  have reach := (canEmptyCheck_spec d a).mpr (upper a hs)
  simp [hn] at reach

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem diameter_thirtyNine_three : hasDiameter 39 3 := by
  apply exactBoundary
  · exact (boundaryCheck_spec 39 3).mp (by decide)
  · exact not_diameterAtMost_of_check 39 2 ![1, 4, 6, 28] (by decide) (by decide)

/-- A strictly largest vessel can only be a donor in a move that touches it.
It remains positive, and each other vessel grows by at most a factor of two. -/
theorem dominant_pour {a b : State} (large : Fin 4)
    (dominates : ∀ i, i ≠ large → a i < a large)
    (positive : 0 < a large) (move : pour a b) :
    0 < b large ∧ (∀ i, i ≠ large → b i ≤ 2 * a i) ∧
      (b large = a large ∨ ∃ i, i ≠ large ∧
        b large = a large - a i ∧ b i = 2 * a i) := by
  obtain ⟨i, j, distinct, ordered, rfl⟩ := move
  have hi : i ≠ large := by
    intro he
    subst i
    exact (Nat.not_lt_of_ge ordered) (dominates j (Ne.symm distinct))
  refine ⟨?_, ?_, ?_⟩
  · by_cases hj : j = large
    · subst j
      simpa using Nat.sub_pos_of_lt (dominates i distinct)
    · simpa [Function.update_of_ne (Ne.symm hj), Function.update_of_ne (Ne.symm hi)]
        using positive
  · intro k _
    by_cases hj : k = j
    · subst k
      simp
      omega
    · by_cases hk : k = i
      · subst k
        simp [Function.update_of_ne hj]
      · simp [Function.update_of_ne hj, Function.update_of_ne hk]
        omega
  · by_cases hj : j = large
    · subst j
      exact Or.inr ⟨i, hi, by simp, by simp [Function.update_of_ne distinct]⟩
    · exact Or.inl (by simp [Function.update_of_ne (Ne.symm hj),
        Function.update_of_ne (Ne.symm hi)])

theorem dominant_pour_budget {a b : State} (large : Fin 4) (m budget : ℕ)
    (small : ∀ i, i ≠ large → a i ≤ m)
    (reserve : (2 * budget + 1) * m < a large) (move : pour a b) :
    (∀ i, i ≠ large → b i ≤ 2 * m) ∧ budget * (2 * m) < b large := by
  have reserve' : budget * (2 * m) + m < a large := by
    convert reserve using 1
    ring
  have dominates (i : Fin 4) (hi : i ≠ large) : a i < a large := by
    have := small i hi
    omega
  obtain ⟨_, growth, stays | ⟨i, hi, donates, _⟩⟩ :=
    dominant_pour large dominates (by omega) move
  · exact ⟨fun i hi => (growth i hi).trans (Nat.mul_le_mul_left 2 (small i hi)),
      by omega⟩
  · exact ⟨fun j hj => (growth j hj).trans (Nat.mul_le_mul_left 2 (small j hj)),
      by have := small i hi; omega⟩

/-- In the auxiliary game, a designated donor can supply any smaller vessel. -/
def auxiliarySafe (large : Fin 4) : ℕ → State → Prop
  | 0, a => ∀ i, i ≠ large → 0 < a i
  | d + 1, a => (∀ i, i ≠ large → 0 < a i) ∧
      ∀ i j : Fin 4, i ≠ large → i ≠ j → (j = large ∨ a i ≤ a j) →
        auxiliarySafe large d
          (Function.update (Function.update a i (2 * a i)) j (a j - a i))

def reserveFactor : ℕ → ℕ
  | 0 => 0
  | d + 1 => 2 * reserveFactor d + 1

theorem auxiliarySafe_blocks (large : Fin 4) (d m : ℕ) (a : State)
    (small : ∀ i, i ≠ large → a i ≤ m)
    (reserve : reserveFactor d * m < a large)
    (safe : auxiliarySafe large d a) : ¬ canEmptyWithin d a := by
  induction d generalizing a m with
  | zero =>
    rintro ⟨i, hi⟩
    by_cases h : i = large
    · subst i
      omega
    · exact (Nat.ne_of_gt (safe i h)) hi
  | succ d ih =>
    rw [reserveFactor] at reserve
    rintro (⟨i, hi⟩ | ⟨b, move, reach⟩)
    · by_cases h : i = large
      · subst i
        omega
      · exact (Nat.ne_of_gt (safe.1 i h)) hi
    · obtain ⟨growth, remaining⟩ := dominant_pour_budget large m (reserveFactor d)
        small reserve move
      obtain ⟨i, j, distinct, ordered, rfl⟩ := move
      have hi : i ≠ large := by
        intro he
        subst i
        have := small j (Ne.symm distinct)
        have hm : m ≤ (2 * reserveFactor d + 1) * m := by
          calc
            m = 1 * m := by simp
            _ ≤ _ := Nat.mul_le_mul_right m (by omega)
        omega
      exact ih (2 * m) _ growth remaining (safe.2 i j hi distinct (Or.inr ordered)) reach

theorem auxiliarySafe_congr (large : Fin 4) (d : ℕ) {a b : State}
    (same : ∀ i, i ≠ large → a i = b i) :
    auxiliarySafe large d a → auxiliarySafe large d b := by
  induction d generalizing a b with
  | zero =>
    intro safe i hi
    rw [← same i hi]
    exact safe i hi
  | succ d ih =>
    intro safe
    refine ⟨fun i hi => (same i hi) ▸ safe.1 i hi, ?_⟩
    intro i j hi distinct legal
    have allowed : j = large ∨ a i ≤ a j := by
      by_cases hj : j = large
      · exact Or.inl hj
      · simpa [hj, same i hi, same j hj] using legal
    apply ih _ (safe.2 i j hi distinct allowed)
    intro k hk
    by_cases kj : k = j
    · subst k
      simp [same i hi, same j hk]
    · by_cases ki : k = i
      · subst k
        simp [Function.update_of_ne distinct, same i hi]
      · simp [Function.update_of_ne kj, Function.update_of_ne ki, same k hk]

def auxiliaryCheck (large : Fin 4) : ℕ → State → Bool
  | 0, a => (List.finRange 4).all fun i => decide (i ≠ large → 0 < a i)
  | d + 1, a =>
    ((List.finRange 4).all fun i => decide (i ≠ large → 0 < a i)) &&
      (List.finRange 4).all fun i => (List.finRange 4).all fun j =>
        if i ≠ large ∧ i ≠ j ∧ (j = large ∨ a i ≤ a j) then
          auxiliaryCheck large d
            (Function.update (Function.update a i (2 * a i)) j (a j - a i))
        else true

theorem auxiliaryCheck_spec (large : Fin 4) (d : ℕ) (a : State) :
    auxiliaryCheck large d a = true ↔ auxiliarySafe large d a := by
  induction d generalizing a with
  | zero => simp [auxiliaryCheck, auxiliarySafe, List.all_eq_true]; grind
  | succ d ih =>
    simp [auxiliaryCheck, auxiliarySafe, List.all_eq_true, ih]
    grind

theorem depthThreeTail (S : ℕ) (hs : 315 < S) : ¬ diameterAtMost S 3 := by
  intro upper
  let a : State := ![4, 7, 38, S - 49]
  have sum_eq : total a = S := by
    simp [a, total, Fin.sum_univ_four]
    omega
  have safe : auxiliarySafe 3 3 a := by
    apply auxiliarySafe_congr 3 3 (a := ![4, 7, 38, 0])
    · intro i hi
      fin_cases i <;> simp_all [a]
    · exact (auxiliaryCheck_spec 3 3 _).mp (by decide)
  apply auxiliarySafe_blocks 3 3 38 a _ _ safe (upper a sum_eq)
  · intro i hi
    fin_cases i <;> simp_all [a]
  · change 266 < S - 49
    omega

theorem depthThreeShortTail (S : ℕ) (hs : 95 < S) : ¬ diameterAtMost S 3 := by
  intro upper
  let a : State := ![7, 8, 10, S - 25]
  have sum_eq : total a = S := by
    simp [a, total, Fin.sum_univ_four]
    omega
  have safe : auxiliarySafe 3 3 a := by
    apply auxiliarySafe_congr 3 3 (a := ![7, 8, 10, 0])
    · intro i hi
      fin_cases i <;> simp_all [a]
    · exact (auxiliaryCheck_spec 3 3 _).mp (by decide)
  apply auxiliarySafe_blocks 3 3 10 a _ _ safe (upper a sum_eq)
  · intro i hi
    fin_cases i <;> simp_all [a]
  · change 70 < S - 25
    omega

def depthThreeWitness (S : ℕ) : State :=
  let (a, b, c) := match S with
    | 42 => (5, 9, 11)
    | 43 => (1, 9, 13)
    | 44 => (1, 9, 14)
    | 45 => (1, 9, 14)
    | 46 => (1, 11, 15)
    | 47 => (1, 10, 14)
    | 51 => (1, 11, 15)
    | 53 => (1, 9, 14)
    | 56 => (1, 9, 13)
    | 58 => (1, 9, 14)
    | 59 => (5, 9, 11)
    | 60 => (1, 9, 13)
    | 61 => (5, 9, 11)
    | 62 => (5, 9, 11)
    | 69 => (5, 9, 11)
    | 70 => (5, 9, 11)
    | 78 => (5, 9, 11)
    | _ => (1, 8, 13)
  ![a, b, c, S - a - b - c]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem depthThreeGap (S : ℕ) (hlo : 40 ≤ S) (hhi : S ≤ 95) :
    ¬ diameterAtMost S 3 := by
  have checked :
      (List.range' 40 56).all (fun n =>
        decide (total (depthThreeWitness n) = n) && !canEmptyCheck 3 (depthThreeWitness n)) =
        true := by decide
  have hmem : S ∈ List.range' 40 56 := List.mem_range'_1.mpr ⟨hlo, by omega⟩
  have result := List.all_eq_true.mp checked S hmem
  simp at result
  exact not_diameterAtMost_of_check S 3 _ result.1 result.2

theorem lastDiameter_three :
    hasDiameter 39 3 ∧ ∀ S : ℕ, 39 < S → ¬ hasDiameter S 3 := by
  refine ⟨diameter_thirtyNine_three, ?_⟩
  intro S hs h
  by_cases tail : 95 < S
  · exact depthThreeShortTail S tail h.1
  · exact depthThreeGap S (by omega) (by omega) h.1

theorem auxiliaryTail (d x y z S m : ℕ) (hx : x ≤ m) (hy : y ≤ m) (hz : z ≤ m)
    (reserve : x + y + z + reserveFactor d * m < S)
    (safe : auxiliarySafe 3 d ![x, y, z, 0]) : ¬ diameterAtMost S d := by
  intro upper
  let a : State := ![x, y, z, S - x - y - z]
  have sum_eq : total a = S := by
    simp [a, total, Fin.sum_univ_four]
    omega
  have ha : auxiliarySafe 3 d a := by
    apply auxiliarySafe_congr 3 d _ safe
    intro i hi
    fin_cases i <;> simp_all [a]
  apply auxiliarySafe_blocks 3 d m a _ _ ha (upper a sum_eq)
  · intro i hi
    fin_cases i <;> simp_all [a]
  · change reserveFactor d * m < S - x - y - z
    omega

theorem depthFourTail (S : ℕ) (hs : 315 < S) : ¬ diameterAtMost S 4 :=
  auxiliaryTail 4 10 17 18 S 18 (by decide) (by decide) (by decide) hs
    ((auxiliaryCheck_spec 3 4 _).mp (by decide))

theorem depthFourLower : ¬ diameterAtMost 86 3 :=
  not_diameterAtMost_of_check 86 3 ![1, 8, 13, 64] (by decide) (by decide)

theorem canEmptyWithin_one_iff (a : State) :
    canEmptyWithin 1 a ↔ hasZero a ∨ ∃ i j : Fin 4, i ≠ j ∧ a i = a j := by
  constructor
  · intro reach
    by_cases hz : hasZero a
    · exact Or.inl hz
    · right
      by_contra he
      apply one_move_obstruction a _ _ reach
      · intro i
        exact Nat.pos_of_ne_zero fun eq => hz ⟨i, eq⟩
      · intro i j eq
        by_contra hne
        exact he ⟨i, j, hne, eq⟩
  · rintro (zero | ⟨i, j, distinct, eq⟩)
    · exact Or.inl zero
    · refine Or.inr ⟨_, ⟨i, j, distinct, le_of_eq eq, rfl⟩, j, ?_⟩
      simp [eq]

def oneMoveCheck (a : State) : Bool :=
  let w := a 0
  let x := a 1
  let y := a 2
  let z := a 3
  (w == 0) || (x == 0) || (y == 0) || (z == 0) ||
    (w == x) || (w == y) || (w == z) || (x == y) || (x == z) || (y == z)

theorem oneMoveCheck_spec (a : State) : oneMoveCheck a = true ↔ canEmptyWithin 1 a := by
  rw [canEmptyWithin_one_iff]
  simp only [oneMoveCheck, Bool.or_eq_true, beq_iff_eq, hasZero]
  constructor
  · intro h
    rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
    · exact Or.inl ⟨0, h⟩
    · exact Or.inl ⟨1, h⟩
    · exact Or.inl ⟨2, h⟩
    · exact Or.inl ⟨3, h⟩
    · exact Or.inr ⟨0, 1, by decide, h⟩
    · exact Or.inr ⟨0, 2, by decide, h⟩
    · exact Or.inr ⟨0, 3, by decide, h⟩
    · exact Or.inr ⟨1, 2, by decide, h⟩
    · exact Or.inr ⟨1, 3, by decide, h⟩
    · exact Or.inr ⟨2, 3, by decide, h⟩
  · rintro (⟨i, h⟩ | ⟨i, j, distinct, h⟩)
    · fin_cases i <;> tauto
    · fin_cases i <;> fin_cases j <;> simp_all

def canEmptyCheckFast : ℕ → State → Bool
  | 0, a => decide (∃ i : Fin 4, a i = 0)
  | 1, a => oneMoveCheck a
  | d + 2, a =>
    decide (∃ i : Fin 4, a i = 0) ||
      (List.finRange 4).any fun i =>
        (List.finRange 4).any fun j =>
          decide (i ≠ j ∧ a i ≤ a j) &&
            canEmptyCheckFast (d + 1)
              (Function.update (Function.update a i (2 * a i)) j (a j - a i))

theorem canEmptyCheckFast_spec (d : ℕ) (a : State) :
    canEmptyCheckFast d a = true ↔ canEmptyWithin d a := by
  induction d generalizing a with
  | zero => simp [canEmptyCheckFast, canEmptyWithin, hasZero]
  | succ d ih =>
    cases d with
    | zero => exact oneMoveCheck_spec a
    | succ d =>
      simp only [canEmptyCheckFast, canEmptyWithin, hasZero, Bool.or_eq_true,
        decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and,
        Bool.and_eq_true, ih, pour]
      constructor
      · rintro (zero | ⟨i, j, legal, reachable⟩)
        · exact Or.inl zero
        · exact Or.inr ⟨_, ⟨i, j, legal.1, legal.2, rfl⟩, reachable⟩
      · rintro (zero | ⟨b, ⟨i, j, distinct, ordered, rfl⟩, reachable⟩)
        · exact Or.inl zero
        · exact Or.inr ⟨i, j, ⟨distinct, ordered⟩, reachable⟩

theorem depthFiveTail (S : ℕ) (hs : 900 < S) : ¬ diameterAtMost S 5 :=
  auxiliaryTail 5 13 23 27 S 27 (by decide) (by decide) (by decide) hs
    ((auxiliaryCheck_spec 3 5 _).mp (by decide))

theorem depthFiveLower : ¬ diameterAtMost 204 4 := by
  intro upper
  have reached := upper ![1, 16, 36, 151] (by decide)
  exact (by decide : canEmptyCheckFast 4 ![1, 16, 36, 151] ≠ true)
    ((canEmptyCheckFast_spec _ _).mpr reached)

theorem depthSixLower : ¬ diameterAtMost 472 5 := by
  intro upper
  have reached := upper ![31, 37, 133, 271] (by decide)
  exact (by decide +kernel : canEmptyCheckFast 5 ![31, 37, 133, 271] ≠ true)
    ((canEmptyCheckFast_spec _ _).mpr reached)

def depthFourWitness (S : ℕ) : State :=
  let families : Array (ℕ × ℕ × ℕ) := #[(7, 19, 29), (1, 17, 29), (7, 11, 27), (1, 18, 29), (1, 22, 30), (1, 22, 31), (1, 18, 26), (1, 19, 31), (1, 20, 32), (2, 13, 34), (1, 20, 35), (1, 21, 34), (1, 16, 36)]
  let familyIndices : Array ℕ := #[
    0, 1, 2, 3, 3, 4, 5, 0, 6, 7, 7, 8, 9, 8, 9, 1, 1, 1, 10, 1, 11, 9, 2, 2,
    0, 1, 9, 7, 1, 7, 2, 8, 3, 3, 3, 8, 2, 2, 2, 12, 3, 2, 11, 1, 0, 5, 5, 2,
    2, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 2, 0, 3, 6, 0, 0, 0, 1, 1, 0, 2, 0, 0,
    3, 1, 2, 1, 2, 0, 0, 0, 2, 2, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 3, 0, 1, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0,
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let (a, b, c) := families[familyIndices[S - 87]!]!
  ![a, b, c, S - a - b - c]

def depthFourRangeCheck (start length : ℕ) : Bool :=
  (List.range' start length).all fun n =>
    decide (total (depthFourWitness n) = n) && !canEmptyCheckFast 4 (depthFourWitness n)

theorem depthFourRange_sound (start length S : ℕ) (checked : depthFourRangeCheck start length = true)
    (lo : start ≤ S) (hi : S < start + length) : ¬ diameterAtMost S 4 := by
  have result := List.all_eq_true.mp checked S (List.mem_range'_1.mpr ⟨lo, hi⟩)
  simp at result
  intro upper
  have reach := (canEmptyCheckFast_spec 4 _).mpr (upper _ result.1)
  simp [result.2] at reach

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_87 : depthFourRangeCheck 87 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_95 : depthFourRangeCheck 95 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_103 : depthFourRangeCheck 103 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_111 : depthFourRangeCheck 111 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_119 : depthFourRangeCheck 119 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_127 : depthFourRangeCheck 127 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_135 : depthFourRangeCheck 135 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_143 : depthFourRangeCheck 143 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_151 : depthFourRangeCheck 151 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_159 : depthFourRangeCheck 159 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_167 : depthFourRangeCheck 167 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_175 : depthFourRangeCheck 175 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_183 : depthFourRangeCheck 183 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_191 : depthFourRangeCheck 191 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_199 : depthFourRangeCheck 199 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_207 : depthFourRangeCheck 207 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_215 : depthFourRangeCheck 215 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_223 : depthFourRangeCheck 223 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_231 : depthFourRangeCheck 231 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_239 : depthFourRangeCheck 239 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_247 : depthFourRangeCheck 247 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_255 : depthFourRangeCheck 255 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_263 : depthFourRangeCheck 263 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_271 : depthFourRangeCheck 271 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_279 : depthFourRangeCheck 279 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_287 : depthFourRangeCheck 287 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_295 : depthFourRangeCheck 295 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_303 : depthFourRangeCheck 303 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourRange_311 : depthFourRangeCheck 311 5 = true := by decide

theorem depthFourGap (S : ℕ) (hlo : 87 ≤ S) (hhi : S ≤ 315) :
    ¬ diameterAtMost S 4 := by
  by_cases h : S < 95
  · exact depthFourRange_sound 87 8 S depthFourRange_87 (by omega) h
  by_cases h : S < 103
  · exact depthFourRange_sound 95 8 S depthFourRange_95 (by omega) h
  by_cases h : S < 111
  · exact depthFourRange_sound 103 8 S depthFourRange_103 (by omega) h
  by_cases h : S < 119
  · exact depthFourRange_sound 111 8 S depthFourRange_111 (by omega) h
  by_cases h : S < 127
  · exact depthFourRange_sound 119 8 S depthFourRange_119 (by omega) h
  by_cases h : S < 135
  · exact depthFourRange_sound 127 8 S depthFourRange_127 (by omega) h
  by_cases h : S < 143
  · exact depthFourRange_sound 135 8 S depthFourRange_135 (by omega) h
  by_cases h : S < 151
  · exact depthFourRange_sound 143 8 S depthFourRange_143 (by omega) h
  by_cases h : S < 159
  · exact depthFourRange_sound 151 8 S depthFourRange_151 (by omega) h
  by_cases h : S < 167
  · exact depthFourRange_sound 159 8 S depthFourRange_159 (by omega) h
  by_cases h : S < 175
  · exact depthFourRange_sound 167 8 S depthFourRange_167 (by omega) h
  by_cases h : S < 183
  · exact depthFourRange_sound 175 8 S depthFourRange_175 (by omega) h
  by_cases h : S < 191
  · exact depthFourRange_sound 183 8 S depthFourRange_183 (by omega) h
  by_cases h : S < 199
  · exact depthFourRange_sound 191 8 S depthFourRange_191 (by omega) h
  by_cases h : S < 207
  · exact depthFourRange_sound 199 8 S depthFourRange_199 (by omega) h
  by_cases h : S < 215
  · exact depthFourRange_sound 207 8 S depthFourRange_207 (by omega) h
  by_cases h : S < 223
  · exact depthFourRange_sound 215 8 S depthFourRange_215 (by omega) h
  by_cases h : S < 231
  · exact depthFourRange_sound 223 8 S depthFourRange_223 (by omega) h
  by_cases h : S < 239
  · exact depthFourRange_sound 231 8 S depthFourRange_231 (by omega) h
  by_cases h : S < 247
  · exact depthFourRange_sound 239 8 S depthFourRange_239 (by omega) h
  by_cases h : S < 255
  · exact depthFourRange_sound 247 8 S depthFourRange_247 (by omega) h
  by_cases h : S < 263
  · exact depthFourRange_sound 255 8 S depthFourRange_255 (by omega) h
  by_cases h : S < 271
  · exact depthFourRange_sound 263 8 S depthFourRange_263 (by omega) h
  by_cases h : S < 279
  · exact depthFourRange_sound 271 8 S depthFourRange_271 (by omega) h
  by_cases h : S < 287
  · exact depthFourRange_sound 279 8 S depthFourRange_279 (by omega) h
  by_cases h : S < 295
  · exact depthFourRange_sound 287 8 S depthFourRange_287 (by omega) h
  by_cases h : S < 303
  · exact depthFourRange_sound 295 8 S depthFourRange_295 (by omega) h
  by_cases h : S < 311
  · exact depthFourRange_sound 303 8 S depthFourRange_303 (by omega) h
  exact depthFourRange_sound 311 5 S depthFourRange_311 (by omega) (by omega)

set_option maxHeartbeats 0 in
private theorem depthSixBranch0 : auxiliarySafe 3 5 ![54, 19, 53, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSixBranch1 : auxiliarySafe 3 5 ![54, 46, 26, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSixBranch2 : auxiliarySafe 3 5 ![54, 46, 53, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSixBranch3 : auxiliarySafe 3 5 ![27, 92, 7, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSixBranch4 : auxiliarySafe 3 5 ![27, 92, 53, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSixBranch5 : auxiliarySafe 3 5 ![27, 46, 106, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

theorem depthSixAuxSafe : auxiliarySafe 3 6 ![27, 46, 53, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSixBranch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSixBranch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSixBranch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSixBranch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSixBranch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSixBranch5
      intro k hk
      fin_cases k <;> simp_all

theorem depthSixTail (S : ℕ) (hs : 3465 < S) : ¬ diameterAtMost S 6 :=
  auxiliaryTail 6 27 46 53 S 53 (by decide) (by decide) (by decide) hs depthSixAuxSafe

def boundaryCheckFirst (S d a : ℕ) : Bool :=
  (List.range' a ((S - a) / 3 + 1 - a)).all fun b =>
    (List.finRange (boundaryRowWidth S a b)).all fun j =>
      canEmptyCheckFast d ![a, b, b + j.val, S - a - b - (b + j.val)]

theorem boundaryCheckFirst_sound (S d a b : ℕ)
    (checked : boundaryCheckFirst S d a = true) (row : (a, b) ∈ boundaryRows S)
    (j : Fin (boundaryRowWidth S a b)) :
    canEmptyWithin d ![a, b, b + j.val, S - a - b - (b + j.val)] := by
  obtain ⟨hab, hsum⟩ := (mem_boundaryRows_iff S a b).mp row
  have hb : b ∈ List.range' a ((S - a) / 3 + 1 - a) := by
    exact List.mem_range'_1.mpr ⟨hab, by omega⟩
  have checkedRow := List.all_eq_true.mp checked b hb
  exact (canEmptyCheckFast_spec _ _).mp
    (List.all_eq_true.mp checkedRow j (List.mem_finRange j))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourFirst_0 : boundaryCheckFirst 86 4 0 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourFirst_1 : boundaryCheckFirst 86 4 1 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourFirst_2 : boundaryCheckFirst 86 4 2 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourFirst_3 : boundaryCheckFirst 86 4 3 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourFirst_4 : boundaryCheckFirst 86 4 4 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourFirst_5 : boundaryCheckFirst 86 4 5 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourFirst_6 : boundaryCheckFirst 86 4 6 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourFirst_7 : boundaryCheckFirst 86 4 7 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourFirst_8 : boundaryCheckFirst 86 4 8 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourFirst_9 : boundaryCheckFirst 86 4 9 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourFirst_10 : boundaryCheckFirst 86 4 10 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourFirst_11 : boundaryCheckFirst 86 4 11 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourFirst_12 : boundaryCheckFirst 86 4 12 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourFirst_13 : boundaryCheckFirst 86 4 13 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourFirst_14 : boundaryCheckFirst 86 4 14 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourFirst_15 : boundaryCheckFirst 86 4 15 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourFirst_16 : boundaryCheckFirst 86 4 16 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourFirst_17 : boundaryCheckFirst 86 4 17 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourFirst_18 : boundaryCheckFirst 86 4 18 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourFirst_19 : boundaryCheckFirst 86 4 19 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourFirst_20 : boundaryCheckFirst 86 4 20 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem depthFourFirst_21 : boundaryCheckFirst 86 4 21 = true := by decide

set_option maxHeartbeats 1000000 in
theorem depthFourUpperPartition : diameterAtMost 86 4 := by
  rw [diameterAtMost_iff_boundaryRows]
  intro a b row j
  have bounds := (mem_boundaryRows_iff 86 a b).mp row
  have ha : a ≤ 21 := by omega
  apply boundaryCheckFirst_sound 86 4 a b _ row j
  interval_cases a
  · exact depthFourFirst_0
  · exact depthFourFirst_1
  · exact depthFourFirst_2
  · exact depthFourFirst_3
  · exact depthFourFirst_4
  · exact depthFourFirst_5
  · exact depthFourFirst_6
  · exact depthFourFirst_7
  · exact depthFourFirst_8
  · exact depthFourFirst_9
  · exact depthFourFirst_10
  · exact depthFourFirst_11
  · exact depthFourFirst_12
  · exact depthFourFirst_13
  · exact depthFourFirst_14
  · exact depthFourFirst_15
  · exact depthFourFirst_16
  · exact depthFourFirst_17
  · exact depthFourFirst_18
  · exact depthFourFirst_19
  · exact depthFourFirst_20
  · exact depthFourFirst_21

theorem lastDiameter_four :
    hasDiameter 86 4 ∧ ∀ S : ℕ, 86 < S → ¬ hasDiameter S 4 := by
  refine ⟨exactBoundary 86 3 depthFourUpperPartition depthFourLower, ?_⟩
  intro S hs h
  by_cases tail : 315 < S
  · exact depthFourTail S tail h.1
  · exact depthFourGap S (by omega) (by omega) h.1

def replayPours (a : State) : List (Fin 4 × Fin 4) → Bool
  | [] => decide (∃ i : Fin 4, a i = 0)
  | (i, j) :: moves =>
    decide (i ≠ j ∧ a i ≤ a j) &&
      replayPours (Function.update (Function.update a i (2 * a i)) j (a j - a i)) moves

theorem replayPours_sound (a : State) (moves : List (Fin 4 × Fin 4))
    (checked : replayPours a moves = true) : canEmptyWithin moves.length a := by
  induction moves generalizing a with
  | nil => simpa [replayPours, canEmptyWithin, hasZero] using checked
  | cons move moves ih =>
    obtain ⟨i, j⟩ := move
    simp only [replayPours, Bool.and_eq_true, decide_eq_true_eq] at checked
    exact Or.inr ⟨_, ⟨i, j, checked.1.1, checked.1.2, rfl⟩, ih _ checked.2⟩

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

def depthFiveWitness (S : ℕ) : State :=
  let families : Array (ℕ × ℕ × ℕ) := #[(1, 42, 68), (1, 34, 59), (1, 41, 58), (7, 57, 69), (9, 34, 67), (1, 35, 57), (1, 43, 68), (1, 35, 61), (1, 43, 77), (1, 53, 70), (1, 32, 72), (1, 32, 73), (1, 37, 58), (1, 33, 74), (1, 45, 71), (1, 55, 73), (1, 32, 76), (1, 32, 77), (1, 33, 76), (1, 34, 78), (1, 39, 63), (1, 32, 82), (1, 33, 83), (1, 34, 83), (1, 33, 75), (1, 37, 88), (1, 34, 80), (1, 39, 69), (1, 40, 71), (1, 33, 53), (1, 39, 62)]
  let familyIndices : Array ℕ := #[
    0, 1, 2, 3, 1, 4, 5, 5, 5, 6, 7, 8, 9, 10, 11, 12, 7, 11, 13, 14, 11, 15, 1, 16,
    1, 17, 1, 18, 1, 19, 5, 20, 17, 7, 7, 21, 7, 22, 18, 2, 10, 2, 2, 2, 20, 23, 6, 10,
    0, 24, 0, 0, 6, 20, 8, 8, 14, 25, 24, 19, 14, 2, 15, 26, 8, 27, 8, 5, 27, 28, 5, 23,
    5, 0, 1, 0, 1, 10, 1, 1, 3, 12, 5, 7, 2, 2, 1, 3, 2, 8, 8, 29, 8, 8, 2, 2,
    8, 2, 20, 30, 8, 26, 5, 5, 1, 1, 2, 18, 18, 21, 4, 1, 1, 17, 2, 2, 5, 13, 0, 0,
    2, 6, 0, 1, 6, 5, 0, 0, 2, 4, 11, 6, 28, 7, 6, 0, 0, 0, 1, 0, 1, 1, 1, 5,
    0, 2, 3, 2, 0, 7, 1, 3, 10, 3, 1, 1, 10, 1, 1, 1, 1, 1, 0, 0, 0, 2, 1, 2,
    4, 3, 0, 1, 1, 1, 0, 0, 0, 0, 0, 3, 1, 1, 1, 3, 5, 7, 2, 2, 0, 0, 0, 1,
    1, 4, 1, 1, 0, 2, 1, 10, 3, 2, 2, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 2, 1, 2, 1, 0, 0,
    0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 4, 0, 0,
    0, 2, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0,
    3, 2, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 3, 1, 0, 0,
    0, 1, 2, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1,
    2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
    1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0,
    0, 1, 0, 0, 0, 1, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let (a, b, c) := families[familyIndices[S - 205]!]!
  ![a, b, c, S - a - b - c]

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch205 : (List.range' 205 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch213 : (List.range' 213 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch221 : (List.range' 221 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch229 : (List.range' 229 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch237 : (List.range' 237 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch245 : (List.range' 245 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch253 : (List.range' 253 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch261 : (List.range' 261 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch269 : (List.range' 269 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch277 : (List.range' 277 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch285 : (List.range' 285 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch293 : (List.range' 293 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch301 : (List.range' 301 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch309 : (List.range' 309 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch317 : (List.range' 317 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch325 : (List.range' 325 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch333 : (List.range' 333 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch341 : (List.range' 341 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch349 : (List.range' 349 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch357 : (List.range' 357 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch365 : (List.range' 365 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch373 : (List.range' 373 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch381 : (List.range' 381 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch389 : (List.range' 389 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch397 : (List.range' 397 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch405 : (List.range' 405 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch413 : (List.range' 413 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch421 : (List.range' 421 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch429 : (List.range' 429 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch437 : (List.range' 437 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch445 : (List.range' 445 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch453 : (List.range' 453 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch461 : (List.range' 461 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch469 : (List.range' 469 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch477 : (List.range' 477 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch485 : (List.range' 485 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch493 : (List.range' 493 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch501 : (List.range' 501 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch509 : (List.range' 509 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch517 : (List.range' 517 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch525 : (List.range' 525 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch533 : (List.range' 533 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch541 : (List.range' 541 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch549 : (List.range' 549 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch557 : (List.range' 557 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch565 : (List.range' 565 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch573 : (List.range' 573 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch581 : (List.range' 581 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch589 : (List.range' 589 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch597 : (List.range' 597 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch605 : (List.range' 605 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch613 : (List.range' 613 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch621 : (List.range' 621 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch629 : (List.range' 629 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch637 : (List.range' 637 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch645 : (List.range' 645 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch653 : (List.range' 653 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch661 : (List.range' 661 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch669 : (List.range' 669 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch677 : (List.range' 677 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch685 : (List.range' 685 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch693 : (List.range' 693 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch701 : (List.range' 701 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch709 : (List.range' 709 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch717 : (List.range' 717 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch725 : (List.range' 725 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch733 : (List.range' 733 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch741 : (List.range' 741 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch749 : (List.range' 749 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch757 : (List.range' 757 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch765 : (List.range' 765 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch773 : (List.range' 773 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch781 : (List.range' 781 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch789 : (List.range' 789 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch797 : (List.range' 797 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch805 : (List.range' 805 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch813 : (List.range' 813 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch821 : (List.range' 821 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch829 : (List.range' 829 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch837 : (List.range' 837 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch845 : (List.range' 845 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch853 : (List.range' 853 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch861 : (List.range' 861 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch869 : (List.range' 869 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch877 : (List.range' 877 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch885 : (List.range' 885 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch893 : (List.range' 893 8).all (fun k =>
    decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) =
    true := by decide

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private theorem depthFiveBatch_sound (start length S : ℕ)
    (checked : (List.range' start length).all (fun k =>
      decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k)) = true)
    (lo : start ≤ S) (hi : S < start + length) : ¬ diameterAtMost S 5 := by
  have result := List.all_eq_true.mp checked S (List.mem_range'_1.mpr ⟨lo, hi⟩)
  simp at result
  intro upper
  have reach := (canEmptyCheckFast_spec 5 _).mpr (upper _ result.1)
  simp [result.2] at reach

set_option maxHeartbeats 2000000 in
theorem depthFiveGap (S : ℕ) (hlo : 205 ≤ S) (hhi : S ≤ 900) :
    ¬ diameterAtMost S 5 := by
  by_cases h549 : S < 549
  · by_cases h373 : S < 373
    · by_cases h285 : S < 285
      · by_cases h245 : S < 245
        · by_cases h221 : S < 221
          · by_cases h213 : S < 213
            · exact depthFiveBatch_sound 205 8 S depthFiveBatch205 (by omega) (by omega)
            · exact depthFiveBatch_sound 213 8 S depthFiveBatch213 (by omega) (by omega)
          · by_cases h229 : S < 229
            · exact depthFiveBatch_sound 221 8 S depthFiveBatch221 (by omega) (by omega)
            · by_cases h237 : S < 237
              · exact depthFiveBatch_sound 229 8 S depthFiveBatch229 (by omega) (by omega)
              · exact depthFiveBatch_sound 237 8 S depthFiveBatch237 (by omega) (by omega)
        · by_cases h261 : S < 261
          · by_cases h253 : S < 253
            · exact depthFiveBatch_sound 245 8 S depthFiveBatch245 (by omega) (by omega)
            · exact depthFiveBatch_sound 253 8 S depthFiveBatch253 (by omega) (by omega)
          · by_cases h269 : S < 269
            · exact depthFiveBatch_sound 261 8 S depthFiveBatch261 (by omega) (by omega)
            · by_cases h277 : S < 277
              · exact depthFiveBatch_sound 269 8 S depthFiveBatch269 (by omega) (by omega)
              · exact depthFiveBatch_sound 277 8 S depthFiveBatch277 (by omega) (by omega)
      · by_cases h325 : S < 325
        · by_cases h301 : S < 301
          · by_cases h293 : S < 293
            · exact depthFiveBatch_sound 285 8 S depthFiveBatch285 (by omega) (by omega)
            · exact depthFiveBatch_sound 293 8 S depthFiveBatch293 (by omega) (by omega)
          · by_cases h309 : S < 309
            · exact depthFiveBatch_sound 301 8 S depthFiveBatch301 (by omega) (by omega)
            · by_cases h317 : S < 317
              · exact depthFiveBatch_sound 309 8 S depthFiveBatch309 (by omega) (by omega)
              · exact depthFiveBatch_sound 317 8 S depthFiveBatch317 (by omega) (by omega)
        · by_cases h349 : S < 349
          · by_cases h333 : S < 333
            · exact depthFiveBatch_sound 325 8 S depthFiveBatch325 (by omega) (by omega)
            · by_cases h341 : S < 341
              · exact depthFiveBatch_sound 333 8 S depthFiveBatch333 (by omega) (by omega)
              · exact depthFiveBatch_sound 341 8 S depthFiveBatch341 (by omega) (by omega)
          · by_cases h357 : S < 357
            · exact depthFiveBatch_sound 349 8 S depthFiveBatch349 (by omega) (by omega)
            · by_cases h365 : S < 365
              · exact depthFiveBatch_sound 357 8 S depthFiveBatch357 (by omega) (by omega)
              · exact depthFiveBatch_sound 365 8 S depthFiveBatch365 (by omega) (by omega)
    · by_cases h461 : S < 461
      · by_cases h413 : S < 413
        · by_cases h389 : S < 389
          · by_cases h381 : S < 381
            · exact depthFiveBatch_sound 373 8 S depthFiveBatch373 (by omega) (by omega)
            · exact depthFiveBatch_sound 381 8 S depthFiveBatch381 (by omega) (by omega)
          · by_cases h397 : S < 397
            · exact depthFiveBatch_sound 389 8 S depthFiveBatch389 (by omega) (by omega)
            · by_cases h405 : S < 405
              · exact depthFiveBatch_sound 397 8 S depthFiveBatch397 (by omega) (by omega)
              · exact depthFiveBatch_sound 405 8 S depthFiveBatch405 (by omega) (by omega)
        · by_cases h437 : S < 437
          · by_cases h421 : S < 421
            · exact depthFiveBatch_sound 413 8 S depthFiveBatch413 (by omega) (by omega)
            · by_cases h429 : S < 429
              · exact depthFiveBatch_sound 421 8 S depthFiveBatch421 (by omega) (by omega)
              · exact depthFiveBatch_sound 429 8 S depthFiveBatch429 (by omega) (by omega)
          · by_cases h445 : S < 445
            · exact depthFiveBatch_sound 437 8 S depthFiveBatch437 (by omega) (by omega)
            · by_cases h453 : S < 453
              · exact depthFiveBatch_sound 445 8 S depthFiveBatch445 (by omega) (by omega)
              · exact depthFiveBatch_sound 453 8 S depthFiveBatch453 (by omega) (by omega)
      · by_cases h501 : S < 501
        · by_cases h477 : S < 477
          · by_cases h469 : S < 469
            · exact depthFiveBatch_sound 461 8 S depthFiveBatch461 (by omega) (by omega)
            · exact depthFiveBatch_sound 469 8 S depthFiveBatch469 (by omega) (by omega)
          · by_cases h485 : S < 485
            · exact depthFiveBatch_sound 477 8 S depthFiveBatch477 (by omega) (by omega)
            · by_cases h493 : S < 493
              · exact depthFiveBatch_sound 485 8 S depthFiveBatch485 (by omega) (by omega)
              · exact depthFiveBatch_sound 493 8 S depthFiveBatch493 (by omega) (by omega)
        · by_cases h525 : S < 525
          · by_cases h509 : S < 509
            · exact depthFiveBatch_sound 501 8 S depthFiveBatch501 (by omega) (by omega)
            · by_cases h517 : S < 517
              · exact depthFiveBatch_sound 509 8 S depthFiveBatch509 (by omega) (by omega)
              · exact depthFiveBatch_sound 517 8 S depthFiveBatch517 (by omega) (by omega)
          · by_cases h533 : S < 533
            · exact depthFiveBatch_sound 525 8 S depthFiveBatch525 (by omega) (by omega)
            · by_cases h541 : S < 541
              · exact depthFiveBatch_sound 533 8 S depthFiveBatch533 (by omega) (by omega)
              · exact depthFiveBatch_sound 541 8 S depthFiveBatch541 (by omega) (by omega)
  · by_cases h725 : S < 725
    · by_cases h637 : S < 637
      · by_cases h589 : S < 589
        · by_cases h565 : S < 565
          · by_cases h557 : S < 557
            · exact depthFiveBatch_sound 549 8 S depthFiveBatch549 (by omega) (by omega)
            · exact depthFiveBatch_sound 557 8 S depthFiveBatch557 (by omega) (by omega)
          · by_cases h573 : S < 573
            · exact depthFiveBatch_sound 565 8 S depthFiveBatch565 (by omega) (by omega)
            · by_cases h581 : S < 581
              · exact depthFiveBatch_sound 573 8 S depthFiveBatch573 (by omega) (by omega)
              · exact depthFiveBatch_sound 581 8 S depthFiveBatch581 (by omega) (by omega)
        · by_cases h613 : S < 613
          · by_cases h597 : S < 597
            · exact depthFiveBatch_sound 589 8 S depthFiveBatch589 (by omega) (by omega)
            · by_cases h605 : S < 605
              · exact depthFiveBatch_sound 597 8 S depthFiveBatch597 (by omega) (by omega)
              · exact depthFiveBatch_sound 605 8 S depthFiveBatch605 (by omega) (by omega)
          · by_cases h621 : S < 621
            · exact depthFiveBatch_sound 613 8 S depthFiveBatch613 (by omega) (by omega)
            · by_cases h629 : S < 629
              · exact depthFiveBatch_sound 621 8 S depthFiveBatch621 (by omega) (by omega)
              · exact depthFiveBatch_sound 629 8 S depthFiveBatch629 (by omega) (by omega)
      · by_cases h677 : S < 677
        · by_cases h653 : S < 653
          · by_cases h645 : S < 645
            · exact depthFiveBatch_sound 637 8 S depthFiveBatch637 (by omega) (by omega)
            · exact depthFiveBatch_sound 645 8 S depthFiveBatch645 (by omega) (by omega)
          · by_cases h661 : S < 661
            · exact depthFiveBatch_sound 653 8 S depthFiveBatch653 (by omega) (by omega)
            · by_cases h669 : S < 669
              · exact depthFiveBatch_sound 661 8 S depthFiveBatch661 (by omega) (by omega)
              · exact depthFiveBatch_sound 669 8 S depthFiveBatch669 (by omega) (by omega)
        · by_cases h701 : S < 701
          · by_cases h685 : S < 685
            · exact depthFiveBatch_sound 677 8 S depthFiveBatch677 (by omega) (by omega)
            · by_cases h693 : S < 693
              · exact depthFiveBatch_sound 685 8 S depthFiveBatch685 (by omega) (by omega)
              · exact depthFiveBatch_sound 693 8 S depthFiveBatch693 (by omega) (by omega)
          · by_cases h709 : S < 709
            · exact depthFiveBatch_sound 701 8 S depthFiveBatch701 (by omega) (by omega)
            · by_cases h717 : S < 717
              · exact depthFiveBatch_sound 709 8 S depthFiveBatch709 (by omega) (by omega)
              · exact depthFiveBatch_sound 717 8 S depthFiveBatch717 (by omega) (by omega)
    · by_cases h813 : S < 813
      · by_cases h765 : S < 765
        · by_cases h741 : S < 741
          · by_cases h733 : S < 733
            · exact depthFiveBatch_sound 725 8 S depthFiveBatch725 (by omega) (by omega)
            · exact depthFiveBatch_sound 733 8 S depthFiveBatch733 (by omega) (by omega)
          · by_cases h749 : S < 749
            · exact depthFiveBatch_sound 741 8 S depthFiveBatch741 (by omega) (by omega)
            · by_cases h757 : S < 757
              · exact depthFiveBatch_sound 749 8 S depthFiveBatch749 (by omega) (by omega)
              · exact depthFiveBatch_sound 757 8 S depthFiveBatch757 (by omega) (by omega)
        · by_cases h789 : S < 789
          · by_cases h773 : S < 773
            · exact depthFiveBatch_sound 765 8 S depthFiveBatch765 (by omega) (by omega)
            · by_cases h781 : S < 781
              · exact depthFiveBatch_sound 773 8 S depthFiveBatch773 (by omega) (by omega)
              · exact depthFiveBatch_sound 781 8 S depthFiveBatch781 (by omega) (by omega)
          · by_cases h797 : S < 797
            · exact depthFiveBatch_sound 789 8 S depthFiveBatch789 (by omega) (by omega)
            · by_cases h805 : S < 805
              · exact depthFiveBatch_sound 797 8 S depthFiveBatch797 (by omega) (by omega)
              · exact depthFiveBatch_sound 805 8 S depthFiveBatch805 (by omega) (by omega)
      · by_cases h853 : S < 853
        · by_cases h829 : S < 829
          · by_cases h821 : S < 821
            · exact depthFiveBatch_sound 813 8 S depthFiveBatch813 (by omega) (by omega)
            · exact depthFiveBatch_sound 821 8 S depthFiveBatch821 (by omega) (by omega)
          · by_cases h837 : S < 837
            · exact depthFiveBatch_sound 829 8 S depthFiveBatch829 (by omega) (by omega)
            · by_cases h845 : S < 845
              · exact depthFiveBatch_sound 837 8 S depthFiveBatch837 (by omega) (by omega)
              · exact depthFiveBatch_sound 845 8 S depthFiveBatch845 (by omega) (by omega)
        · by_cases h877 : S < 877
          · by_cases h861 : S < 861
            · exact depthFiveBatch_sound 853 8 S depthFiveBatch853 (by omega) (by omega)
            · by_cases h869 : S < 869
              · exact depthFiveBatch_sound 861 8 S depthFiveBatch861 (by omega) (by omega)
              · exact depthFiveBatch_sound 869 8 S depthFiveBatch869 (by omega) (by omega)
          · by_cases h885 : S < 885
            · exact depthFiveBatch_sound 877 8 S depthFiveBatch877 (by omega) (by omega)
            · by_cases h893 : S < 893
              · exact depthFiveBatch_sound 885 8 S depthFiveBatch885 (by omega) (by omega)
              · exact depthFiveBatch_sound 893 8 S depthFiveBatch893 (by omega) (by omega)

end OMA.S_oeis_a383586
