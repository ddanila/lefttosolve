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

def hasEarlierFactor (lower S : ℕ) : Bool :=
  (List.range' 2 (S / (lower + 1) - 1)).any fun k => S % k == 0

theorem obstructionFromPrimitiveInterval (lower upper d : ℕ)
    (primitive : ∀ S : ℕ, lower < S → S ≤ upper →
      hasEarlierFactor lower S = false → ¬ diameterAtMost S d)
    (S : ℕ) (lo : lower < S) (hi : S ≤ upper) : ¬ diameterAtMost S d := by
  induction S using Nat.strong_induction_on with
  | h S ih =>
    cases h : hasEarlierFactor lower S with
    | false => exact primitive S lo hi h
    | true =>
      unfold hasEarlierFactor at h
      obtain ⟨k, hk, divides⟩ := List.any_eq_true.mp h
      obtain ⟨klo, khi⟩ := List.mem_range'_1.mp hk
      have positive : 0 < k := by omega
      have bound : k ≤ S / (lower + 1) := by omega
      have step : k * (lower + 1) ≤ S := by
        simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (by omega : 0 < lower + 1)).mp bound
      have quotient : lower + 1 ≤ S / k := by
        apply (Nat.le_div_iff_mul_le positive).mpr
        simpa [Nat.mul_comm] using step
      have smaller : S / k < S := Nat.div_lt_self (by omega) (by omega)
      have covered := ih (S / k) smaller (by omega) (by omega)
      have scaled := not_diameterAtMost_scale (S / k) d k positive covered
      have divisible : k ∣ S := Nat.dvd_of_mod_eq_zero (by simpa using divides)
      rwa [Nat.mul_comm, Nat.div_mul_cancel divisible] at scaled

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
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch213 : (List.range' 213 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch221 : (List.range' 221 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch229 : (List.range' 229 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch237 : (List.range' 237 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch245 : (List.range' 245 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch253 : (List.range' 253 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch261 : (List.range' 261 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch269 : (List.range' 269 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch277 : (List.range' 277 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch285 : (List.range' 285 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch293 : (List.range' 293 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch301 : (List.range' 301 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch309 : (List.range' 309 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch317 : (List.range' 317 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch325 : (List.range' 325 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch333 : (List.range' 333 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch341 : (List.range' 341 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch349 : (List.range' 349 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch357 : (List.range' 357 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch365 : (List.range' 365 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch373 : (List.range' 373 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch381 : (List.range' 381 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch389 : (List.range' 389 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch397 : (List.range' 397 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch405 : (List.range' 405 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch413 : (List.range' 413 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch421 : (List.range' 421 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch429 : (List.range' 429 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch437 : (List.range' 437 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch445 : (List.range' 445 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch453 : (List.range' 453 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch461 : (List.range' 461 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch469 : (List.range' 469 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch477 : (List.range' 477 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch485 : (List.range' 485 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch493 : (List.range' 493 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch501 : (List.range' 501 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch509 : (List.range' 509 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch517 : (List.range' 517 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch525 : (List.range' 525 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch533 : (List.range' 533 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch541 : (List.range' 541 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch549 : (List.range' 549 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch557 : (List.range' 557 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch565 : (List.range' 565 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch573 : (List.range' 573 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch581 : (List.range' 581 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch589 : (List.range' 589 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch597 : (List.range' 597 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch605 : (List.range' 605 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch613 : (List.range' 613 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch621 : (List.range' 621 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch629 : (List.range' 629 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch637 : (List.range' 637 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch645 : (List.range' 645 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch653 : (List.range' 653 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch661 : (List.range' 661 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch669 : (List.range' 669 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch677 : (List.range' 677 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch685 : (List.range' 685 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch693 : (List.range' 693 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch701 : (List.range' 701 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch709 : (List.range' 709 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch717 : (List.range' 717 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch725 : (List.range' 725 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch733 : (List.range' 733 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch741 : (List.range' 741 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch749 : (List.range' 749 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch757 : (List.range' 757 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch765 : (List.range' 765 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch773 : (List.range' 773 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch781 : (List.range' 781 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch789 : (List.range' 789 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch797 : (List.range' 797 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch805 : (List.range' 805 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch813 : (List.range' 813 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch821 : (List.range' 821 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch829 : (List.range' 829 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch837 : (List.range' 837 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch845 : (List.range' 845 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch853 : (List.range' 853 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch861 : (List.range' 861 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch869 : (List.range' 869 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch877 : (List.range' 877 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch885 : (List.range' 885 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthFiveBatch893 : (List.range' 893 8).all (fun k =>
    hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) =
    true := by decide +kernel

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private theorem depthFiveBatch_sound (start length S : ℕ)
    (checked : (List.range' start length).all (fun k =>
      hasEarlierFactor 204 k || (decide (total (depthFiveWitness k) = k) && !canEmptyCheckFast 5 (depthFiveWitness k))) = true)
    (lo : start ≤ S) (hi : S < start + length) (basic : hasEarlierFactor 204 S = false) : ¬ diameterAtMost S 5 := by
  have result := List.all_eq_true.mp checked S (List.mem_range'_1.mpr ⟨lo, hi⟩)
  simp [basic] at result
  intro upper
  have reach := (canEmptyCheckFast_spec 5 _).mpr (upper _ result.1)
  simp [result.2] at reach

set_option maxHeartbeats 2000000 in
private theorem depthFivePrimitiveGap (S : ℕ) (hlo : 204 < S) (hhi : S ≤ 900)
    (basic : hasEarlierFactor 204 S = false) :
    ¬ diameterAtMost S 5 := by
  by_cases h549 : S < 549
  · by_cases h373 : S < 373
    · by_cases h285 : S < 285
      · by_cases h245 : S < 245
        · by_cases h221 : S < 221
          · by_cases h213 : S < 213
            · exact depthFiveBatch_sound 205 8 S depthFiveBatch205 (by omega) (by omega) basic
            · exact depthFiveBatch_sound 213 8 S depthFiveBatch213 (by omega) (by omega) basic
          · by_cases h229 : S < 229
            · exact depthFiveBatch_sound 221 8 S depthFiveBatch221 (by omega) (by omega) basic
            · by_cases h237 : S < 237
              · exact depthFiveBatch_sound 229 8 S depthFiveBatch229 (by omega) (by omega) basic
              · exact depthFiveBatch_sound 237 8 S depthFiveBatch237 (by omega) (by omega) basic
        · by_cases h261 : S < 261
          · by_cases h253 : S < 253
            · exact depthFiveBatch_sound 245 8 S depthFiveBatch245 (by omega) (by omega) basic
            · exact depthFiveBatch_sound 253 8 S depthFiveBatch253 (by omega) (by omega) basic
          · by_cases h269 : S < 269
            · exact depthFiveBatch_sound 261 8 S depthFiveBatch261 (by omega) (by omega) basic
            · by_cases h277 : S < 277
              · exact depthFiveBatch_sound 269 8 S depthFiveBatch269 (by omega) (by omega) basic
              · exact depthFiveBatch_sound 277 8 S depthFiveBatch277 (by omega) (by omega) basic
      · by_cases h325 : S < 325
        · by_cases h301 : S < 301
          · by_cases h293 : S < 293
            · exact depthFiveBatch_sound 285 8 S depthFiveBatch285 (by omega) (by omega) basic
            · exact depthFiveBatch_sound 293 8 S depthFiveBatch293 (by omega) (by omega) basic
          · by_cases h309 : S < 309
            · exact depthFiveBatch_sound 301 8 S depthFiveBatch301 (by omega) (by omega) basic
            · by_cases h317 : S < 317
              · exact depthFiveBatch_sound 309 8 S depthFiveBatch309 (by omega) (by omega) basic
              · exact depthFiveBatch_sound 317 8 S depthFiveBatch317 (by omega) (by omega) basic
        · by_cases h349 : S < 349
          · by_cases h333 : S < 333
            · exact depthFiveBatch_sound 325 8 S depthFiveBatch325 (by omega) (by omega) basic
            · by_cases h341 : S < 341
              · exact depthFiveBatch_sound 333 8 S depthFiveBatch333 (by omega) (by omega) basic
              · exact depthFiveBatch_sound 341 8 S depthFiveBatch341 (by omega) (by omega) basic
          · by_cases h357 : S < 357
            · exact depthFiveBatch_sound 349 8 S depthFiveBatch349 (by omega) (by omega) basic
            · by_cases h365 : S < 365
              · exact depthFiveBatch_sound 357 8 S depthFiveBatch357 (by omega) (by omega) basic
              · exact depthFiveBatch_sound 365 8 S depthFiveBatch365 (by omega) (by omega) basic
    · by_cases h461 : S < 461
      · by_cases h413 : S < 413
        · by_cases h389 : S < 389
          · by_cases h381 : S < 381
            · exact depthFiveBatch_sound 373 8 S depthFiveBatch373 (by omega) (by omega) basic
            · exact depthFiveBatch_sound 381 8 S depthFiveBatch381 (by omega) (by omega) basic
          · by_cases h397 : S < 397
            · exact depthFiveBatch_sound 389 8 S depthFiveBatch389 (by omega) (by omega) basic
            · by_cases h405 : S < 405
              · exact depthFiveBatch_sound 397 8 S depthFiveBatch397 (by omega) (by omega) basic
              · exact depthFiveBatch_sound 405 8 S depthFiveBatch405 (by omega) (by omega) basic
        · by_cases h437 : S < 437
          · by_cases h421 : S < 421
            · exact depthFiveBatch_sound 413 8 S depthFiveBatch413 (by omega) (by omega) basic
            · by_cases h429 : S < 429
              · exact depthFiveBatch_sound 421 8 S depthFiveBatch421 (by omega) (by omega) basic
              · exact depthFiveBatch_sound 429 8 S depthFiveBatch429 (by omega) (by omega) basic
          · by_cases h445 : S < 445
            · exact depthFiveBatch_sound 437 8 S depthFiveBatch437 (by omega) (by omega) basic
            · by_cases h453 : S < 453
              · exact depthFiveBatch_sound 445 8 S depthFiveBatch445 (by omega) (by omega) basic
              · exact depthFiveBatch_sound 453 8 S depthFiveBatch453 (by omega) (by omega) basic
      · by_cases h501 : S < 501
        · by_cases h477 : S < 477
          · by_cases h469 : S < 469
            · exact depthFiveBatch_sound 461 8 S depthFiveBatch461 (by omega) (by omega) basic
            · exact depthFiveBatch_sound 469 8 S depthFiveBatch469 (by omega) (by omega) basic
          · by_cases h485 : S < 485
            · exact depthFiveBatch_sound 477 8 S depthFiveBatch477 (by omega) (by omega) basic
            · by_cases h493 : S < 493
              · exact depthFiveBatch_sound 485 8 S depthFiveBatch485 (by omega) (by omega) basic
              · exact depthFiveBatch_sound 493 8 S depthFiveBatch493 (by omega) (by omega) basic
        · by_cases h525 : S < 525
          · by_cases h509 : S < 509
            · exact depthFiveBatch_sound 501 8 S depthFiveBatch501 (by omega) (by omega) basic
            · by_cases h517 : S < 517
              · exact depthFiveBatch_sound 509 8 S depthFiveBatch509 (by omega) (by omega) basic
              · exact depthFiveBatch_sound 517 8 S depthFiveBatch517 (by omega) (by omega) basic
          · by_cases h533 : S < 533
            · exact depthFiveBatch_sound 525 8 S depthFiveBatch525 (by omega) (by omega) basic
            · by_cases h541 : S < 541
              · exact depthFiveBatch_sound 533 8 S depthFiveBatch533 (by omega) (by omega) basic
              · exact depthFiveBatch_sound 541 8 S depthFiveBatch541 (by omega) (by omega) basic
  · by_cases h725 : S < 725
    · by_cases h637 : S < 637
      · by_cases h589 : S < 589
        · by_cases h565 : S < 565
          · by_cases h557 : S < 557
            · exact depthFiveBatch_sound 549 8 S depthFiveBatch549 (by omega) (by omega) basic
            · exact depthFiveBatch_sound 557 8 S depthFiveBatch557 (by omega) (by omega) basic
          · by_cases h573 : S < 573
            · exact depthFiveBatch_sound 565 8 S depthFiveBatch565 (by omega) (by omega) basic
            · by_cases h581 : S < 581
              · exact depthFiveBatch_sound 573 8 S depthFiveBatch573 (by omega) (by omega) basic
              · exact depthFiveBatch_sound 581 8 S depthFiveBatch581 (by omega) (by omega) basic
        · by_cases h613 : S < 613
          · by_cases h597 : S < 597
            · exact depthFiveBatch_sound 589 8 S depthFiveBatch589 (by omega) (by omega) basic
            · by_cases h605 : S < 605
              · exact depthFiveBatch_sound 597 8 S depthFiveBatch597 (by omega) (by omega) basic
              · exact depthFiveBatch_sound 605 8 S depthFiveBatch605 (by omega) (by omega) basic
          · by_cases h621 : S < 621
            · exact depthFiveBatch_sound 613 8 S depthFiveBatch613 (by omega) (by omega) basic
            · by_cases h629 : S < 629
              · exact depthFiveBatch_sound 621 8 S depthFiveBatch621 (by omega) (by omega) basic
              · exact depthFiveBatch_sound 629 8 S depthFiveBatch629 (by omega) (by omega) basic
      · by_cases h677 : S < 677
        · by_cases h653 : S < 653
          · by_cases h645 : S < 645
            · exact depthFiveBatch_sound 637 8 S depthFiveBatch637 (by omega) (by omega) basic
            · exact depthFiveBatch_sound 645 8 S depthFiveBatch645 (by omega) (by omega) basic
          · by_cases h661 : S < 661
            · exact depthFiveBatch_sound 653 8 S depthFiveBatch653 (by omega) (by omega) basic
            · by_cases h669 : S < 669
              · exact depthFiveBatch_sound 661 8 S depthFiveBatch661 (by omega) (by omega) basic
              · exact depthFiveBatch_sound 669 8 S depthFiveBatch669 (by omega) (by omega) basic
        · by_cases h701 : S < 701
          · by_cases h685 : S < 685
            · exact depthFiveBatch_sound 677 8 S depthFiveBatch677 (by omega) (by omega) basic
            · by_cases h693 : S < 693
              · exact depthFiveBatch_sound 685 8 S depthFiveBatch685 (by omega) (by omega) basic
              · exact depthFiveBatch_sound 693 8 S depthFiveBatch693 (by omega) (by omega) basic
          · by_cases h709 : S < 709
            · exact depthFiveBatch_sound 701 8 S depthFiveBatch701 (by omega) (by omega) basic
            · by_cases h717 : S < 717
              · exact depthFiveBatch_sound 709 8 S depthFiveBatch709 (by omega) (by omega) basic
              · exact depthFiveBatch_sound 717 8 S depthFiveBatch717 (by omega) (by omega) basic
    · by_cases h813 : S < 813
      · by_cases h765 : S < 765
        · by_cases h741 : S < 741
          · by_cases h733 : S < 733
            · exact depthFiveBatch_sound 725 8 S depthFiveBatch725 (by omega) (by omega) basic
            · exact depthFiveBatch_sound 733 8 S depthFiveBatch733 (by omega) (by omega) basic
          · by_cases h749 : S < 749
            · exact depthFiveBatch_sound 741 8 S depthFiveBatch741 (by omega) (by omega) basic
            · by_cases h757 : S < 757
              · exact depthFiveBatch_sound 749 8 S depthFiveBatch749 (by omega) (by omega) basic
              · exact depthFiveBatch_sound 757 8 S depthFiveBatch757 (by omega) (by omega) basic
        · by_cases h789 : S < 789
          · by_cases h773 : S < 773
            · exact depthFiveBatch_sound 765 8 S depthFiveBatch765 (by omega) (by omega) basic
            · by_cases h781 : S < 781
              · exact depthFiveBatch_sound 773 8 S depthFiveBatch773 (by omega) (by omega) basic
              · exact depthFiveBatch_sound 781 8 S depthFiveBatch781 (by omega) (by omega) basic
          · by_cases h797 : S < 797
            · exact depthFiveBatch_sound 789 8 S depthFiveBatch789 (by omega) (by omega) basic
            · by_cases h805 : S < 805
              · exact depthFiveBatch_sound 797 8 S depthFiveBatch797 (by omega) (by omega) basic
              · exact depthFiveBatch_sound 805 8 S depthFiveBatch805 (by omega) (by omega) basic
      · by_cases h853 : S < 853
        · by_cases h829 : S < 829
          · by_cases h821 : S < 821
            · exact depthFiveBatch_sound 813 8 S depthFiveBatch813 (by omega) (by omega) basic
            · exact depthFiveBatch_sound 821 8 S depthFiveBatch821 (by omega) (by omega) basic
          · by_cases h837 : S < 837
            · exact depthFiveBatch_sound 829 8 S depthFiveBatch829 (by omega) (by omega) basic
            · by_cases h845 : S < 845
              · exact depthFiveBatch_sound 837 8 S depthFiveBatch837 (by omega) (by omega) basic
              · exact depthFiveBatch_sound 845 8 S depthFiveBatch845 (by omega) (by omega) basic
        · by_cases h877 : S < 877
          · by_cases h861 : S < 861
            · exact depthFiveBatch_sound 853 8 S depthFiveBatch853 (by omega) (by omega) basic
            · by_cases h869 : S < 869
              · exact depthFiveBatch_sound 861 8 S depthFiveBatch861 (by omega) (by omega) basic
              · exact depthFiveBatch_sound 869 8 S depthFiveBatch869 (by omega) (by omega) basic
          · by_cases h885 : S < 885
            · exact depthFiveBatch_sound 877 8 S depthFiveBatch877 (by omega) (by omega) basic
            · by_cases h893 : S < 893
              · exact depthFiveBatch_sound 885 8 S depthFiveBatch885 (by omega) (by omega) basic
              · exact depthFiveBatch_sound 893 8 S depthFiveBatch893 (by omega) (by omega) basic

theorem depthFiveGap (S : ℕ) (hlo : 205 ≤ S) (hhi : S ≤ 900) :
    ¬ diameterAtMost S 5 :=
  obstructionFromPrimitiveInterval 204 900 5 depthFivePrimitiveGap S (by omega) hhi

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

def replayPackedPours : ℕ → State → ℕ → Bool
  | 0, a, _ => a 0 == 0 || a 1 == 0 || a 2 == 0 || a 3 == 0
  | d + 1, a, packed =>
    if packed = 0 then a 0 == 0 || a 1 == 0 || a 2 == 0 || a 3 == 0
    else
      let code := packed % 16
      let i := Fin.ofNat 4 (code / 4)
      let j := Fin.ofNat 4 code
      decide (i ≠ j ∧ a i ≤ a j) &&
        replayPackedPours d (Function.update (Function.update a i (2 * a i)) j (a j - a i))
          (packed >>> 4)

private theorem replayPackedZero (a : State)
    (checked : (a 0 == 0 || a 1 == 0 || a 2 == 0 || a 3 == 0) = true) : hasZero a := by
  simp only [Bool.or_eq_true, beq_iff_eq] at checked
  rcases checked with ((h | h) | h) | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩

theorem replayPackedPours_sound (d : ℕ) (a : State) (packed : ℕ)
    (checked : replayPackedPours d a packed = true) : canEmptyWithin d a := by
  induction d generalizing a packed with
  | zero => exact replayPackedZero a checked
  | succ d ih =>
    by_cases empty : packed = 0
    · exact Or.inl (replayPackedZero a (by simpa only [replayPackedPours, empty, if_pos] using checked))
    · rw [replayPackedPours, if_neg empty] at checked
      simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
      exact Or.inr ⟨_, ⟨_, _, checked.1.1, checked.1.2, rfl⟩, ih _ _ checked.2⟩

end OMA.S_oeis_a383586
namespace OMA.S_oeis_a383586

def boundaryReplayPackedFirst (S a : ℕ) (rows : Array ℕ) : Bool :=
  (List.range' a ((S - a) / 3 + 1 - a)).all fun b =>
    let packed := rows[b - a]!
    (List.finRange (boundaryRowWidth S a b)).all fun j =>
      replayPackedPours 5 ![a, b, b + j.val, S - a - b - (b + j.val)]
        ((packed >>> (20 * j.val)) % 1048576)

theorem boundaryReplayPackedFirst_sound (S a b : ℕ) (rows : Array ℕ)
    (row : (a, b) ∈ boundaryRows S) (j : Fin (boundaryRowWidth S a b))
    (checked : boundaryReplayPackedFirst S a rows = true) :
    canEmptyWithin 5 ![a, b, b + j.val, S - a - b - (b + j.val)] := by
  obtain ⟨hab, hsum⟩ := (mem_boundaryRows_iff S a b).mp row
  have hb : b ∈ List.range' a ((S - a) / 3 + 1 - a) :=
    List.mem_range'_1.mpr ⟨hab, by omega⟩
  have checkedRow := List.all_eq_true.mp checked b hb
  exact replayPackedPours_sound _ _ _
    (List.all_eq_true.mp checkedRow j (List.mem_finRange j))

end OMA.S_oeis_a383586
namespace OMA.S_oeis_a383586

private def depthFiveReplayRows1 : Array ℕ := #[
  0x100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0xb6321b7321166211662116621166211662116621166211662116621166211662116621166211662116621166211662116621166211662116621166211662116621166211662116621166211662116621166211662116621166211662116621166211662116621166211662116621166211662116621166211662116621166211662116621166211662116621166211662116621166211662116621166211662116621166211662116621166211662122221166211662116621223211662116621166212322116621166211662123321166211662162221022212422116621623212b2216622164221632210022166321643216332100021,
  0x1100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011,
  0x16611b6311b7311166111661116611166111661116611166111661116611166111661116611166111661116611166111661116611166111661116611166111661116611166111661116611166111661116611166111661116611166111661116611166111661116611166111661116611166111661116611166111661116611166111661116611166111661116611166111661116611166111661116611166111661116611166111661116611166111661122211166111661116611223111661116611166112321116611166111661123311166111661162211022112421116611623112b21166211642116321100211,
  0xb1411b6311b3211b73111241112411b331112411124111241112411124111241112411124111241112411124111241112411124111241112411124111241112411124111241112411124111241112411124111241112411124111241112411124111241112411124111241112411124111241112411124111241112411124111241112411124111241112411124111241112411124111241112411124111241112411124111241112411124111241112411222111241112411124112231112411124111241123211124111241112411233111241162211124110221112411242111241164211124116321168211,
  0xb6311b761112161b7311b7711b7331b772112161b773112161121611216112161121611216112161121611216112161121611216112161121611216112161121611216112161121611216112161121611216112161121611216112161121611216112161121611216112161121611216112161b6b2112161b6b1112161121611216112161121611216112161121611216112161121611216166621121616663112161121616672112161222211216122211676212212167631223111216123221666112321162221664116632123311622110222166211022116231164211242112b2116321164311,
  0x11100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111,
  0xb711111161b761111161b731111161b7331b771111161b772111161b7731111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161b6b2166621b6b11666311116111161111611116166721111616673111161111611116111161676211116166611111611116111161111616671111161222116622122121676112211166321232216222123211662112312162211231116631164211623110221161611643116211102111,
  0xb4111b7111b321111611b3111b7311b331111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116112221111611116111161122111116116621111611232111161162211116112311111611623111161102211116116211111611,
  0x7db21b71117db31b7611b7661b7311b3171b73311611216112b771177661b772176b61b7731677611611216112beb61161127767116112b776116112677711611216112beb7116112777611611266621161126663116112616611611216112777716616166721bb1616673116112b6b21b62b1b6b11666116617167621bb17167631161126176166711671611611269661677211611267731676116177166221bbb6166231222216632122211663312212166211221116222121221663112321162211642116161123111623116431129621022116211161711,
  0xb4111161111611116111b3111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161112211116111161111611116111161111611116111231111611116111161116211116111,
  0x3d6b17db11b7111b2171b7611b7661b7311b3171b733176b12011220112201122b771176761b772166621b773166631011226166101122be6b101122661617677101122667210112266731011226167166611011226671266171776610112267621bb161676316671161761b6b2167161b6b110112277671011226772167611677310112261771677126717166221011226623167711663212966166331169616621122221616312221166311221216222122111616116721162211212116233167311623112311166111617116211102211,
  0xb41113db11b3211b7111b3111b7611b3311b7311011210112176b1101121011210112101121b7711011210112101121011210112101121011210112101121666110112101121011210112101121011210112101121011216671101121011210112101121bb611011210112101121011216761101121011210112101121bb711011210112101121011216771101121011210112101121011216621101121011210112166311011212221101121616110112122111011216221101121212110112166111011212311166b116211101121,
  0x3d6b16662173db1b7111b2171b7611b7661b7311b3171b73310111201112011120111266721beb61b771166611b772176b61b77310111266171011120111201112011126762166711676310111261761b776167161011120111201112bb16101112676116772101112b6b21b62b1b6b11b7771671713dbb1011126622167711662310111266321296616633116961662110111261631011126631167221011122222161611222116222167211622312211162211673116611121211623116171129621231116211164111,
  0x111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111,
  0x3d6b1667216661166731b7111b2171b7611b7661b7311b3171b7331777217db71777311222266711676211222267631b771161761b772167161b77311222212222122221222267611122221222267721122226773112222bb16167712b77611222212222122226771166221b6b116623169eb16632129661663311696166211122226163112222663111222212222672216161167231661316732162b61672116222122211661116731162211221116233161711623112121129621671116211121111,
  0xb11113db11b3211b3121b3111b7111b3311b761112221b73111222112221122211222176b11122211222112221122211222112221b77111222167611122211222112221122211222112221122211222112221122211222112221bb611677111222112221122211222112221b6b1112221bb12112221662111222112221bb71166311122211222112221616111222112221122211222112221672111222166111122212221112221622111222122111122216231166b1167111122216211112221,
  0x3d6b133db1667117716112212b7111b2171b7611b7661b7311b3171b733177711122121221212212122126761112212122127717112212b771112212b772176b61777211221277731beb71122121221267711bb161122126622112212662311221266321b6b2166331b6b116621112212616313dbb1663111221212212bb17161611672216613167231661126732162b616721166111617216222167311622312221162211617116961122111623116711129621212116211121121,
  0xb1111122111221112211b311112211b7111122111221112211122111221112211122111221112211122111221112211122111221112211122111221112211122111221112211122111221112211122111221112211122111221112211122111221112211122111221112211122111221112211bb111122111221112211122111221112211122111221112211661111221112211122111221112211122111221112211122111221112211221111221112211122116211112211,
  0x67161716717db12767211212276731b7111b2171b7611b7661b7311b3171b7331677211212267731771616177167712671717176112122776216771177631b7711b77127771166221b773166231bb16166321296616633116961662111212261631b6b2166311b6b1112122777316161129eb166131672216611267231bb1716732166111672116b1616172112122673116222167121622316171162211222116233167111623112211129621212216211121211,
  0xb111167611b32117db11b311112121b3311b711112121b761112121b731112121121211212112121121217761176b116771112121121211212112121121211212112121b771112121121211212112121bb6116621112121777111212166311121211212112121616111212112121121211212112121121211212166111bb7116721112121121211212167311121211212112121617111212162211121216711166b11623111212122111121216211112121,
  0x7d77133db17db2169e71767111211267731b7111b2171b7611b7661b7311b3171b73316771112112767317db7112112121126967166221121127761112112663212966166331b771166211b772161631b77316631112112776211211261611b6b2166131b6b11697617771169eb167231661116732162b61672116b16161721121126731169621671216222161711622317773162211671116233122211623112212129621221116211121221,
  0xb111112111121111211112111121111211112111121111211112111121111211112111121111211112111121111211112111121111211112111121111211112111121111211112111121111211112111121111211112111121111211112111121111211112111121111211112111121111211112111121111211112111121111211112111121111211112111121111211112111121111211112111121111211112111121111211112111,
  0x7166167171766217db1176631677111122211222b7111b2171b7611b7661b7311b31716622176711662311122266321296616633116961662117167161631767216631176731112221122261611b771166131b772176b61b7731776116722166111b6b11672126732177161672116b161617217176167311776216712177631617116222111222696116711162211777116233122221623112221129621221216211122111,
  0xb111167711b3211b3121b311111221b33111122111221b711111221b761111221b7311112211122111221112211122166211112217671176b116631111221112211122161611bb61111221112211122111221b77111122166111112211122111221b6b1111221672111122177611112216731111221671211122161711bb711112211122167111112216221166b111122111221623111122122211112216211111221,
  0x3d6b133db17edb176611b967111212beb616622111212b7111b2171b7611b7661b7311169616621111212616311121266311bd7711121211212616111121266131767116611211212b976111212661116722166961b7711112126732162b61672116b161617211121267311bb11267121112126171169161112127761167111622311121262211b97716233111212623112222129621222116211122121,
  0xb1111112111121111211b31111121111211112111121111211b7111112111121111211112111121111211112111121111211112111121111211112111121111211112111121166111112111121111211112111121111211112111121111211112111121111211112111121111211bb1111121111211112116711111211112111121111211112111121111211112111121111211112116211111211,
  0x6622133db1662317db21663217db3166331169616621111122b7111b217166311b1761b7311b31716161111122661311112266112111227db71bb1616611176b1211122672211112267231672126732162b61672116b16161721b62b167311617126712169621617116963129eb111122671116222166b1262231bb7126221169b61623317796162311bb6b129621222216211122211,
  0xb11113db11b321111121b311166211b331111121111216631111121b7111111216161111121b73111112111121111211112111121661111112111121bb6111112176b1111121111211112111121672111112111121111216731111121b6b111112161711111211112111121671111112111121111211112166b1162211bb7111112111121623111112111121111216211111121,
  0x772216621177231616317db11663117733111112111126161111112b7111b2171b7611b1761b7311b317166111111121111211112bb161672211111267231111126732162b61672116b161617211111267311b9b6167121b62b16171162961b9171bbb616711169611b772162221b77316223111112622111111262331bb171623111111229621229616211122221,
  0x1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111,
  0x3d6b17721161611717216613177311b962177221b9631772316611177321b711177331b7611b1761b731167221b733167231672126732162b61672116b161617216712267311b97616712176b226171167112b6b21691616711166b32b972162222b973162221bb32262231b771162211b772162331b773162311bb71229621229616211129761,
  0xb111171711b3211b3121b311177211b3311661117e2b17731116d71772213d771b7111b2171b7611b1761b7311b2b6167321bb61167211beb316172177eb1673117796167121696236171176b1176b217eb7167111b62b169611662b166b31bb2216222166b11bb121bb32162211bb331b7711b96b162311b177129621bb7116211129761,
  0xbeb6133db1771216611171711b29617db31b96117721167222717217721277311b711177221b761167321b731167211b733161721671226731161712671217d761617116962167113696316711176b12b6b21beb71b6b1166b1266b1362221b97116223169b61622113dbb1623316231362311b771129621b772162111b7731,
  0xb11113db11b3211b3121b3111b3321b3311b33317171173eb167221717127721167212b7111bb62167211bb631b7311b317167311beb1167121772326171167eb1b9b62773326711169613bb91666b2176b1176b21b6b1176b3166b1162233b9721bb21162211b2b11bb111bb3116231122962296212296162111bb721,
  0x3d6b133db17ddb177111b91617db116696167221673227712177db17171162b6167211b711177211b761167311b731177311b7331617113d771772316296167111b9b6177331696117db72b6b22b6b21b62b1b6b11622217eb72622316221362211b91716233166971623112296229621229616211129761,
  0xb11113db11b3211b3121b3111b9611b3311771117eb21673217eb31672116b16177121b2b61b7111bb611b7611b176177211b317169621772126711116d71772213d77166b21662b1773217db71b6b2166b11b6b1176b1176b217eb7162211b9722b9711bb12162311bb13129621229616211129761,
  0x3d6b1b962167221b963167231672126732162b61672116b161771116712267311bb16167121b711161711b761171711b731167111b733177211662b2717217721277311b976177221bbb61b6b2162221b6b1162231773316221176b2262331b972162311b973129621229616211129761,
  0xb11113db11b3211b3121b3111b332167211b3331617217eb1167311bb62167121bb6317711167112b7111b217167111b1761b7311b31716961166b21662b166b31772117797366b11772127731177971b6b113d771622117722276b1176b21bb21176b31b2b11bb1116211129761,
  0x7632167321b9611672116b1616172169e71673116171267121769616171166d71671136962167111b711177111b7611b1761b7311b3171b7331771216b962717117797177123622217721162231b6b1162211773116233177221623117723129621b97116211177331,
  0xb111167211b3211b3121b311167311b331167121be97261711b2b61bb631bb61167111bd1766916169613b7111b2171b7611b176177111b3171b733166b116b9616222377121b6b2271711b62b16221171712772116231362311bb2217731176b1162111bb321,
  0x6172176311673117623167121763216171176331be971bb1616711162961779727d6b266b226961166b32b7111b2171b7611b1761b7311b3171b733177111622216223362231b6b2162211b6b116233171711623112296229621772116211171721,
  0xb11113db11b3211b3121b3111b3321b3311bb62167111bb631bb61173eb167d71779717d6b166b21662b166b31b7111b2171b7611b1761b7311b3171622216223362231b6b227711166d71b6b11771126231122962771212296162111bb211,
  0x761316171176211bd731716316711176311bb161762317eb22763217eb3276331616b2be6b166b12bd76176973b7111b2171b7611b1761b7311b3171622316221362211b6b2162331b6b11623117711129621229616211129761,
  0xb111171611b321167111b311176211b33117db11bb611763117eb2166b217eb3176321616b17633166b117697169b62b7111b2171b7611b1761b7311b317162211b6b22b6b21b62b1623112296229621229616211129761,
  0x6711169621bd71171611b3d71761317db21762117db317163116d61763113d761762313d76276321762337633169b61b7111b2171b7611b176162211b317162331b6b2162311b6b1129621229616211129761,
  0xb11113db1176111b3121b3111b3321b331166b217613166b31762117eb1166b1116d61763113d761762313d7626222162233b7111b217162211b1761b7311b317162311b62b1b6b11229616211129761,
  0x3d6b173d7169611bb16176111bd171761127db117161166d61761317e2b276211be6b17163116d61763113d76162231beb32b7111b2171b7611b176162311b6b2129621b6b116211129761,
  0xb11113db11b3211b3121b3111bd711b33117611166b117db3176113716117e2b17613166d61762117d6b162231beb2162211beb31b7111b217162311b1761b7311229616211129761,
  0x3d6b1bb161b31227ddb17d171b3312bd7217db12bd7317611179622bbe717962271611bbb6176131796226221166d616233116d61b71113d761b7611b6b2162111b6b11,
  0xb11113db11b3211b3121b3111b3321b3311796217db1179621796217962176111796217962179621622117962179621beb117621179621b7111796216211179721,
  0x79161791617916179161791617916179161bd711791617d721622217d7316223179161761117916162331791616231179161296217916162111b6921,
  0xb111179611b321179611b311179611b331179611796117961179611796117961162211796117961179611761117961179611796116211179611,
  0x3d6b133db1be171b3112b3322b9b61b3332622217db11622317d711622117eb126233173d71623117996129621229616211121861,
  0xb11113db11b3211b3121b3111b3321b3311b33317db2169e7162211bd722623317eb11623112296229621229616211121861,
  0x6bd6133db1b31227ed71622217edb16223166971622117996162331bd72162311bd73129621229616211121861,
  0xb11113db11b3211b3121b3111b3321b3311622117db227db117db3262311bd71229621229616211121861,
  0x3d6b1622217996162231bbb6162211be171623317db21623117db3129621bd7116211121861,
  0xb11113db11b3211b3121b3111b3321b3311be72162311be73129621229616211121861,
  0x622317333162211b311262331b331262311be712296217db116211121861,
  0xb111162211b3211b3121b311162311b331129621be7116211121861,
  0x733116233173321623117333129621229616211121861,
  0xb11113db11b3211b3121b3111b332162111b3331,
  0x623117322129621733116211173321,
  0xb111173211b321162111b3111,
  0x731216211173211,
  0xb11113db11,
]

private def depthFiveReplayRows2 : Array ℕ := #[
  0x10000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0xb6631b6321b7321b773114241b6331b7331142411424114241142411424114241142411424114241142411424114241142411424114241142411424114241142411424114241142411424114241142411424114241142411424114241142411424122221142411424114241222311424114241b6b21223211424114241b6b31223311424114241142412322114241142411424123231142411424114241233211424114241142412333114241142416222102221242211424122421022312423114241623212b22124321234216233122b2166221642216322100221024216642124421644216632164321633210002166331,
  0xb7421b6321b3221b7321166211662116621166211662116621b332116621166211662116621166211662116621166211662116621166211662116621166211662116621166211662116621166211662116621166211662116621166211662116621222211662116621166211662116621166211662122321166211662116621166211662116621166212322116621166211662116621166211662116621233211662116621166211662116621622211662102221166212422116621166211662162321166212b22116621662211662164221166216322168221002211662166321176216432129421633216832100021,
  0xb632169e31b7721b7321b633111241b7731b733111241112411124111241112411124111241112411124111241112411124111241112411124111241112411124111241112411124111241112411124111241112411124111241112411124122221112411124111241222311124111241b6b21223211124111241b6b31223311124111241112412322111241112411124123231112411124111241233211124111241112412333162221112411124102221622311124124221022316232166421662212b221224216422124321674216322121421692210022129621643210242129721633216942169321,
  0x110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011,
  0xb7611b7711b7661b6311b7311b7721b317176b61b7331b7731b7333b7732b7761b77330111601116b7762b77716766201116676630111666661b777201116676720111666671011160111601116bb66266761bb66367763222220111622221b6b6222212b6b63222116766122322b6b2122321b62b1bb761b6b112231161662232226776123221bb773232126762223211666212332262222233216663166421622212331161661664316762102221662216167162211022112421164221224112b2216632164231623112b21124311234112242122b116621164211632110021102411,
  0xb441116611b7411b6311b3211b7311166111661116611166111661116611b331116611166111661116611166111661116611166111661116611166111661116611166111661116611166111661116611166111661116611166111661116611166111661116611222111661116611166111661116611166111661122311166111661116611166111661116611166112321116611166111661116611166111661116611233111661116611166111661116611622111661102211166112421116611166111661162311166112b2111661166211166116421116611632116821100211,
  0x7db11b7611b6311b7661b7711b7311b7712b3171b7721b733176b6177662b773167762b773267763b7733b7761122166766177672b776267772b7763b7771122166767166622bb66377762b777266632bb661677612222261662222216166322212b6b6122211b6b22221226662122321b62b1bb761b6b112231167632664216166123221bb771664316622223211676216167166161233216222123312662212331162231661716623102221622116422166321022116233164231242112b2216231166411662112b21122411642112431167411632112141169211,
  0xb141112411b631112411b321112411b73111241112411124111241112411b33111241112411124111241112411124111241112411124111241112411124111241112411124111241112411124111241112411124111241112411124111241112411124112221112411bb21112411124111241112411124112231112411bb311124111241112411124111241123211124111241112411124111241112411124112331112411124111241162211124111241112411022111241112411124112421112411124111241164211124111241112411632111241168211,
  0x69e31b6311b76117db31b766167671b7311b7711b3171b7712b7331b77217766176b6167761b773166632b773266633b77336166277671b7761677711211676772b7762bb661666216673377761b77716663122222676222222161661667216763222211b6b2266731b6b212212166161bb761b6b11223117dbb12322267631232216623266171617612321166221231226222123121666112331262231233116632166411622110222166331642316761102211662116432162311674112421164211296212b21166311617216321122b1124311,
  0xb1411b63113db11b7611b321112161b7411b731132b11b7711b3321b7331b3311b7721b33311216112161b773112161121611216166621121611216112161666311216112161121611216112161667211216112161121612222112161bb62112161222111216167621b6b21bb6111216167631b6b112231112161bb711121612322112161666111216123211121616222112161664111216166321121612331112161622111216102221121616621112161022111216162311121616421166b2124211682212b21166b316321162b2164311,
  0xb6311b217173db1b761176671b766167771b73113db73b3171b7711b7331b771266621b77217676176b6166631b773111216b773261661bb66167622667216762376771b77616673166161112166176261671b6b6122221676212221277661222116763166171b6b212212161761bb7616661122311671617767166221232216222266411662312321162221677126632123121676116422166331233116221164231662116741162331643216163102211623116421166311021212962161721242112b211632116431161411,
  0x1110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111,
  0xb71117db11666317db32b761129e71616613db71b731171773b317166721b7331b7711661616673167632b77216763376b6161762b773161763b77326762166712696626617167631677236661122222617612222166222222126716122211b6b2266711b6b212212166221bb761b6b1122111662316771267611232216632123212622212321166331642216223167711662116423162211231116163164321623310222166311642116231102211629616172129621021216161164311621110211124111,
  0xb4111b71113db1111161b3211b7611b312111161b3111b731176b1111161b3311b7331b3331b771176b3111161111616762111161111611116166611111611116111161111611116111161111611116111161667111116111161111612221111161bb611b6b21221211116167611b6b1122111111616632111161bb71111161622211116123211111616621111161231211116162211111612311111161663111116164211111616231166b2102211111616161166b316431168221621111116102111,
  0x7db21b711166731b21717db31b761161671b766171771b73113db73b317177721676216617166611b771167631b771267116b77216176176b61b6b62b773167161667116966167721b9762222226623222221662332221266221222116761167712b6b2122121b62b1bb761b6b112211129661212226633167711622216422166211232116223164231616312312162211643216631123111623316421169621022216231161721616110221129621643116613102121621116412169221,
  0xb411111611b711111611b3211116111161111611b311111611b731111611b3311116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161122211116111161111611bb2111161111611116112211111611bb11111611662111161111611116112321111611116111161162211116111161111611231111161111611116116231111611116111161102211116111161111611621111161111611,
  0x6661166171b7111bd771b217176723b7611bb661b76613db71b731167723b317166711b733177171676136177271762b771166222b771277622b7721b6b6176b6167611777216622167712b976122221662312221216962222116632122122b6b216771166331bb761b6b11221116621167221622212122161631672316223123211663116732162211231216613264211623312311161611617216231102221661316431129621022112296164121621110212129761,
  0xb41117db213db11b7111b32117db31b3121b7611b311167161b3321b7311b33116966176b116772176b21776217eb716773176b316761116112b6b6116112662211611276b61666b1bb6211611222221bb161663211611222211766b166331b6b2122121b62b166211b6b112211169eb162221676b1212211611266311bb171232111611262211776b1642111611261611161122311166b2162311662b16431166b3129621616b102211161126211166b1161711,
  0x66711be7727db11b711176721b217176172b761176731b766167721b731167172b317177711676117db726623261771717616771266221b771177621b771266231b77217763176b6166321677112966122212663312221116961221226621122121b62b167221b6b1122111622216723166311212216223167321696222321162211642116161123121623316172166131231116231164311661120222129621641216961102211621116171166111,
  0xb411116111161111611116111161111611116111b3111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111221111611116111161111611116111161111611116111161111611116111161111611116111161112311116111161111611116111161111611116111621111611116111,
  0x3ddb167721be77169e71b711167731b217176171b761161771b766171671b7311671716622176721b73317db7166231767311696267711663217167377161b771166331b771216961777116621176b617176122211616316722177621221216631167231b6b112211166132673216223121221616116721162211212116962161721623312312169631673116231123111229626412129621022216611161711621110221129761,
  0xb4111767113db117db11b3211b7111b3121b2171b3111b7611b332166221b3311b7311b333166231011226771176b117761176b21767217eb716633176b31bb6210112266211bb1612222101122bb6110112222211676b166311b6b2177711b62b162221b6b11221110112261611766b1672110112262211bb71221211bb1716233166b2167311662b16231166b3123111616b166111011226171166b1162111b6bb102211,
  0x6177179662677127662167171b7111767116622179662b761129e716623167711b73117976266321bd771b733176171663317976216961716716621167222776117672161631b7711b97616722166311222116222267231b6b2122121622216732161611221116223167211661317771162211617216611221211776216731169161231216231164121661112311129621617112296102221621110221229761,
  0xb4111011213db1101121b32117eb11b711101121b311101121b761101121b331101121b731101121011210112101121011216621101121beb11011210112101121011210112166311bb611b771101121222110112101121011216161101121bb211b6b112211101121b2b1101121bb11101121bb3110112121211bb711011210112166111011210112101121231110112166b1101121621110112101121,
  0x662217966179661677116623179661b7111796616632179661b7611796616633179761b7311797616621176711b7331797616163179761797617976166311672217976122221797616723179761222116161167321622212212166131672117761122111797616172162211212217976167311623312121166111671216231121121696116171129621231117976179761621117771129761,
  0xb4111766113db1177331b321166321b3121b7111b3111b9621b3321b7611b331166211b3331b7311011126163101112b7331011126631176b117671176b21bb6317eb71bb61176b3161611011122221101112b7711b6b2167211b62b1b7721b6b11221110111262211011126731166b2166111662b12121166b3162311bb17161711011122962166b112311101112621110111264111,
  0x3ddb166321773212966169e717661177331b7111773226621177323b761129e71616313db71b7311672236631167232b733167221661327db7169761672316161122221622227671166131222116222167211b6b21b77116223161721b6b11221116221167311661112122162331671217dbb1212116231161711229622112177611211122296123111621116411129761,
  0x11110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111,
  0xbd76177221662113d7716631377231b962177222b7111773216631177232b761177331b176167221b7311673226161167231b7331672126613167321622222222166112672116222122211b6b2261721b6b2122121661116731162211221116916167121623312122162313617116231121211229622112229621211212296167111621112111129761,
  0xb1111773113db117db21b321177221b312166311b3111b7111b3321b9611b3311b7611b3331616113db71b73111222266131bb1616732112222bb611122226721176b116222176b21222117eb7166111b6b2167311b62b162211b6b1122111662b1b771166b3161711616b162311122222121166b1129621bb71267111bb171621111222221111,
  0x71721b69637721266311773116976216d71b916177221b7111672216161177231b7611672316613177321b731167321b317177331b7331672116962222221622216172166111222116223167311b6b21221216221167121b6b1122111623316171169611b77116231121212229622121129621671112296121121621112111229761,
  0xb1111122213db1112221b321112221b31217eb11b311112221b711112221b331112221b7611122211222112221b73111222167211bb61112221122216611112221122211222122211122211222112221622111222112221b6b11221111222112221bb1216231112221bb111122216711112221122211222162111bb71112221,
  0xb6961717127edb27721161611672216976171721b961167231b711177311b217167321b761177221b176167211b731177231661116172162221222216962167311622312221169631671216221122121be77161711b6b112211169962b971162311212212296267111296212121122961b7712621112112129761,
  0xb1111616113db1167221b32117db11b312177211b311166112b3321b7111b3311bb621b333167211bb161661113db71b73111221262221bd6b1673111221262231122122221166b216221176b116171176b2169611b6b112211176b316231166b1167111bb112296213dbb121211b96b1621111221221121,
  0x67221b9621717117edb167231b963173db1bd761673216b31677211b7111672116611171721b761161721b176177311b731167311b317122221622316712169161222116221161711b6b212212162331bb761b6b11221116231167111699612122129621b97312296121211621112112229761,
  0xb111112211122111221112211122111221112211b3111122116611112211b711112211122111221112211122111221112211122111221112211122111221112211122111221112211122111221112211122111221122111122111221112211122111221112211bb111621111221112211,
  0x7632167212b916167321763317db11661116721176332717116962261721b711167122b217167311b761177211b176167121b731122221b31716171162211222116961116d71b6b2122121b62b16711162311221112296221222296212122122961b9171621112121129761,
  0xb1111673213db1166111b321167211b312176331b311177121b3321bd761b3311b7111b3331bb61112122b761129e716223166b2177211662b16221166b3122211616b162331b6b216711166b1162311b6b112211176b112962176b21212217eb716211176b3121211,
  0x771117623167211b96117db217632161721769617db3176331673116962177121b7111671216963171711b761161711b1761222216221122212b3171222116233167111b6b212212162311bb761b6b11221112962116d71229612122162111b971129761,
  0xb1111121213db111212177111121217db1112121b31117eb111212112121b3311bb611b7111121216171112121b7611121216221112121b731112121671111212166b1112121772111212112121b6b112211112121bb211121216211112121b2b11,
  0xb96316172176311bd7313d7616731176231771113d7626712162221be7616916161711b711177971b2171222226221177121b176167111b731122211b317166d716231122121b62b1bb761b6b11221112296176971621112122129761,
  0xb1111b96113db1167311b321176311b312167121b311162221b332177111b331176321b3331b711166b3162211616b16711129e716233166b11222111211262311b6b2171711b62b129621b6b112211112112621111211277211,
  0x6731169632bd1717163167121629617db1176311617113d761671126223177db26961177111b711167111b217122221b761176971b1761222116231122122b6b212212129621bb761b6b1122111621117712229761,
  0xb11111211112111121111211112111121111211112111121111211112111121111211112111121111211112111121111211112111121111211112111121111211112111121111211112111121111211112111,
  0x76131bd7116963161711762117db217613376971622317db31b9961671116221177db13d76122222b711122221b2171222126231177111b176166971b73112212122961bb761621112211129761,
  0xb1111617113db1162221b3211bb631b312176211b311167111b332162211b3311b9b6166b117631111222b7111bd6b162311112222221129e7176321b6b2177111b62b162111b6b1122111,
  0x7d171716117962279622bd721761316711179622bd731622117962266d6179622623312222216d6122221b7111222123d76122211b761129e71b6b212212162111bb761b6b11,
  0xb1111112213db111122167111bb611b312111221b31111122166b117eb11762111122111221112216231111221b7111beb112221111221b7611112216211111221b7311,
  0x696116711179621796217962179621622117db1179621796217962179621796217962176211222217962179621b7111222117962179621621112212179721,
  0xb1111761113db11bb611b32116221166b11bd721b311171611b3321bd731b331162311b333122221729617621172961b71117296162111b6921b7611,
  0x733217916179161761117333179161bd7116233179161791617d72162311791617916122221296217916179161222116211179161b6921,
  0xb111111211112111121111211112117611111211b31111121111211112111121111211112111121111211112116211111211b7111,
  0x62211796117961179611796117961179611796117611179611796117961179611796117961179611621112221179611,
  0xb1111733113db11be721b321173321b312162311b3111bd711b332176111b331122221b3331621111112222211,
  0xbdd7162331733117de727ed716231173321799617db112962173331229617d711621112221221861,
  0xb1111111213db11be711b3211111211112111121b3111111211112111121621117eb1111121,
  0x799617322162311732227de7173311296217db21229617332162111bd71121861,
  0xb1111623113db1173221b3211be711b312173311b311162111b332122221,
  0x7321122962732122962173221229617d971621117331121861,
  0x111111111111111111111111111111111111111111111,
  0x29621731222296173211621117321221861,
  0xb1111731213db1162111b321173211,
  0x33d71621117312121861,
  0xb11113d6b13db11,
  0x21861,
]

private def depthFiveReplayRows3 : Array ℕ := #[
  0x1000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x7cb41b6631b6321b7321b77310146101461b334122221b73310146101461014610146122231014610146101461014610146122321014610146101461014610146122331014610146101461014610146123221014610146101461014610146123231014610146101461014610146123321bb241014610146101461014612333101461014610146101461622210222124221014612242101461622310223124231014612243101461623212b221243212342101461282216233122b212433123431662216422163221002210242124721244212832166621664216462164421663216432163321000216463164431,
  0x1462114621b6321b3221b732114621146211462122221146211462114621146211462114621b3321146211462114621146212232114621146211462114621146211462114621146211462114621146212322114621146211462114621146211462114621146211462114621146212332114621146211462114621146211462114621146211462162221146210222114621242211462114621146212242114621146211462162321146212b2211462124321146212822114621662211462164221146216322168221002211462102421146212832114621663212b42164321146216332168321000212b431,
  0x16621b63211662116621b732116621166212222116621166211662116621166211662116621166211662116621166212232116621166211662116621166211662116621166211662116621166212322116621166211662116621166211662116621166211662116621166212332116621166211662116621166211662116621166216222116621166210222116621166212422116621166211662116621166216232116621166212b221166211662166221282211662164221166211662163221166216922100221166211662166321283211762164321176211762163321694216932100021,
  0x1421b632101421b322101421b7321014212222101421014210142101421014210142101421b332101421014210142122321014210142101421014210142101421014210142101421014210142123221014210142101421bb2210142101421014210142101421014210142123321014210142101421bb32101421014210142162221014210142101421022210142101421014212422101421014210142162321014210142101421662210142101421014216422101421014210142163221014216822101421002210142101421014216432101421014210142163321014216832101421,
  0xb6321b33417eb41b3161b7721b732122221141611416114161b7731b73312223114161141611416114161141612232114161141611416114161141612233114161666411416114161141612322114161141611416114161141612323114161141611416114161141612332114161141611416167641bb2412333162221141611416114161141610222166621677411416114161242216642162321141616622114161646212b221623316422122421282212432122b2163221642316632121421243310022129621643212862128321024212972163321287216142124721,
  0x11000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011,
  0xb7611b7711b3161b766166761b6311b7311b772122212b317176b6122211b7331b77310141201412b33122232167661beb6122312014120141222311b777167671beb71014120141223221014120141267761014120141223211bb2120141201412677716662123321bb16101412b62b10141262221233113dbb1bb1710141201412622310222167621014126622101412622110221124211674212241164221623312b22124231674316632128221623112b211243112341122421282112962122b112862121421662116421163211002110241124711,
  0xb441114611b74111461114611b6311b3211b731114611146111461122211146111461114611146111461114611b3311146111461114611146112231114611146111461114611146111461114611146111461114611146112321114611146111461114611146111461114611146111461114611146112331114611146111461114611146111461114611146111461162211146110221114611242111461114611146112241114611146111461162311146112b21114611243111461128211146116621114611642111461163211682110021114611,
  0x16611166111661116611b63111661116611b731116611166112221116611166111661116611166111661116611166111661116611166112231116611166111661116611166111661116611166111661116611166112321116611166111661116611166111661116611166111661116611166112331116611166111661116611166111661116611166116221116611166110221116611166112421116611166111661116611166116231116611166112b211166111661166211282111661164211166111661163211166116921100211,
  0x1411014110141101411b631101411b321101411b7311014112221101411014110141101411014110141101411b331101411014110141122311014110141101411014110141101411014110141101411014110141123211014110141101411bb2110141101411014110141101411014110141123311014110141101411bb31101411014110141162211014110141101411022110141101411014112421101411014110141162311014110141101411662110141101411014116421101411014110141163211014116821101411,
  0xb31613d6b1b7611b631128e71b76613cb71b7711b73112221166621b317114212b7721b733122321666311421214212b77311421222311616611421214212142121421223221142121421223212142126762123211661611421214212142126763123321622211421266221674216176123311622313dbb16623167431671610222162211642216632161771142120221166611642316633167171242116641162311643216621128221646112b211296216421122411282112431122b1163211617216631121411,
  0xb14111241112411b63111241112411b32111241112411222111241112411124111241112411124111241112411b3311124111241122311124111241112411124111241112411124111241112411124111241123211124111241112411124111241112411124111241112411124111241123311124111241112411124111241162211124111241112411124111241102211124111241112411124111241124211124111241112411124111241164211124111241112411282111241163211124111241168211,
  0xb217166631b6311b76117773128e71b76616166122211b7311b771122122b3171b771222121b7331b772122312b7333661612231167621b773123222671636773223221676316773323212bb2226222223211617616772166221bb1616222123121671616773166231bb3226661123311b7771617716632164221622116641128661671716633164231623310221167611623136621164321623110212124211674116163164211296212b211286212296166311282116321122b112431129761,
  0x142111421114211142111421114211b3211142112221114211142111421114211142111421114211142111421114211142111421114211142111421114211142111421114211142111421114211142112321114211142111421114211142111421114211142111421114211142111421114211142111421162211142111421114211142111421114211142110221114211142111421114211142111421114211142111421114211142111421114211142111421163211142111421114211,
  0x69e31b63111216112161b76117db3112161222111216112161b73111216112161b77111216112161b733112161121612231112161121611216112161121612322112161121616661112161121612321112161121616222112161121616641112161121616632112161121612331112161121616221112161121610222112161121616621112161121610221112161121616231112161696216421112161121612421128221286212b211692211316163211282112863164311,
  0xb1411b63113cb113db117c2b1b7611b321122211b7661b3121b7411b731132b1122121b3171b77117eb71b7331b331122311b733366611be2b16716176b6123221676136773123212bb621b773223211bb2216222123122bb6316771223121bb6116223129661676117772223311bb3216221116961bb131bb71166211bb331674110221264321623130221162b6162311021226421122962663116b16129621662b124211229612b2112821263211222b12821129761,
  0xb63113d6b1b21712221233db1b76112221128e71b76613cb7177171b73112212166611b317122112b7711b733122311b7712be6b166221b7721141226641176b61141226623177721141222321162221bb161663217773167611231216223164221663311412214961233116221164231662116741164212022216233164321616311412262b6102211623116421166311149716b1610212129621617212862128221242112b21163211643116141128211,
  0x111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111,
  0xb71117771122212b217133db122211b76116772128e71b7661beb6166711b73116773166221b3171b331222111b7331b771166231bb622677122322167611b772166321bb632622212321177631b773166331642216223123121643226771166211642316221123111bb112777216163164321623310222162b6177731663116421162311022116b16122962021226172129621021212862122961616116431162111021112411129761,
  0xb4111b71113cb113db111412122211b3211b761114121777111412122121b3111b731176b11141211412122111b33116761114121b7711141211412114121141211412114121141212321114121141211412167711bb61166211141211412114121622111412123111141211412114121141211412166311bb711642111412162311141210221114121141211412114121141216161114121643111412162111141210211114121,
  0x7db21b71117db111116122211111617db31b76111116111161221211116111161b73111116111161221111116111161663211116111161b7711111611116162221111611116123211111611116166211111611116123121111611116162211111611116123111111611116166311111611116164211696211116162311111611116102211696311116161611111612862164311111611116162111282216961102111,
  0xb411128e31b71113db11222113cb31b321173eb167611b312122121b7661b311122112b7311b332122111b3171b331176b21b7331b3331beb11bb6216771176b3164221b771223211bb631b772123122bb61176b6123121bb21162211b62b164321b773223111b2b116233102222bb111bb72102221bb3116231166b2161721bb73102211641222962166b316431122961021216822162111021126412129761,
  0x6622161771b71112221176621b217166231beb61b76112212176631b76616632114112b73112211128661b31716633167711b733123221622216422166211b7711bb16123211622316423161631777117716123121622116432166311b773162b6123111623316421114112149716b16102221623116172161611bb171776210221129621643112862122961776310212162111641212863128221,
  0xb41111161111611b71111161111611b32111161111611116111161111611b31111161111611221111161111611b3311116111161166211116111161111611116111161123211116111161111611116111161162211116111161111611116111161123111116111161111611116111161162311116111161111611116111161102211116111161111611116111161162111116111161111611,
  0x773217616122211b711133db166321773317166176711b76116771166331b17611496122111b7311b331266211672216222121221b7331622336163167231622312321177611b77116631167321622112312162b61b7721b62b16421162331231116b161b7731616116172162311022217716177711661316431129621022112862122961661126412162111021212863129761,
  0x141111411114111141111411114111141111411114111141111411114111b3111141112211114111141111411114111141111411114111141111411114111141111411114111141111411114111141111411114111141111411114111141112311114111141111411114111141111411114111141111411114111141111411114111141111411162111141111411114111,
  0x3cdb122211286617db11b711173db1b962122121b2961161126621116112b9631221113cb7116112b731116112161127671116112161126631116112161122321116112161126221128671161126421116112b972161611b2971161122311162961b973162311161126916164311161121611229621161122862102211696111611262111161122863161711,
  0xb4111222113cb11766117eb21b7111b321166211b2171b31217eb31b7611b311122111b17616222121222b7311b331166311b2b616223176b11673216221323211bb611622117eb716421162333616116b161b7711b62b161721b771223111bb12162311662b164311b177102221bb13129621616b177611bb71102211289626211166b116171129761,
  0x222113d6b177221662113c771b711122121766116722161631b3112b761122111622217732166311b3312b73112122162231673212121277eb2b733123211622116421161611149716b16176711623316172166131b7711bb96123111623116431166112b772129eb102221296216412128621b7731682220221162111617116611129761,
  0xb4111161111611116111161111611116111161111611116111161111611122111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611116111161111611123111161111611116111161111611116111161111611116111161111611162111161111611116111,
  0x33311beb61616317731133db122121b711114d7166311772216222122111b7611b332228e71673216223121221b73112867161611672116221121211b73316233366131617216233123121bb21262313beb7167311623112311161712b771166b1264121296210222128621b77216611161711621110221128631b7731,
  0xb4111333113cb113db117eeb166311b3211b71117e2b1b3121b217122111b3111b761121222b3321b176161611b331167211be2b162211bb6112121177eb17732176b1162331bb2212312162313673117eb7162311b2b21231112296264121616b1b7711bb32166111229616171166b1162111bb33102211bb711,
  0x3cdb1333117db21b29617db11b916173db1b71117db31b9611221110112201122616112867128e71672113cb713c77162211011226962121211011220112262331011226963167311691610112262311011220112223111b9712b97116611169b612862161711011220112262111011222863102211,
  0xb411128e31772113db11221213cb31b32117eb11b7111b312122111bb621b31112122267211b332121221bb6316221121212b7311b333121211b31716233166b216731114d7276b11617126231176b21bb2112296223111772322962176b31617112296166b11bb1116211102212bb311bb721,
  0x76321bbe713331122121622217721161611b3122b71112211162231672116613114971b76112122162211773113cb71b3332b7311212116233167311211223c771b733123121623116412166111229626b96123111296216171128621229616411202221621117733128631b7711,
  0xb4111011213cb1133311011217db11b3211b961101121221110112101121b31110112101121622110112101121b3311011210112121211011210112101121011210112166111011210112176b11696110112123111011210112166b11b97110112162111011210112101121,
  0x717116222122121333112867176321672116223122111b7111b311276331772116221121221b7611b331228e71673116233121211b73116231366111773116231121121b733114d71b62b16171129621231112862122961022227723162111022212863129761,
  0xb411128e313cb113db11672113cb31b3211bb62122111b3121b711166d71b3111bb63121221b33217721166b21b3311b176166111b3331b731166b3162311b3171211217797177311b62b129621bb21123111229617722176b2162111b2b110222129761,
  0xb916167211b96317db21333117db1169e7122111696217db31b711101112bd761673116963101112661110111228e7121211b9b610111262311011126961161711b976169b61296210111228621231117db710111262111b97212863164111,
  0xb4111763113cb113db113d76133311b321122111b2b61622117e2b1b7111b311166111bb611b3321beb21b7611b331121211b176162311beb31772112296221121bb2212962166b11286212296123111b2b216211176b116411129761,
  0x2212162231617217631173331333112211162211673116611167d71b711121221623317171176321b3312b76112121162311617117633122962b73112112129621772112862122961b73312311162111641112863129761,
  0x1111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111011110111101111,
  0x331317332166111673116221122111333117333176311671216233121221b7111b332276231617116231121211b7611b333276321717112962121121b73112296176331671116211121111b733129761,
  0xb1111771113cb1162211b2b6122111b3211333117eb21b3121bb61176311b3111b71117eb3162311b217121211b3311b761166b1129621b1761211212296167111b62b162111b31712111129761,
  0xbd71162211bd72169161221117db127db1133311bd73112222617116961112222b7111122223c761212111222212222b76111222228621671113cb711222262111122222863121111,
  0xb111166b213cb113db1122111bb631b321166b3177111b31217eb1167112b311116d61b7111b332121211b2171b3311beb1167111b333121121b176162111b62b1b731129761,
  0x7613173311331312211162331617117621173321333112122162311771117163173331b71112121129621671117631122961b76112112162111b17610763129761,
  0xb1111122213cb11221111222169611b32117db1112221762111222112221b31111222112221671111222112221b3311122211222162111122211222112221,
  0x617116233122111331317331176131671136231121221333117332176211671112962121211b71117333171631771116211121121b761121861,
  0xb1111bb631221113db11bb611be731b32113313366b11b3121671117eb11b31113331321211b3321b71112112262111b217121121b3331,
  0x7916122111791617916162311bd71179161671117916179161333117d721b9221212117916179161621117d731b923121121,
  0xb111122111bb6116231166b1167111b32117161128623733117eb2133311b31112121128962621117eb31b7111b3311,
  0x221116231167111be17173221331312122129621331337161173311333112121162111146927613173321,
  0xb1111122111221112211122111221112211122111221112211122111221162111122111221112211,
  0x3311173211761113cb3229621212212862173221761122896262111212113331173311,
  0xb111133111be711732117ddb176111b321133131b3e71621111469221211b3111,
  0xbde71331111212228621732117de717db21621117db112863121211,
  0xb111128e31331113db11be7113cb3162111be72133131b3121,
  0x2862173121331112122162111bdd712863173211,
  0xb1111121213cb11621111212112121b3211,
  0x3cdb162111212213311173121,
  0xb111128e313cb113db11,
  0x2863173111,
  0xb1111,
]

private def depthFiveReplayRows4 : Array ℕ := #[
  0x100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x7cb4122331b6631b6321b7321b773133231166611666123221b3341b6331b7331166613332116661166612323116661166611666116661333311666116661233211666116661166611666116661166611666123331166611666116661166611666116661622210222124221bb241224211666116661166616223102231242311666122431166611666122341623212b2212432123421166611666123241166616233122b2124331234311666123341662216422163221002210242124721244211666166231642312b6212b7216662166421284216442166321643216332100021666316643128431,
  0x3eb2122331b6431b6321b3221b7321b7431332313eb312322114241b633132b21b7331142413332114241232311424114241b332114241142413333114241233211424114241b333114241142411424114241233311424114241142411424114241622211424102221b6b2124221142411424114241224211424102231b6b312423114241142411424162321142412b2211424124321142412342114241623311424122b21142416622114241642211424163221682210022112821024211424166421142412442162b21644212b421663211424164321668216332168321000212b43166331,
  0xb77217cb41b632169e317db31b732132b61332312322132b71b63313323323232b7331111663332123231b73331116633323233221116667642333312332111166676433333323332622221116611166233316222311166666220222262221111666662302221b6b216642224221bb2416223166423bb7610223122421bb771242312b2226232166641662322b2212243161672243216674162331234216622122b21224326422166621222b163221664216922100221646216423102421644212b62124721663212b7212442164321696212bb216332169421693210002124431,
  0x3322116621b632116621b322116621b732116621232211662116621166211662116621166211662133321166211662116621b3321166211662116621233211662116621166211662116621bb2211662116621166211662116621622211662116621166210222116621bb421166212422116621bb3211662116621166211662116621623211662116621166212b2211662116621166216622116621166211662164221166211662116621632211662168221166210022116621166211662166321176211762117621643211762129421176216332117721683211772100021,
  0x33221b63217eb41b7721b3341b3161b73212322133231b6331b3171b7731b77617eb76b73312323133321b7771b7333233226666177672b7eb223321333316664162222233126663266422667612333166633b6b626222166741bb661664326762202221b6b21b6b61622310221224221bb241bb76102231b6b316422262321bb7716662164223224212b2216622166421623312b21224321642216462122b21662312342163221644212433164231646310022166321234312962164431024216432161741297216282124721633212b921669216433124421,
  0x3eb2133221b742169e31b3221b772111241232213eb3133231b74311124132b21b7731112412323111241333211124111241b332111241112412332111241333311124111241b33311124111241233311124162221112411124111241bb6211124102221b6b216223111241bb72111241242211124102231b6b316232111241664211124166221112412b221112412242111241642211124124321112416742111241632211124121421682216922111241002211124129621128216432162b21024216682129721112416332129421694216832169321,
  0xb63213322173cb177741b31613db7123221b7321b63313323166741b317176b166663223231b7331664223332123322bb662664236166223321622226764133331233126762266433333332333162221616726622202222b6b22b77726662102221b6b21b77736623202212b62b16642124221022316232166172662212b2226462166431242312b2216233164221662316742122421616712432122b21632216423166321674312243121421243310022129621643216633161771641612143102421297216332164331614212b92128421,
  0x1100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011,
  0xb7611b771133211b3161b7661232213db71b6311b7311b77213323166432677612321177661b9672b7331b7731333116167262222233216662177671b7eb12331233331b6b62622212331166631664217776102222b6b22b6b616223102221b6b2166431676217777166221b77726221102211242116167122411674216623164221623312b221242316432261761674316632164231623112b2112431123411224216177169221643212962122b116962121421118216417166211642116321100211024112471124411,
  0xb4411b7611b7411332113eb1123221b7421b6311b3211b73117eb71b772132b2123211b74316662132b11b7331b332233311b332123321be6b166631b331166421b333262221b333123311776b16166101116bb621b6b61676210111602221b6b2166221bb762bb631b62b162211bb76102211b6b112421101116642210111622411011162b221bb771663210111664231666b16231166b222b21168223243116822123411bb6b122421676b122b11668216621162b2164211128216321168211002111281102411,
  0x7db11b7611b316133211b7711b7661b63116662123212b73117db723323123211b31717db736663176b61b7331664213331123321bb6616617261661b7eb16222166431333312331167621662b666233b6b6162231616716622102221b6b21b7771661616742162211642326623102211b6b116422124211674316233166171663212b221224116423124231617716231164212663312b2117776164321243116417129621234116621122b11224216421166611777716321166411692110021164611,
  0xb44111661116611166113321116611b631116611b321116611b731116611232111661116611166111661116611166111661133311166111661116611b3311166111661116611233111661116611166111661116611bb2111661116611166111661116611622111661116611166110221116611bb411166112421116611bb3111661116611166111661116611623111661116611166112b21116611166111661166211166111661116611642111661116611166116321116611682111661100211,
  0x66631b3161b76112322133211b6311b7661b77116166166172b7311232113323166431b3171b7721bb661b96716762123321333116167162221b773166161b6b63676312331166221b6b616223167421b7761664126176102221b6b21661716221167431b62b1642216716102211b6b11b777162331617712421164231623132b221663316421262311671716661164321224112b211662116641129621222b124311642116461122b1161431234116321164411243316172122421,
  0xb14117db113d6b1b76113eb1133211b741177721b3211b7711b74212321132b2167621bb6617773132b11b7721b743123321b332133311b331223312b331166221b333223311b3331bb621b333366171b6b2266231766b202221b6b2162211bb76264221b62b1bb611bb76102211b6b1162331676b3bb7117dbb324211132162b22166b22623116822266411bbb6166211bb6b22b211682212241166b2164211616b224311662b16741162b216321166b31214116821169211,
  0x6643169e3123221b7611b6311332117db3167621616716616123211b73117db713323177721676317673333133233216222166412333116742161761661716966123311622316422366231674316716164232169620222162211642216632161771b62b1696716661102211b6b116423166331671716231366411242112b2216231164321662112b2126461162b61696212b2112962164211692216741122411681612431122b116321161721663116986111821,
  0xb1411124111241112411b6311124113321112411b3211124112321112411b73111241112411124111241112411124111241112411124113331112411b33111241123311124111241112411124111241112411bb211622111241112411124111241112411124111241102211124111241112411124111241112411bb311242111241112411124111241112411124111241164211124111241112411124111241112411124116321112411124111241168211,
  0xb21717db1176632b6311b7611771713321166412b7661232113db7166171b7311b7711662217672262221231212966264222b7331b772133311b6b6162231233116661164232717627772166321642216221102221b6b2166411776227773166331642316233102211b6b11642126761102122662116432162311021212421162b6122962674116163164211296212b211241316816122961222b166311617216321122b11243116412222411,
  0xb1411232213d6b1b63113db11b76117d6b133211b321123211b741166221b3121b731176b21b771132b11231217eb7166611b3321b733176b3133311b331123311666b166321b333166411b6b2262211beb7302221b6b2166331766b1bb611b62b167611bb76102211b6b1166211676b1643217dbb162311662b267411682222421166b326421166b2129621682212b211bb77166311bb6b16172166b316321162b2122b11616b124311,
  0x2322177161b63117662267721b761176721332112321167161b96716661167731b73117673133131b7711717617167216962b6b616223166411333112331177621642212966176b61622116432233331022216761164231169617177162331642126621102211b6b116432162962674116231162b616163102121776226421124211777312962168161663112b211229616172124131222b163211641226921222b1129761,
  0xb14117cb21b63117cb116661112161b761112161232117cb311216112161b741112161b73111216166411beb21b771112161b332112161beb11bb62123311beb31bb22112161622111216112161bb631bb211b6b21b2b21bb6116621112161bb1211216102211b6b11bb321bb7216231112161bb131bb711642111216166b21bb731242111316168221131612b2111316166b31bbb21632111316162b211316164311,
  0x66221b6311b2171777117663177db2b761123211332116641162221617713db7164223b731123121663217672162231b771129661642216761123311333117673162211b77211696164231717610222166211642126233167411b62b1643217762102211b6b1162b61623110212269621642117763102121663116b16129621717712421161721229612b21169221641226321177721241316431129761,
  0xb1411b63113d6b1664113db1166231be77123211b321133211666b177711b312166321b7411b731132b116761176b2164221b3321b77117eb7123311b33116221176b3164231b333166211beb7167411b6b21bb611bb76264321b62b161631bb76102211b6b11623111121664211766b16631166b21bb711616b229621662b161721682212421166b312b21166b1263211616b16431162b2161411,
  0xb6311662317db1177411642227662123211b7611be771332116717167611761717663123121b7311642213313177711b31717167116961233116221164231662116741177161767216962202221b6b21643213333176b61b62b176731bb7610221162311642116631102122717616b1616296102121296216172169222771717762164122242112b211632116431161411222b177631,
  0x11100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111,
  0xb71116717166321b96716222123211b962177db1b76112312233111642216223123121b963164322b73116771166211642316221123111b7eb276171b7331b771133311643216233102221b6b21b9721bb7627771166311642116231102211b6b11b973177161b7731661326172129621021216916164122229610211261611643116211102111241116697171761,
  0xb4111b71113d6b17db113db112321133db166331b3211b7611b696133111b312167711b311266211b3111b731176b1162211b33212311176b2177611b3311643217eb7133311b3331bb611b6b216631176b3264211b62b162311bb76102211b6b1162961616b277711662b129621616b30212166b31616116822164311616b16211166b1302111bb6b124111,
  0x7db21b71116423232331232117d761642217616167711b7611767113311123121b1761642313db712311262211be7713313123111697616432177962b7eb16233162b6133311b77117761164211696217d771623116b1613333102211b6b116172169631b1771296216412261611021212296164311779617771162111617126922102111bb921,
  0xb411111161b71117cb21232117cb111116111161b321111161b76117cb31331111116111161bb621b311111161b73111116123111beb1111161bb631b331111161b7331bb61164211b6b21bb21111161623111116166b211116102211b6b11b2b11111616161111161bb111bb7216431111161bb311bb711621111116111161bb73102111,
  0x7661164221b71112321166211b6961622313d771b916164231b761123121331116421262211231123db7164321b731123111663117671162331be771b7eb164211b733102221333116b16162311b77116296161721bb7610221161611b917129621b772133333643117761102121661316171262111b7731696116412129761,
  0xb411166211beb61b71113db117661133db177221b3211616317d6b1b7611b312133111b311264321b311166311b332223111b33213313176b1164211b3311bb61176b2176711b6b216231166b2161721beb716161176b3102211b6b112962166b316431166b12b7721616b102121682216211162b22bb7112997677611,
  0x73322b962123211b7111642313233116d71b21716421276611231216221164321331113d771b176162b613db7123111b7311642113313102222b31716b161779610222162311617213331102212b62b1767116916102211b6b116431166131b771222961b97312996202121621116412166112b177129761,
  0xb4111116112321111611b7111116117731111611b321111611622111161111611116113311111611b3111116112311111611b7311116111161111611b331111611623111161111611bb2113331111611116111161102211116111161111611116111161111611bb111621111161111611bb31111611,
  0x7632123211b296164212b711169e7166311673216221177311b961162b61b761116d7133111642116233123111696216b161b73113d77161611617216231102221b6b217db71b73310221233311643112962102211b6b11b971122961b771133331641216211102121166927dbb129761,
  0xb411123211be761663113db11b711133db162211b321123121b312276331b312164211b311233111b311123111b332261611b3321b731166b2162311b33110222176b1166131b33316431176b2133311bb76102211b6b1122961be7716412176b3162111682210212166b11bb721,
  0x232113d76273321b91617db11b711162b613133123121b217164211bedb123112b76116b1613311123111b1761617216296116d7162311641223313102221b6b2164311bb9613d77129621617123331102211b6b1164121696110212262111b917133331b771129761,
  0xb41113ddb17db217dcb1622117eb21b71117cb11b32117e2b17db31b2b61616117eb31b7611beb21231111611266b21bb61162311b3eb1b7311beb31b3311b6b2166b3177eb1bb211b62b1b2b21bb76102211b6b11bb121161126211169eb166b1129eb1bb111,
  0x3231162b6162211bd731b963164211b711177211616116b16176321231123133361721b761123111331116412262311772126916164311b731177311b6b21617122962116d71b62b164121b73310221133311b9721621113d771166926171129761,
  0xb4111622113d6b1642113db116161133db1b7111b321131331b312277211b31217632166b2123111b311133111662b164311b33217633166b31b7311b331129621bbb6177311b33316961176b1102211b6b116211166b11617116822166111,
  0x64211323117db213d7616b161b961123121b711173321661317db31b217164122696312311162311643113311166d71b1761779713db7102221b7311641213313169b6122961bb176bb7610221162111617116611116d7129761,
  0xb4111161111611116111161111611116111161111611116111161111611116111161112311116111b3111161113311116111161111611116111161111611116111161111611116111161116211116111161111611116111,
  0x16d61bd171313117331176311717116296173312b711123112313316731162311231116611361712b7611b9b61331116412176321772116961173332b73110221266111617116211102211b6b1164112b7331,
  0xb4111771213d6b1313113db117331166b2176311b3211b7111662b162311b31212311166b3176231b3111b7611616b133111b332102221b6b2166111b33117721166b1162111b333102211b6b1176331,
  0xbd7216233177971313112312116d617331169161bd731b7111be97131331231113d76164121be76177122b7611733223311102221b6b21617113db71b7eb162111641123313102211b6b11,
  0xb4111be73166b21b2b6131311bb1617db117eb21b32117eb11b7111bb6112311173eb1beb217eb31b3111be761b7611beb1133111b6b2166b11bb21262111b62b1bb211bb76102211,
  0xb96116731172962231213131161712623117d7317296273311b7111231116611177db17631169b61b692261711b76117171133111669716211177d713db7173331b7311,
  0xb41117621177e31231213db113131166b3164121b321166111bbe7123111b312129621b311261711b31117631166b11b7611b332162111b331271711b3311b9321,
  0x7962179621231217621164121661117db1179621796216961123111b7111733117962179621796217962179621771216211173321331117972179721,
  0xb41110112166111011213db110112176211bb611b3211011212311101121b7111011217331101121b3111011216211101121b76110112133111,
  0x6231177111729617296172961bd721313116171176211231117296172961b7111bd73131331733116211102221b692172961b7611,
  0xb411173211616b1696113db117711133db131311b32112311166b1176211b3121b7111b311262111b311173311b6921b4921,
  0x21121791617321179161bd711296217916131311231117916173221791617d72162111791613133102221b6921,
  0xb4111be7213d6b1bb61173211b3e7166b1101112231117eb2173db17eb1162111beb21b711173eb1b3111,
  0x3113167112716117d7117de72732112296123111313117321262111bd171b692264111b7111,
  0xb4111bb61166b11be7213db1171611bbb6123111b321162111b312264111b3121b9211,
  0x796117961179611796117961179611231116211164111313117961179611,
  0x111101111011110111101111011110111101111011110111101111,
  0x2296121112311316711162111211117de717312221861,
  0xb1111671113d6b1621113db112111133db1b9221,
  0x211126211133d71311312111121861,
  0xb11113ddb13d6b11222221111,
  0x166927311121861,
  0xb111121861,
]

private def depthFiveReplayRows5 : Array ℕ := #[
  0x10000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x7cb413cb411646132321b6321b73212332116461164611646116461164611646132331b6331b7331233311646116461164611646116461164613322116461622210222124221164612242116461164611646133231164616223102231242311646122431b6b21bb241223413332116461623212b221243212342116461b6b31232411646133331164616233122b212433123431164612334116461164616622164221632210022102421247212442116461242411646166231228212b6212b7210243124731666216642164621644216632164321633210002100241644416663166431,
  0x3eb2112441b6631b643132321b322123321b7431b7731124413eb3112441b3341124413233132b21233311244112441124411244112441124411244162221b3321022211244124221124411244112441224211244162231b3331022311244124231bb621b6b21bb721224311244162321124412b2211244124321bb63123421bb7311244112441623311244122b2112441243311244166221124416422112441632216822100221128210242112441247211244124421124416642162b21646212b4216442112441663212bb2164321668216332168321000212b4316443112441,
  0xb66317cb4111461b63213232123321b73211146111461b7731b33411146111461b63313233123331b733111461114611146111461114616222111461332210222111461114612422111461114611146162231114612242102231114611146124231b6b2111461114616232111461333212b221222411146124321b6b31114612342162331223413333122b21662211146124331642212324123431632211146169221002211182166421024216423164621247212b62164421244212b72166321664310243164321696212b821633216942169321000216633124341,
  0x164211642116421b632116421b322116421b7321164211642116421164211642116421164211642116421164211642116421164216222116421164211642102221164211642116421242211642116421164211642116421164211642122421164211642116421623211642116421164212b2211642116421164212432116421164211642166221164211642116421642211642116421164216322116421682211642100221164211642116421024211642116421164216632116421164211642164321174211742117421633211742168321174210002116431,
  0x1662116621b632116621233213232116621b73211662116621166211662116621166211662116621166211662116621622211662116621166211662102221332211662116621166212422116621166211662116621166211662116621166211662162321166211662116621166212b22133321166211662116621662211662116621166211662164221166211662116621166216322116621166211662116621002211662116621166211662166321176211762117621176216432117621176211762117621633211772117721177211772100021,
  0x3eb21b7421b63210114123321b32213232101141b7321011413eb31b7431b6331011412333132b21323310114162221011410114101141011410114102221b3321332210114162231011412422101141011410114102231bb6213323101141623210114124231bb72122421011412b221bb6316622101141664210114124321bb7316422101141646210114123421011416322101141644216822169221011410022101141663211282129621011410242162b21643210114169621668212472129421633212b92169421683216932169821,
  0x3cb41b63216676123321b3341b77213232133eb1b73216674176b61b6331114222333111422b773162221b7761b733111422bb22211422be6b102221b77711142233221b3312022121142224221114221142202231666211142262321b6b212b222114222423166421662212b2212242129eb133321b6b31646216422124321664316623122b212243167421632212142164631642312433161671663210022164212674312962121431617416432102421228216633129721628212214163321247212b9212b8210243122831,
  0x3eb21b6321b3141233217eb41b3221b316132321b7641b73213eb31b633176b6123331b31716222176b41beb2102222b7331b776167761be2b102221bb221b33216742233221b777167741332b12422164222bb621b2b216232167432b6b21b2b616622166172bb721b62b12b221bb32162331b2b41642212b2126623162313243216432222b21bb331632216417264231222b16822122962bbb2164212002212966129621bb2b164321232b162b21229610242162b6129721169616332129641294212b9216832129761,
  0xb6321b33412332169e317eb41b31617db3132321b7721b7321b6331677612333162221b3171776411641232331b773166621677411641202221622317767116412beb71332216642166631164122422102231623211641266221b6b2164621664316164116412242312b2216233164221662316742133321bb17122421164122432122b216322164231663216743133331671416922121421243310022129621643211182161771696212296169231228210242129721633216433161421694212b92129821,
  0x110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011,
  0xb7611b77113d6b16777166621b7661233127667132311b6311b73112331167422beb22666316642176b6132b1232331bb2226223102221b3322beb32616616643167621b776133211767716221102211242112966222411b6b2167631674213323164221623312b22124231bb71266161b6b1161761674313331164231623112b21124311234112242166171641616177133331643212962122b1124331214212243122961232b1641716621164211632110021102411247112441129761,
  0xb4411b7611b7411b7711114213eb1111421114211142132311b321123311114211142111421114211142111421114211142132b110222111421bb221114216622111421114211142162211b3311022111142124211114211142111421224111142111421114212b22111421bb321bb611b6b11bb711114211142162311114212b21111421243111142123411114216922111421114211142122b1111421114211142166211114216421111421632116821100211128110241111421,
  0x7db11b761166421b3161b771123312b766162221b63113231123311b73116643167432b772167621b317162231674333233102221662216167161772b773167631bb2126221167421332110221166231b77612421164221bb161b2b126233167431224112b221663216617124231b6b11641612966162311bb171333112b21166331229622431164321222b12341129621641712242122b11662112296124331642116296121421632112282169211002111181166411,
  0xb441116411164111641116411164111641116411b631116411b321116411b7311164111641116411164111641116411164111641116411164111641116411164116221116411164111641102211164111641116411242111641116411164111641116411164111641122411164111641116411623111641116411164112b211164111641116411243111641116411164116621116411164111641164211164111641116411632111641168211164110021116411,
  0x16611166111661116611166111661116611b631116611233113231116611b73111661116611166111661116611166111661116611166111661116611622111661116611166111661102211332111661116611166112421116611166111661116611166111661116611166111661162311166111661116611166112b2113331116611166111661166211166111661116611166116421116611166111661116611632111661116611166111661100211,
  0xb44117db11b3161b76117c2b13eb11b7411b6311b766123311b32113231177eb1b7311b771267421beb2177431b31710222132b1166231bb2216221176b61b3321beb3164221b6b2202211b331133211b2b21b6b21021222421129661bb421b62b12b221bb611bb721bb321623112b21224231bb71122411776b12b211b776266211bb33166411222b124311b777164211bbb2164611662b1234116816163211232b1644116821169211bbb31,
  0x77171622213d6b1b7611bd77111412b6311662212331111412b771132311b9671b7311114121141266171662310222111412b77216221111412b73316422176b61114126632102211b97617772133211b6b2111412642312421111412663312b221666117773162311b6b112b212643212423166411662112b21122411114123331111412646116421124311229616143122b116816167411632112141169161617212433122821,
  0xb1411b31617cb1169e71b76113eb11b631173eb123311b7661b3211beeb132311b7421b731132b2167431b771202221b317162211be6b3beb11bb62166321b33216177176b6102211bb211b33116741233211bb63166331b333124211b62b1bb611b2b1162311bb721b6b11676b166211b7761bb71162b612b211bb3112962166b2164211222b16143122961243116816122b1162b216321166b3161721b77716821129761,
  0x662217db113223166171b7611b6311733322331162231b7661662316743132311b7711b73117717171761022216221164221663216177132331b772166611296617742102211623316423166331b6b2133211664116421216961242112b221623116432166211b6b1164611bb71262b6177721242312b21129621642116143167411333112296122411777312431122b1163211617216631166b123333129761,
  0xb141112411124111241112411b631112411233111241112411b321112411124113231112411b73111241162211124111241112411124111241112411124111241112411022111241112411b33111241112411332111241112411124112421112411124111241112411124111241112411124111241164211124111241112411124111241133311124111241112411632111241112411124111241168211,
  0xb217169e316773132131b6311b761123311766317db3166611b76610222261771323116422162211b77117db71767216432266411022126717132331642316233102211bb1617673171761b6b216761166b2233211643216231102121242116822277621b6b1169621674113313164211296212b21124131bb171692212296169631b776133311617216321122b1124311698612241177721,
  0x11411114111141111411b63111141123311114111141111411b32111141111411114116221111411b73111141111411114111141111411114111141111411114110221111411bb21111411662111141111411114113321111411114111141124211114111141111411642111141111411114112b21111411bb3111141166311114111141111411632111141111411114112431111411,
  0x23312b217162231b63113213123311b761166411674126422102222b766162211773313231102221b7311bd771be6b1b771167611169616233177323323310221166211b3312b97616432102122bb12262311674113321102121616312296224211642112b21229eb129621bb712331312b2116631122961241316172169161b97716321166b123331122b1122861b7761,
  0xb141166411b2171b631169e71233117c2b1b76112966173331b321162211b766177711b74113231162333b73111696176b2132b11b7711b2b61662117eb7102211b771264321b972267411b331162311bb61161631b62b13321176b6164211b973224211bb321296216816166311662b12b211bb71169221766b124131bb331632116412262b21616b13331129761,
  0x7332112161b631112161233117741112161b7611121616221177321121611216112161022213231112161b731112161662117771112161b771112161022113233112161b7331b6b21623111216112161b77211216164211332111216112161b6b11242111316113161b7731131612b21133131131611316113161632111316113161131611316164311,
  0xb141129661b6311b2171233113db1132131733226221173eb1b32111696177411b176102221b31216621164212b73110221267411beb1164321b317102211b332132331bb2116231167eb1b331176b3164211b62b10212166b2133211b2b11b6b11b17712421168221bb411229612b21166b31bb711bb31163211222b12413162b216431129761,
  0x74331b63116633123311761617c2b26221177231b76116423174332beb22662110222164212674113231177321b73116432169761bb161616310221162b61b771162311b6b216962164211b77127617166311021216b1617771133211b6b116963161721242112296162b222b21169221b7731632116986177161643112413129761,
  0xb1411b63117cb212331116961622113d771767110222266211b3211674117cb3102221b1761b31217722232311b7411b731132b117732162b6102211b3171623117723264211bb61166311b331166b216b16102121bb12129621662b1332116beb1682212296124211b17712b211bb13163211bb71164311222b16141129761,
  0xb6311b962123311622117722166211674113213173eb2b761166313b9631767116233164321616317333132311bd6b2b731167eb276b1202211623116421166311b6b2132331b7711b7331b97217741102121296216172166132b6b1133211b772164122b9731242112b2116321164311614112411333131b7731,
  0x1110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111,
  0xb711123111766117db1164212b2171b916133db13213173321b761102221b31223213362b61b17613d771bb16132311642116231102211b3322767116b161b6b2162961b3312323316172129621b7711b97127eb7264122b6b1102112b91713311164311621110211124111682127761129761,
  0xb41112311164212743217ecb177311b2171766117c2b1bb621b3211b761162b6174331beb2166311b176164211bb22132311b31110221176b1166b21bb611b3321b317161721b2b2176711b3311021217eb71b771122961616110211264311bb321621117723202111617122411129761,
  0x23111b711173311697616432174321b217162331773113213102221663117332116d716421169621b176162311772213231102211b7311733313d7716172169631b317129621772313233102121616112296166b12643110211269b61621117732133111021116613129761,
  0x321113dcb1b711133cb1733113db117cb11bb6216631173312b321173eb1642116161373321b312162311bb6317433166b21b3111bd6b1b731167eb176b11bb21129621b31716161176b21b3311229616431168221b6b11b2b1162111617126613176b3102111bb721,
  0x3211111161b7111bd7316631173311b96311116111161642117432111161b7611111616231177311111611116111161022113231111161b7311b6b2161611772211116111161111616431132331b9721b7331b6b11621117723111161b77111116102111,
  0xb41113211162b61b71117cb213db1169e7164211b2171b9611b3211321316b161623117cb31b312132133bb221b176102211b31113231164122b731116d71b332176b11643112296102121b331168221bb121621113d771b97117eb716412129761,
  0x3d7613211177211b71116421174231be97133db1733116b16166b326231171721b76116172174321beb12616110221164122bb2123231177311b7311643117433122961661310212161712bbd7162111b6b1169611641212286129761,
  0xb41113dcb132111bb621b71113db11772117cb1102221b2171b321166b2161721bb63161611b3121717216412202211b1761b311166b313231177971bb211b332177311b62b176b11682216211116d71b6b1176b21b2b11b3331,
  0x743117322132111b3d71b71113d761b96110222162311772116161173311321317eb32b76113d7627331202211296216431174321733213231122961b731169b61b62b102121621117731174331b6b113233129761,
  0xb411111611116113211111611b711111611623111161111611b3211116111161177211116111161111611022111161111611b311111611116113231111611b731111611621111161111611b33111161111611,
  0x16d61b96313d6b13211173221b711102221bb161bd731779713d76169161b31223213173311b761102211b311268222bb961b6b21bbb61b332232311641216211102121b33127972222861b6b11,
  0xb4111be7316172166b21321113db11b711169e7174311bb631b3211b21716431166b31bb611b31210221167eb107631beb11b3111b176164121bb2116211168221b7311b832366b1129761,
  0x716317dcb26231171711321117db11b711173221771226431174311b217129621be6b13213102211b761173311717126412169611b176162111772113231102121b731173321,
  0xb411162311b2b616613166d61321117eb21b711116d6173221b321129621bb61174311616b1022117eb31b76113d76173311b311162111b17616822166b113231129761,
  0x73211b96117db21bb161643113211116112b711166d6129621717116b9617db3177db10221174311bbb61b7611b6b21621117331116112b17612286161711,
  0xb4111796217321179621771213db113211179621b71117cb11b321179621641217962102211b312179621796216211179721b311168221bb21179721,
  0x74211bb1613d6b173211b822166b123211177121b7111641217163122961be6b102211b823116d616211171711b7611617117431129761,
  0xb4111bd711b3e71742117dcb173211616b132111bb611b7111b321177121beb2102211bb2216211166b116171116d6166111b3111,
  0xbe17166b1202221296216412174211732113211122961b711168222bbb610221162111617116611173221b492121861,
  0xb41111611116111161111611116111161111611132111161111611116111621111611116111161111611116111,
  0x296210222179161bd7117916179161791617916132111732116211102211791617d72179161b6921,
  0xb4111696117db2274131bb61166111b3e716171166b1132111b3211b7111799610761121861,
  0x22216611173121b82216171174131bbb6162111bd7213211102211b711173211,
  0xb41112296177111be72166b113db1162111641127413169e71321117eb11,
  0x7161179961bb961669716211177111be1717db112286102211,
  0xb41117961179611621117961179611796117961179611,
  0x33cb2621113d6b133d717db217161121861,
  0x621113dcb1be711bde71228613db11,
  0x7411273111b822121861,
  0xb41110112101121,
  0x21861,
]

private def depthFiveReplayRows6 : Array ℕ := #[
  0x1000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x32221b74611466114661b6631b6321b7321b77311466114661622210222124221146612242114661b3341b6331b7331146611466114661622310223132321146612243114661146612234114661146611466114661623212b2212432123421b6b21bb2412324114661146612822114661146616233122b213322123431b6b31233411466114661146612823166221642216322100221024212472124421146612424114661146612832166231642312b6212b7213332124731286212872166621664216462164421663216432163321000213333164641286312873166631,
  0x3eb213222128e31b6631b6431b6321b3221b7321b7431622213cb31022213eb312422101461b3341014612242132b21b733101461622310146102231014613232101461014610146122431b3321014610146162321014612b2210146124321b6b2123421bb24101461b33312822101461623310146122b210146133221b6b312343101461662210146164221014616322168221002211282102421014612472101461244210146128321014616662162b21664212b42133321014616442101461663210146164321668216332168321000212b431333312964164431,
  0x14241322211424114241b632169e317db31622211424114241022211424114241242211424114241b633114241142412242114241142410223114241142413232114241142411424114241142416232114241142412b221142411424124321142411424123421142412822162331142411424122b211424114241332211424114241642211424128231632211424169221002211182114241024211424114241664211424128321244211424169231644212862114241333212872128421643216962128b2163321694216932100021286311424133331,
  0x14621146213222114621b6321146216222114621b73211462102221146211462114621242211462114621146211462114621bb221146212242114621146211462132321146211462114621623211462114621146212b221146211462114621243211462114621146212822114621bb3211462166221146211462114621332211462114621146216322114621682211462100221146211462114621024211462114621146212832114621146211462166321146212b42114621333211462114621146216332114721683211472100021146312b431,
  0x3db61b772132221b6321622213db7128e73b7461b732102221b334176673b7761b773124221b633162231b777166661b7732b733102231616426664122421b7733323212b2226232164222b6b2267422646322b22162333bb661b6b21674232432122b22623312822166221234212224122b216662164221b6b312142233221664216322128231662312343164621002216663164231777426442102421664312b621283216632124721286212b72161641643212442128721333212bb2163321289216692124731689210002124141,
  0xb74211662116621322211662116621b32211662116621022211662116621166211662116621242211662116621166211662116621166211662116621166211662116621323211662116621b332116621166212b221166211662116621166211662166221166212822116621166211662164221166211662116621166211662133221166211662168221692211662100221166211662116621166211662166321176212832117621176211762164321176211762129421176211762133321177216942168321693211772100021,
  0x29e7162221b632132221b7721777413db71b334102221b732176b61662227777162231b633124221b7731b7761bb6636221302231b73316764166232b7771623212b222323216742322421bb661666212b221617622822266221677416233166421243212822122431642216663122b2164621234216623164322632216643133221644212862264231616410022164631234316632164212296212214102421283212862164321212412972161741247216633128721633212b9213332128921244216433169921,
  0x6222101421b6321014213222101421b3221014210222101421b73210142101421014210142101421242210142101421bb22101421014210142101421623210142101421014213232101421b3321014216622101421014210142101421014210142101421642210142101421bb3210142101421014210142163221014210142101421332210142101421014210022101421014210142101421014210142101421643210142101421014210142101421014210142163321014210142101421333210142101421,
  0x11241b63211124111241322211124111241022211124111241b73211124111241b633111241112412422111241112410223111241112416232111241112416642111241112416622111241112412b221112411124122421112411124164221112412822124321112411124167421112411124163221112411124121421112412823133221112411124100221112411124129621112411124164321286212832102421112411124129721628211124163321287211124169421284212892133321,
  0x3eb21b632128e3173331b742132221b32210222114161666213cb31b73213eb31b63311416114161b74312422132b216642176b416232114161b7331141616622114161141611416132321b33212b2211416162331b6b2164221141612242114161282211416124321b333122b21bb24163221b6b3164231141616632168221214211416133221141610022114161296211416164321128212862162b2128321668210242114161297211416163321296412872129421614216832124721,
  0xb6321666216774128e71733313222102221622317667166232b7721b73216642166631642226623376b61242210223162321bb66166221b7731646216643161641642326614177722323212b2216233164221b6b21674216463161671149622822122421777322432122b2163221642316632167431617416714166161282312243121421332210022129621643216633161771286216617122961283217774121431024212972163321643316142128721286312b92129761,
  0x11000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011,
  0xb7611b77116623229e71622310222132211733313cb713db7161661b6311b7311b772166221bb66162211022112421176b6122411642322866261671b7331674216623164221623312b2213231128222b6b2164322661612b21261761282216632164231623112b2112431123411b6b11b77712866166171641612821166331643212962122b1133211214212862162b6122961286711492228321662116421163211002110241124711244112872129761,
  0xb4411b7611b7411b77113cb11022213eb1132211b7421777213cb31b6311b3211b73117eb7162211014120221132b2124211b743167421bb2122241132b11642210141262331766b12b221b332132311b6b2167431bb16166321b331128221b62b162311666b12b211b333124311b6b11234116822122421bb1712821101412296210141222b11676b133211668212142162b21662111282164211662b163211682110021112811024116683124711,
  0x7db11b761169e7169e31b7711b82217db32322117db313cb71b631128e737db7162211b96712866202211b823169673242117db73286636422169661011162241101116011162b221b8321282223231101116697626423169622282216231169671286612b211b83312821224311b97717dbb123411692212821122421149736962122b11286212867133211694221182164211692312832163211149716921100211118116942102411,
  0xb4411146111461114611b74111461114611146113221114611b6311146116221114611b73111461102211146111461114611242111461114611146111461114611bb211146112241114611146111461132311146111461114611623111461114611146112b211146111461114611243111461114611146112821114611bb31114611662111461114611146113321114611146111461163211146116821114611002111461114611,
  0x6622173321b76110222166161bb66128e71b771132211b6311622113db716623173331b731102211764326422116962b7721242116617162331643226632176b61b73312b22162313642312241177721323112b21262311282216633167412286222b2111496164321b6b117773124311222b1296212821166211234112862122b1166611642112242121412332116641163211283216143121421646110021129761,
  0xb44111661116611166111661116611b74111661116611322111661116611b32111661116611022111661116611166111661116611242111661116611166111661116611166111661116611166111661116611323111661116611b331116611166112b211166111661116611166111661166211166112821116611166111661164211166111661116611166111661133211166111661168211692111661100211,
  0xbb6617643102221b761173321662317733162211b631132211b77113cb71642216233302211b7311733316632164322623317673124211b77212966164231286612b2217742176b61b6b2164212623112b21232311282212241164321666112b21177431282126621162b612962166411243112821128621642112296122b116461123411614316816163211232b13321164411224216172129761,
  0x141101411014110141101411014116221101411b6311014113221101411b3211014110221101411b73110141101411014110141101411242110141101411bb21101411014110141101411623110141101411014113231101411b3311014116621101411014110141101411014110141101411642110141101411bb3110141101411014110141163211014110141101411332110141101411,
  0xb82227db1169e3169e71622117d771b4962b631128e717db3132211122163cb7102211b821369671b73117db712866176721122162867224211bd772b83222b221149612822262311b9b626296266411b83122822166211b9b63697612b211696212867122411132166922164211286212821124311149711492267411696312812263211133166923121411118212832133211,
  0xb14110222128e31622113cb11b76113eb11b631129e7173321b741132211b3211022113db7166611b7421b731132b216633114212733317eb712421132b1166411bb16162311b6b2164321b3321662111421228221b62b132311b33112b2116822129621b6b1164211b333122411766b128211662b124311bb17122b1162b216321166b316172114212663116821121411,
  0x222162211642216632161771b7611b6311666117732129661733213221102211623316423166331b7711b73116641176431773311696173331242112b221623116432166211b772164611076712296228221b62b176b61323112b2112962164211b6b11674112862114971229612821122411b77322431122b116321161721663111669277421232b129761,
  0x622111241112411124111241112411b63111241112411124111241112411022111241112411124111241112411b7311124111241112411124111241124211124111241112411124111241112411124111241112411124111241164211124111241112411124111241112411124112821112411124111241163211124111241112411124111241168211,
  0x333173311743317723171661b6311b76117771166331642316233102211321217332116961773216231376171b7311b7711662116432162311021212421173331b6b21773316696171671b7331674116163164211296212b21124131b1771b6b116816122961222b1149222821166311617216321122b112431177712224116412229761,
  0xb14117741128e31733113cb11b63113db11b761173eb2623313cb3102211b321167611b7411777113db7166211b3121b731176b2162311bb1610212132b1124211b6b2167411bb12261631b33216421166b2129621682212b211b331128621b6b11bb72129eb166311b33312821166b316321162b2122b11bb17124311616b1bb731,
  0xb9671b96217db11b822173311b296173db1774117db32b496102211b821114d726621114972b8231733216296214d73623113c7726963267411b83222867124211bd771b832164211692222822129621b9b61629612b211b8311b497166311b9732b833161721691612821163211b97336921222b11286312812224311,
  0x142111421114211142111421114211142111421114211142110221114211b3211142111421114211142111421114211142111421114211142111421114211142111421114211142111421114211142111421114211142111421114211142111421114211142111421163211142111421114211142111421114211,
  0x7432114d7103331b631162331772216621173311b76110221176412643217433167411321210212262311772316163173321b7311021212296264211b6b21b7711242111497129621282216631173331286212b2112296161721b6b117771124131222b1632112821166922b17712863122b1129761,
  0xb1411bd73128e31662113cb11121613db111216112161022113cb31b8211b32111216112161623111216112161b7411696211216164211121611216132b1112161121612421113161282216822128621131612b21113161b8311b3311131611316163211131612821162b21286311316164311,
  0x7731162331b6311033316741174321643217696202211b76117331161631772216231176711321213c77174331642112296202121b7311733216631177231296210211224211b77112862161721229612b2117741173331b6b117732163211222b12413128211286316431129761,
  0xb14113cdb1b63113d6b1773117cb113db11bb6210221133db1b761173eb1b3211bb2217cb31b312264211b6b22b3121bb63166311b3112bb211b6b2132b11bb61176b21b332224211b62b1b7711bb1212b211b3312b2b11b6b1163211bb32176b31bb721282113cbb1b7721,
  0x69e31b6311b82217db117641169e71bd76102211b963128671b82117db316962164211b823114d7166311149713cb71021216296128222b73113c7716963176711b83212822124211b97217d7612b21169221b297163211698616923264311b83312821161411,
  0xb1411b631128e31732213cb11bb6213db110221114122623113cb3164211b321166311bb1617331166b2132121b3121021213db7129621b7411b731132b1128621682212822176b2124211b33212b2111412263211b6b1164311b33116141162b2128211,
  0xb631166961717217423173221033310221162311642116631177db1b7611149717641177311743217331132121021212962161721b6b2114d71b73110211222961772217433173321242112b211632116431161411b7711b73316697129761,
  0x111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111,
  0xb71113ddb166311642116231102211033317322174231717217696166d71b761173222b6b22617212962102121321117331174321773112296102112b731128221616116431162111021112411173321b6b117722129761,
  0xb4111b711128e31623113cb11022113db110333166b21732213cb3174231b3211b7611662b12962129e7102121b312132111b6b21733116822161611b31116431176b1162111b2b1202111b332124111b6b1173321,
  0x7db21b711114971b9631022113c76169e71b9611bd731b821173221696317db31b7611797226916102121b8121b9b6132111797223cb7173311797222822162111797226922102111b8131b972124111,
  0xb411114121b71111412102211141213db117cb1177211141211412114121b321114121b76111412161611bb611b3121beb11321111412114121141216211114121b731114121021111412114121,
  0x16d6173211b7111022112296261721743117797103331be97129621772116161173221b7611021212296164311b6b2167d71321117697162111282216613173311b73110211129761,
  0xb4111b822128e31b71113cb11b96113db117d73111161b82113cb31bd731b321128621111617721111161b8121b31211116111161321111116128221b3111696111116102111,
  0x6172166d6102211b71117321161611641222962176971033317321274311643112296102121b761173221b6b217721162111021123211128221742316412129761,
  0xb4111b2b61022113d6b1b71117cb2173211bb6317cb11bbe7164311beb21b3211bb6117431167eb1b7611b6b2162111bb2113d761b311232111beb31b3111,
  0xb822102211b961179621b71117db117962173211b82117962179621796217962102121796217962162111797216961164121797212822132111,
  0xb41110221128e31296213cb11b71113db112862114112732113cb31bb611b3211021216822162111b6921b7611b31217431129e7173221,
  0x221129621643116613173122b7111021222296171711716317321103331021216211164121b692173212b76110211221861,
  0xb41111161111611116111161111611b711111611b8211116111161111611621111161111611116111161111611bb211,
  0x33117312174211771212296102122b711173122699616412162111021210333173211b69217171121861,
  0xb41110331128e31731213cb11742113db11b71117cb12621116822102121b32110333166b1173211,
  0xbc33103311bd7117916173121696117db1162111791617916102121b823179161b6921,
  0x14111141111411114111141111411162111141111411114111141111411114111,
  0x7413133d71033113c73162111771137996173121b71110212121861,
  0xb41117d71128e31621113cb11bd71166b11b821116112b7111,
  0x7d97162111669710331133d71741316171121861,
  0x62111bb61166b113d6b103311be7213db11,
  0x7961173111796117961166111,
  0xb4111661116822173111,
  0x3c72121861,
  0xb4111,
]

private def depthFiveReplayRows7 : Array ℕ := #[
  0x100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x334311446134331b822173331b6631b6321b7321b77316223102231242311446122431144611446122341b823114461b3341b6331b733114461623212b221243212342114461144612324114461b832114461144611446114461b6b216233122b21243312343114461233411446114461b8331144611446114461662216422163221002210242124721244211446124241144611446114461224411446166231642312b6212b7210243124731244312434128421234416662166421646216442166321643216332100021002416644102441646412843164441,
  0x3eb2101441224210144103331b6431b6321b3221b7321b7431022310144124231014413eb31014412243101441b334101441b633132b2162321014412b22101441243210144123421014410144101441014410144123241b3321b6b21bb72122b2101441243310144123431014410144101441662210144164221b333163221682210022112821024210144124721014412442101441662310144164231014412b62162b21666212b42166421014416462101441644212bb21663210144164321668216332168321000212b43166431014416463101441,
  0x69e7134331b66313e6b122421b63216223173331b732102231b7771b773124231b74326622232b712224132b2222431b633162321beb61b73312b221beb71121422432122341b6b222342122b22b332267422bb72262331b6b212142222b21232416822224331121426622123431bb4616422169eb1bb47163221b6b3169221002211182162b2202421121426623124721666216423124421664212b62167641646212b7211183164421024316744166321247312bb216432169621288216332169421693210002169241644310024121441,
  0x144211442114421b822114421b632114421b322114421b73211442114421144211442114421bb221144211442114421623211442114421144212b22114421144211442124321144211442114421b8321144211442114421b33211442114421144216622114421144211442164221144211442114421632211442168221144210022114421144211442102421144211442114421144211442114421144211442114421144211442166321144211442114421643211442114421144216332114421683211442100021144316633114431,
  0xb77213cb417cb4162231b6321033317cb32b746102231b73217333132b61b776124231b77312b22232b7162321b63316422276b42bb6222b221b7331322b264632b776224321b2b6222241bb4226233123421bb722b6b216622122b216766122141bb241642212433167641666212beb163221234312324166421662310022169622677416462164231024212314166631644212b621247216433266431663212b7212442122b61628216432102431296612bb21644316332128821669216147168921000212443129761,
  0x24221b6431b772111641b63211164103331b32210223111641b73211164122421b743124231116416232111641b6331116411164132b212b22111641b7331116412243111641243211164162331bb621662211164123421b332166621bb7216422111641bb24111641664211164163221bb631662316822169221b333100221bb7311182112821644211164102421116412b621116416632162b2124721116412b7211164164321294212442166821024312bb216332111641694216832169321698210002111641,
  0x2422116621b8221b6321166211662116621166211662116621b7321166211662116621623211662116621166211662116621166212b2211662116621166211662116621166216622116621b83211662116621166211662164221166211662116621166211662116621632211662116621166211662116621166210022116621166211662116621166211662166321176211762117621176211762117621643211762117621176211762117621176216332117721177211772117721177211772100021,
  0x3eb21242217c2b1b63217eb41b7721b3141b3221b76417cb31b3161b732176b6162321bb2212423176b4122421b3171b7731b77612b2217333261762b774166221b6b2262331b2b212432123412224312966264221b7762b3321b2b61234216177266231b62b163221bb32124331b2b416822116962642312296200221243332343164172663216421229621bbb21024212471262b21296616432122b61297216986224721622b12942162b61633212b921024312964168321169616882129761,
  0x6764124221733213d6b17eb4169e31b7721033317db31b316133eb1623217eb72666216623324231733317764167741224212b22166221664216423232b1262331776716663129662243216422164621b6b212243122b21662316643164322234216322164421bb24116962243316423169221b6b31bb1710022166321616711182123431296216443122241296610242164321692312214169621297216633167141118312472163321617712b9216942102431288216932129761,
  0x3eb211214124221b7421733211214166621b3221b7721121416232112141b7321121413eb311214166421b743166221121412b22132b212242112141623311214164621bb62164221121412432112141b6b211214122b21b332167421bb721632211214121421bb63164231682212433112141663211214100221b333167431bb731296211282121431121416432162b2102421121416633166821297211214112141121416332129421247212b92128421683212882112141,
  0x3cb41b6321242213d6b1b334173321b821214412623216642133eb114412b73211441266221b63312423114412bb2122b221646211441262331664312242164221b7331b7761662311441224321674216614122b21646311441263221616712243164231222b121421663211441224331674313dbb10022161741296612962167141682126432166161214316633122961024216177162b61297216282116961633216617128641643312b921247216142128821,
  0x3eb21b6321b31412422168e31b74217eb41b3221b3161033317cb3166221b7641bb2213eb3164621642322423176b612b221b317132b21641636422176b41bb6212b21222421322b164631b776124321b2b6122b21bb42163221b7741bb721b62b166321222b168221b777169221b2b41243312966100221bb4312962121422643216641212821232b169621229616682162b61024211696129721622b163321296416433116941614212b9216832129761,
  0xb6321b8221777212422102231623217eb416622173321646216643161641b7721b7321b6331b823177731242312b2216233164221662316742164631616712b212b7731b7331bb422b8321b6b212432122b2163221642316632167431617416714166161bb7126421229661b8331214212433100221296216432166331617716416166171232b12296162b6116961644122143102421297216332164331614216134161141b77722b92129761,
  0x1100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011,
  0xb7611b771162211022112421173eb222411b7661b77127db31b82117332167631b6311b731164221623312b22124231bd77322412b317169661623136616173331617616743166321b6b21623112b21124311234112242129661b62b1b7761b831166171692216177166331b6b112962122b112433121421696211696111821229616976124333692316417166211642116321100211024112471124411694216692129761,
  0xb441162211b7411022117c2b124211b31613eb11b766122411b771266231bb221b6311b3211b73117eb712b2211696224231be2b1bb621b31716743176b6166321b2b216423132b1162311224132b21129661243116421223411b62b168221222b166331bb32164321b3311b6b11bb71122b11169612433162b61214212296162b21232b166211bb33164211b77716321168211002111281102411681612471129761,
  0x73311b7611022113d6b1b7711242117733166231b7661661616422122411b63116233173321b73112b22164322b772124231b2b2266321b31712b2126423176b616617162311b6b21b73312b211642127772124311bb3226633123411222b16432122421bb71229621b6b112141222b1162b617773124331229616621121421232b1642112243177962632111281269211002111181162b120241129761,
  0x14411144110221114411144111441124211144111441114411b821114411b631114411b321114411b73111441114411144111441114411bb211144111441114411623111441114411144112b21114411144111441124311144111441114411b8311144111441114411b331114411144111441166211144111441114411642111441114411144116321114411682111441100211144111441114411,
  0xb822102211b761173311764316422124211b7711b74127672162331b63110333177331663212b221b731173321641616423124231b77212b212767316231166b2264212b6b21b83212b211b733173331b49726432124311b7731222b164171296212341162b61b6b116621122b1122421229616921264211243311282266611683226321121421681616641161431002112243129761,
  0xb44110221168e31b7611b316173311b7411242112b222b7711b7661b63117cb31b7421b32112b221b7712b731129661224117eb7132b212b21262311b2b61b2b2167412b6b2132b112b21176b6164321bb42168221b62b124311222b129621bb61166211766b123411b331166611bb71164211bb43122421662b166411b77616321168161128216821169211243330021129761,
  0x22111661116611166111661116611733112421116611b8211b6311166111661116611166111661116611b7311166111661116611623111661116611166111661116611166112b2111661116611166111661116611166116621116611b831116611166111661116611642111661116611166111661116611166116321116611166111661116611166111661100211,
  0x22113ccb17cb11b3161b761164322623313eb112421173eb1b6311b7661b7711be6b2b3211b7421bd77167412b73116421262311bb2117332174333224111696164321229622b211b74317d717682216621162b6129621b2b1124311bb72122412663136421122961b3311733322341162b21614316816163211bb31124331bb731682111282161721b7761,
  0x33117db11b316176171b761161771beb6129661242117331133db1b766177161b771103331bb2126421271671623116717166611169612423173321bb161b6b21224112b211662116641162b610767129621bb72276b6177171243116421164611b6b117176122b11614313dbb168161234116321164411232b11282224331617216921129761,
  0xb141103311b31617723129661b76117c2b13eb117d6b124211b741173311beb2166611b3211b7711779626231116961b7311b2b6164321b771266411b2b2166211beb312b21132b1122411b8323bb421b62b164611bb61164211b177124311bb321b6b11662b122b11b331167411bb711632117333221411232b1617216821124331bb331,
  0xbc33103311b96717166164231666117723166331b631124211671716421273311b82311696162311664117642164321b73117732166211bb16124231b6b21771612b211646117167129621b77212241164211b733177331614312296124311674116816122b11b83317797263211b773169161617216b961214116631129761,
  0xb1411b3161033117cb116633102122b76113eb11b63116421224211bb621b7411b1761b321128867643217722266211b7421bb21132b216461162b6177321bb6312b2116822132b1166b2164211b62b1bb611b743122411b3321b4971bb72124311b177122b11bb4116321166b31bb71177322663117796168211b3331,
  0x74321732210331166411b296162313b7611b6311b821177711242112b2216231164321662117331164611b312269761b7711b7311bb21369621b6b21242312b2112962164211614316741169221b2971222b1b7721b73317d771b8311b6b112431122b11632116172166311733316923169861232b1b7731,
  0xb1411124111241103311124111241112411b6311124111241112411242111241112411b3211124111241173311124111241112411b73111241112411124116421112411124111241112411124111241112411124111241112411124111241112411632111241112411b331112411124111241168211,
  0x16961642127db11033117322167611b631166211643216231102121242117cb323d771b176162b61be6b1b8121733117433167411b731164211296212b211241317db7262961b31716816122961b813173321bb7227732166311b6b116321122b1124311bb7122241161413b177129761,
  0xb1411b217169e3116d716621169e71b63113db11b821177db10212173eb12421162b61b3211b1761674113d77103331bb21164211b3121b7311682212b211779612413168161bb6112296169631222b166311b2b1173321b332163211bb72122b11b97322431164122b331129761,
  0x66211bc3317cb126432103311b63116231173221b7611021217432167411242117722161631b1761bb1616421103331779612962173311b73112b21174331b7711b8321b972166311b3171222b16172169161bb72263211b6b11b733122b11b3312777112431177321,
  0xb141164321b2171773117ecb1623113d76267411bb221b761116d7176711b2b6124211b321164211b1761b8121b74112962169862b3121b2b212b2113d77166311bb611b771132b1177411b3171b81317eb7163211b7712b6b11bb32122b11616b176b3129761,
  0xb3d71742316741162311b63110331177311b821102121b76117322166b326421124211bb161743217671129621616b20333177221663112b211b731173311692216172124131b771174331b317163211b297164122b6b11b831122b11b733173321,
  0xb14113ccb162311bb621b63117cb11033113db110212122962642113d7627322166b21b32112b21229621bb631bb21168221b7411b31212b21122961b7311614137331176b2132b11222b163211b3171b2b1162b21b6b11b332122b11bb721,
  0x623111216112161b6311121611216103311642111216112161b76111216112161773112421113161b81211316113161b6b21743212b2111316113161b73111316113161733116321113161b8131b771113161b6b117433164311,
  0xb1411732117cb21b6311b21716421169e71b8211b2b6166b2177212663116b16129621b3211242117cb3177311b176161721229612b211b74116922116d71b7311b62b16321132b11733117db7177221b31716431129761,
  0x796227db12732113d6b13d761b96310212103311bd7316b161bb161b76117972266d71be6b12421173221b3122b6b21691612b21103331bb12277971b3112632116821216d71b9721241317331169212b6b11,
  0x64211be731b6311229627321166b217cb113db110331169b622962173212b7611bb631b32116822124211bb21173221beb112b211b31210333177d7263211b62b1b7311222b16431162b2124131b2b11,
  0x66311b6311743117d7316b16173211b821167d71033113d7616963161721b761171721779712296124211b6b21641222b21169221beb1363211698617641164311b7311773116141129761,
  0xb1411b63116b16177211b2b6174311bb22173211662b103311beb21b82313d761b7611b321166b316412224211bb6112b211b2b2163211616b164311beb3161411b7411b731132b11,
  0xb631162961bd1713d6b17db11296217721174311732110331133db10211222961b76113d761b8121b6b21242112b2116321164311614117322103331b3112222b129761,
  0x11100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111001110011100111,
  0xb7111617212962102121bb16116d6169161b2171bbe71229610331173211743117721161611643116211102111241113d76168212b1761b62b129761,
  0xb4111b71117962102121796217db11796213db11796216822179621033117962173211b3211621117972102111797212411179721b312179721,
  0x73121b711102121b96117edb1b82112296161611b21716b961643110331169b616211173211b76110211174311669712411177211,
  0xb41113ccb1b71116bb6161611bb631716313db1164311be731b8231798166211116d61b3211bb2110211166d61beb1121861,
  0x6161102121b71117312166b12643117cb12bd17171631b21716211173d7103311b6921b812102111b761173211,
  0xb4111b961122961b7111bb221b8211616b13db1169e7162111bb611661317c2b103311b32110211121861,
  0x643111116111161b7111bc72111161717116211111161b82311116111161b69210331102111,
  0xb4111bb6317421168221b7111b9b61621113db11bb6117cb1169611b217164121be731,
  0x3131bd711791617916162111791617916179161791617312169221b6921,
  0xb411168221bde726211133d71b7111bb6117421179961b823121861,
  0xbc313621117edb26961164121b71117db116611221861,
  0x621117c33164121be721b821102112b71113db11,
  0x741317311103131bdd7102112bc331,
  0xb411111611116117311111611,
  0x66113b69227db21,
  0xb411179611,
]

private def depthFiveReplayRows8 : Array ℕ := #[
  0x10000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x224313432103321733213eb712b222b6631b6321b7321b77316622233341623212b221243212342132b71343310333173331bb66222b22b3341b6331b7331b7733b6b22733326233122b2124331234317774223341b6b21bb24122242222b1616422343211822777726622164221632210022102421247212442164432b6b312247166142232b12244124722118322314266231642312b6212b721024312473124431243416282123441282412bb21666216642164621644216632164321633210002100241666410244166441628312834124441,
  0x3eb2134321b764103321b744173321b6431b6321b3221b7321b743162321166612b22132b41243213eb31234211666103331166617333116661b633132b21b733116661623311666122b2116661b832116661bb621b6b21bb721bb241233411666166221b3321642211666163221682210022112821024211666124721b6b312442116661166611666166231b333164231166612b62162b212b7212b42166621166616642116661284211666164421166616632122b4164321668216332168321000212b4316663117661664312964128431,
  0x34321222413eb6103321b7461224317332169e317db316232133431662232b2216462222341243213433132b71234210333122b222243273331b7eb16742262331214222324122b2164632642322433167423b6b212343166221bb241bb76264221bb6612334163221b6b616922100221118217dbb102421bb771b6b312472166231232b1244216423166621664412b62166421692312b721646216464102431644216746124731663212bb2124431643216962124341633216942169321000216463121441002416443111841,
  0x3432114241b6631142410332114241b632168e31b32217cb31bb221142412b221beb21b773114241243211424114241142412342114241b63311424132b2114241b2b211424122b21beb3114241bb62166221b6b21bb421bb7216422114241142411424163221142416822114241002211424112821bb63102421b6b31bb431bb731664211424114241bbb21244211424162b211424164421142412b4211424166321142411424114241643211424166821bbb316332114241683216882100021142412b4311424166331,
  0x24231bc3317cb4173cb103321b632162321b74616164273321b73212b221b776132b61b82313433124321b777132b7122b22033312342162331b7eb1b6b2273331b733122b216622121422b832166441b6b2164221bb661222b1232412343163221b6b61666216764161743002216623166421b8331233410242164231646216744162822247212b621644216663164332244212b721663216643122b61613420243164321284212bb21242412473163321644316692162b616892100021663316147129761,
  0x3eb21b7721b6431334313d6b162321b764169e31b32217db31b31412b22176b4122431b7431343313eb3124321b77416674132b2262331be6b12342132b2166221b743322b2168222bb621b6b6364221b6b2166621666b2bb721b332263221bb2416642168221692211282200221bb761646211282164231b6b3102421bb77164421b33322b621296422472162b2166321294222b72168322244212b42164321622b169621668212bb2162b4263321242b1694216832169321698210002122b4124431,
  0x3343124231b772162321b632103321667417774161672242332b221b732173321b334134331224316167324321b773162331b63316622167432b7eb1234216662122b21b733164221bb66177732b6b21664212433167741632212214166231bb24164621234316663100221bb761642312324164421b6b316643102421bb7712b6216433266321231416463124721616412b72122b616432162821644312442161471024312bb216332162b6166331221826174124731699210002166141,
  0xb7421166216232116621b6321166210332116621b3221bb2212b22116621b73211662173321166211662116621662211662116621166211662116621166211662164221166211662116621b83211662116621bb421632211662116621166216822116621b3321bb321002211662116621166211662116621166211662166321176211762117621176211762117621176216432117621176211762129421176211762117621633211772117721177216832117721177211772100021,
  0x6232169e7124231b632122421b7721033217db71677612b22166621b3161b73213433166221733216233167741243216642122431b77310333164221bb66122b2166631234216462177722b6b217333163221b6b61243316643177741644216922164231222410022161641234311182177771663212214129621232b10242161671244126443169231643216614129721696212472111831231416633162b61633212b92102431694212442161771693216433129761,
  0x3eb2173231b7421b63213d6b17eb41b314103321b32212b221b76416622133eb1b73217eb72623313eb3173321b74312432176b4164221bb6616462132b21bb621beb716623132b1223421b6b2163221b6b6164421bb762bb7216822164231b62b164631b332100221bb76166321b3312234311282129621332b164431128120242162b2164321666b161741b3331297216682162821622b1247212942163321676b12b92129641669216832164331242b124421,
  0x6774129e71b632124231777317eb4166421662212b22122421b31616663134331b7321b6b622966276b616462164221243216177276741664316623122b2122431733226164167421632212142116962767716463164231243316417266141616716632100221bb761642127764167431296212143129661232b1bb8216432102421bb77122241671416633129721244122214166161617716332124721212412b9212842164331024312114129761,
  0x6642111241b6321112416622168e3169e3111241b322111241b77217cb312242111241b7321112416422111241b633111241733211124111241bb6216742111241b77311124163221b6b21b733111241214211124168221bb721692211124111241bb6310022111241112411124129621b6b311282111241643211124162b21bb7310242111241668211124129721112411124111241633211124129421112416942111241683211124169321,
  0x66221b632129e71777212423173231646212b221033216643162331b77216164164221b73212b21266231b6331661416742124321733216463122b21033316167163221b7731b6b2164231b7331222b16632121421b8312674312433173331617410022129661671412962171772b6b316432122432232b1663312143122961617710242162b616416129721628216617163321644122864164331149412b921614212472122241,
  0x3eb21b6321b3141773313d6b124231b74212b221b322103321b742264221bb661b7721b7641b73213eb31224217eb7261671be6b124321b74317332132b2163221b6b6164231b6b216632166b22b73316822122431b743321421b62b124331666b100221b332129621bb24164321b6b316633112821bb17162b21641616682121431676b102421bb77129721b33316332129641643311694161421294212b9216832128421,
  0xb6321b3341717417742174731242312b221623316422103321674216463161671b9632b7721b7321b6331169627772122421b97222432122b2163221733216632167431b6b216714166161b7731b733164212692217773122431214212433100221296216432166331bb241118216617169621232b12296162b61692316441269761214310242129721633216433161421613411183169421669212b92129761,
  0x110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011,
  0xb7611b77116623164221623312b2212423133411b7661343110331173311b82317733166161b6311b7311b77216632164231623112b21124311234112242176b61b6b2173321b8321222b1bb76266171b73317772166331643212962122b1124331214212243164412b6b1173331b8331b9771bb9612142211812777316621164211632110021102411247112441169717628326816129761,
  0xb4411b7611b7411b77113d6b1334117d6b1b82113eb1134311b74210331133eb173311b7422b6311b3211b73117eb7162311b6b612b211666b12431132b2123411b6b21224216822173321b74326922132b1164321b62b129621766b122b11bb761b8311b3321bb611b6b11bb71162b21733311282166211b331164211662b16321168211002111281102411b3331247116683124411,
  0x7db11b76113341116962b771161761b31612423134311b766176721033112b212717617331169622be77262311b6b61296612b21164161642122431161771b6b21234110333176b612242173321696327177129621214121696122b11bb76162b612433164171b6b112142166211232b12243164211b77617772163211214226921100211118116816102411bb77129761,
  0x224117cb11b761168e31b74117c2b1b771173eb23431173eb1b7661beb21033117cb31b6311bb621b3211b6b61bb211be2b12b211beb11b7721b2b6124311b6b2168221beb3123411bb762bb421bb63132b11b62b1b2b11bb72122b11bb761bb321bb61166211b6b11bb411bb711642110111612821bb17163211bbb2168211bb7310021168822128116649202411,
  0x7642173221224112b22166321b3161b8211343112423164231641617732103311b631162311b6b617643173311b73112b2116633176721b8322b77212431164321717617733169221234112962176b6169621733212242122b116621176731b8311b7731b6b116421177421232b16923121421632117177166611733312243100211614316641129761,
  0xb44117db113ddb1b76113d6b122411b7411343113eb11b7711b7412b766133eb162311b742177321b321166331be6b12b21132b22764317eb716432168221243117eb72b3171676b129621b74312341132b116621166b2122b11bb761bb611616b264211b6b1166611662b1bb711766b1632111282166411682116921166b310021162b1264611,
  0x74171b96212b221b7611732212966134311224116821676421b771162311b631103311674123db7171671b96312b211b7311733111696164171b6b21b972124311b7721b832162b616621177171b62b1234116661122b11b7331642116921279796b6b116641124331b7731632116816161431697176461121421691610021129761,
  0xb44111661116611166111661116611b821116611b7411166116231116611b6311166110331116611b3211bb2112b21116611b73111661173311166111661116611662111661116611166111661116611166111661164211166111661116611b83111661116611bb411632111661116611166116821116611b3311bb31100211,
  0x743217db1171661b3161b7611343116633173221623117723124231b631122411b77110331164321b94212b21166611b7eb2b7311b7712662117331129621773212431166411b3171b77210333164211b943122b11bb7612341164611b1771b6b1173321632117733124331214122242164411692116172129761,
  0xb44112b2213ddb174321beb613431166b22623113eb1173221b7411b631133db164321b741203311b32112b211b74216621168221b7311b6b212962132b217331166b212431132b1264211beb716461132b11bb611b7431bb72162b2123411b6b1163211b33216441166b31bb71168211617211282122421,
  0x77221be762b31616661134311b8211b6961169613d7717d761b6311242317db31b176166411662112b2112241162b6169621be771b73117617169221222b16461164211243113d97722961b29710333122b1177161681616963167411632112141169231b17711182173321243316986129761,
  0xb141168e317db117cb1162311b6961b7611bb6216641173eb2b631173eb166211b6b22b17617cb31b3211b3eb2b7711bb16122411b6b21b7311bb63164211bb762beb31bb61373311b62b1b9b61bb61167411bb761b7721bb72163211b6b11b7331bb712214111331668211bb71169211,
  0x32316641162311343117616164321b76117722166211b631174321777112423173221646112b211033117797229621b7711b6b2164211b73117723161431b9721b8321674112431173311b317122b11033317617163211b7721b6b1161721b7331773216631121411b8331,
  0xb141162311b6961343113d6b166211be762b76113eb11b63117d6b17722133db174321b74112b211b32110331166b2164211b6b21b7711b7421b731132b2122411662b177231be771243117eb717331132b116321166b3161721b6b1166311b7431b73316821111821,
  0x73211662113431164611be972b916116d71b7611b6311692227db3277411be973242312b21174321642110331167411b6b21769b662961b7711b731168161692327771122411b97122431122b11632117331166311bbd73b6b11b917124313b7721b7331,
  0xb141112411732111241112411124111241112411b6311124111241112411124111241164211bb211b321112411033111241112411124111241112411b73111241112411124111241112411632111241112411124117331112411124111241168211,
  0x69761343110313173211b82117731169621b6311b7611674116163164211296212b2112413171797b1761bc7330331173221743217722169631b7eb1b7311b771166311617216321122b1124311b29712241169861b6b1173311b8311,
  0xb141134311bbe717db11be7617321166b32b63113db116421166b2129621682212b211bbb62b8121b3211bb631b741103311bd6b173221b741266311b3121b731176b216321162b2122b11bb7612431132b11b3171b6b1122411,
  0x343113d7617ddb10313166d71be76173211b9631bd731b761177db1797222b21129e71681612413179722b6b21767110331116d713db7173221691617972263211b97216b961b7711bb761779712431179722b6b11,
  0x242117cb21bb2217dcb1642117cb11b6311be76173211beb21b7611bb1612b21173eb1bb211bb631b3211b6b21b2b21beb1103311b3eb166b31bb61163211beb31b731177eb122b11bb761b7711bb72224311,
  0x2421164211b21717db1103131b631129621698627641173211b76112b2116631166972b812166d71b6b2161721b176177311033117797163211b7eb1b62b173221b731122b11bb7617671174321,
  0xb14112421166b21be7313d6b1b6311616b2717213db1166311be7617321133db176411be6b161721b32112413166b31b17616821263211b741177311b3121b8321616b1b7311bb76129761,
  0x72962242112b212b8211b6311663117d731b6922be971b96112b211b761173211692217db31b6b210796276411222b1632117321203311698613db71b87227297277311b7311,
  0xb1411bb2212421113161b6311be73174311131613db11131612b211bb631b7611bb21173211b6b21b3211b2b2163211bb61113161131610331113161b7411bb12164311,
  0x296217721124211b6311b2171bc1720313161721743112b21169161be972b7611bc731b6b21732116321171721241317db92b176173d730331164311b9411,
  0xb141173121662b124211682217721177e31b96113db112b21166b317431133db1b7611b6b2163211b321173211bbb612413162b2164311b62b103311,
  0x7962179621b6311242117db117962179621796217721179621796217962179621632117972179721797217972173211797217972179721,
  0xb1411b3e71b63117cb21242117cb126bb617cb112b211be73166d617c2b163211b6921b7611bb611b32117cb32beb117cb3173211,
  0x69e31b6311b82117d7212421173121b21712b21169221712966321169861b692164311b761177211614116697174311,
  0xb1411b63116bb61b3e713d6b12421166b122b2113db1163211616b164311b6921614117d6b2b7611b321121861,
  0xb631172961bc7217296172961242112b21163211643116141172961b6921729617296172961b7611,
  0x1110011100111001110011100111001110011100111001110011100111001110011100111,
  0xb7111bc712616116431162111021112411169722b2171bc171b692173121b8121,
  0xb4111b7111616b1621117c3310211166b13241113db11bb611b692103131,
  0xbd7116211179161692210211179161791612411179161b6921,
  0x62111be721b71117cb22021117cb217db11bb61124111,
  0xb692273111b711102111661313dd7374211,
  0xb4111b82113ddb1021113d6b1bb611,
  0x669716961102111b7111,
  0xb41111116102111,
  0xb8211,
]

private def depthFiveReplayRows9 : Array ℕ := #[
  0x1000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x7cb41623212b221243212342128222beeb2b6631b6321b7321b773122b223342133eb128221033217332132b6132b716233122b212433123431beb7123341b3341b6331b7331bb722222b13343123432b6b2103331733316622164221632210022102421247212442162b222424122471bb461bb471224413ebb12472228321231422942266231642312b6212b7210243124731244312434128621287216892222b612bb210243366621664216462164421663216432163321000210024112841024416664128631287312444164641,
  0x62321166412b22128e31243211664123421b6431b6321b3221b7321b7431b773116641282213cb310332116641733211664122b211664124331166412343116641b633132b21b73311664116641bb62166221bb7216422116641632216822100221128210242116641247211664124421b3321bb4411664124241bb63128321bb73164231166412b62162b212b7212b4210243116641666211664166421b3331646212bb216442116641663211664164321668216332168321000212b431002411664166631166416643117641,
  0x14612b2213cb410146124321bc33101461b632169e317db31b732101461b8231282210146101461033210146101461733210146101461243310146101461b633101461014616622101461b83216422101461014616322101461692210022111821014610242101461014612472101461014612442101461b833128321014610146166621014616923166421118310146164621014616282164421284210146166321014612824164321696210146163321694216932100021692410146164631014616283164431,
  0x3eb212b2217cb4173231b7641bb221b7461b632168e31b32217cb31b7321b77412822132b416233132b61033213eb3122b2132b7173321b6b22b2b21b7732662210332332b21222b16422173322b6b21bb421632212966268221322b100221b2b6112821b62b1bb321b2b416623128eb1b3321232b1642317333228321bb4312b6212872264621332b12b721643326442128922bb33122b6166321622b1b33312bb2164321242b166821222826332122b4168321688210002162b6164431296410024129761,
  0x2b221b663133421282227323124321b6321b74611114222b2223421b73212822162331bb62266661b77310332122b21b334133431662217332124331b63312324164221222b123431b7331b6b2163221bb632111421282203331002216662123341662317333102421664211114264231674612472164621283212b621674412442164421643322b72128621683226632122b61024312872124241643212bb21247316463128b2163321bbb716692164431689210002128631243416633129761,
  0x2b2211462114621146211462114621243211462114621b32211462114621282211462114621146211462114621662211462114621146211462114621642211462114621146211462114621632211462114621682216922114621002211462114621146211462114621024211462114621b332114621146212832114621146211462114621146216632114621146212b42114621146216432114621284211462114621146216332114721694216832169321147210002114631146312b431,
  0x3231b7721224317cb413d6b1b6321243217323177741032336233128221b7321234216622133431b334122b2103321b7731b6b226422166621b633124331733216746176b426322166421b7331234316623167741232410022164621b2b42b62b16423166631169620242164421232b1231412b62128321bb8212472166321bb332286212b7216463122b612442164321616412872102431644312bb2162b426332128921bb83124731663312867169921000216174129761,
  0x3eb21032317c2b1b7721bb221b63213c2b124321b7641b3221b314166221b7461b732132b612342176b4122b213eb3164221b7761b7731b2b2166421b7741bb621222b163221b7771b6b21777226822166172bb721b2b6100221322b164231b62b164421bb32166431b2b4102421232b1b33213cbb1663217773262b212872228621149722b72122b61643212966129421bb33124421bb2b1024312bb216332162b6128921242b1683212964168821024330002129761,
  0x16621166211662116621b63211662116621662211662116621282211662116621b7321166211662164221166211662103321166211662116621166211662163221166211662173321b83211662169221166211662100221166211662116621166211662116621166211662166321176211762128321176211762117621176211762164321176211762117621176211762117621176211762163321177211772169421177211772169321177211772100021,
  0x66621b74210323128e31662217eb41b772173eb124321b322128221beeb173231b3161642213cb3122b213341223421b7431033217331266231bb62163221b77612433132b21b6b2168221733211696264231bb72100221b777123431b62b1033311282166321bb63129621232b102421b33212832162b2128621bb74164321bb73129721666b1247216682123141294212872162b61633212b92102431b3331244216832128631169616892129761,
  0x662213cdb103231b632162331334312b212b7721243212822166631642212243173231b732122b2176b61b2b62662312342103321b633163221b3171222b16442124331b6b2161641642316682273321b73310022112822bb161663212343103331616712962129eb1661416443102421283212862164321286617333161741297212124102413663312472162b612872163321211412b92161771024312892128631643312442129761,
  0x14210142101421bb2210142101421014210142101421b32210142101421014210142101421b73210142101421014210142101421632210142101421014210142101421682210142169221014210142101421002210142101421014210142101421bb3210142101421014210142101421b3321014210142101421014210142101421014210142101421014210142163321014210142101421014210142168321014216932101421,
  0x3343162331b632164621777212b21264221b33412822124321b772166231682226164122b21b73216742122431bb21363221b63310332121421661416423173312b6b2124331b77316632162b2232b1200221b733173321b62b1bb41229621296610333121431286616432128621283210242122b616633168322661612972122241733311496128671633212872164161247212b9216433128631289210243129761,
  0x7322111141b632128e3164221b7421111411114128221b32212432111141674211114122b213cb31b73211114163221bb621b63311114103321b743121421682216632132b212433111141674311114100221bb721b73311114173321bb631111411282164321111412862162b2128321b33210242166821111411114129721bb731111411114163321111412872129421643312b921247216832161421b3331,
  0x3cb41732211416114161224211416169e3128221b964114161243217db3114161b77211416114161632211416114161777211416114161033211416114161214216922114161b8321141611416100221141611416129621696411182173321b97411416128621141616962128321692311416102421141611416129721628211416163321141611183128721149416942161421141612842124721,
  0x3eb21b6321bb221732217c2b1032313c2b1282217eb41b3221beb212432177eb122b210323363221b7641b73213eb3166321b2b2173231222b16822176b61b6b21b2b6121421beb31bb421733120022176b4129621b62b164321322b166331bb32173321b776162b21b2b412832162b61b33211696102421bbb2129721622b16332129641643311694161421bb331294212b9216832129761,
  0xb6321764317732174331732210323128221b77127eb4122421beb612432122b21632216423166321b7721b7321b63316616177331222b17323103321b6b2176b61b31712243121421243310022129621643216633177721b7331661712862177962b974173321033312832164412286712872221431024212972163321643316142177731611412872128631149712b92173331,
  0x11000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011,
  0xb7611b77112b21233413661612822103231732216632177321623112b2112431123411224216822373222b6311b7311b772128661334112341228211033117331166331643212962122b11774212142122431682122862116961b7331b7731232b128671b3322b6b110333173321662116421163211002110241124711244111497128631287216816129761,
  0xb4411b7611b7411b771168e31282213cb1103231b316162311b76612b211b7712243117cb312341164212b6311b3211b73117eb71b7721b2b612821123412033117617273311bb42122b1176b6124331169612142162b616682132b11bb321232b112821bb61166211bb71164211662b16321168211002111281102411b7761247116816124411b3311,
  0x7db11b761101412b8211b771169e31b967162311bc331b82312b211014127db3124311bd77101412b63117db7101412b731101412692212821101412014120331101412b83217331169621014122862101412697612142111821014126621101412b83116421162961014126321101412692110021111811b977102411694210141224711,
  0xb44117cb11b761128e31b7411666b162311b3161032313eb112b211bb62173221b7421bb2113cb31b631168221b3211222b1b731167412282112431329621169610331132b2122b11bb6317331166821b2b11bb7216621162b2132b11232b16421112821b6b11bb411632112872268211b332100211681611281166831bb311bb731,
  0x743213cdb1b7611282216231177231b3161b7711032312b2117642133411663317322124311b631167412643217433123411b731128211296217732122421b77210331122b1128621b31716621173311243310767176b6164211232b121421b7331b6b11632117733122431b773103331002116661162b126143173321,
  0xb44111461114611b82111461114611b741114611146112b2111461114611146111461114611243111461114611b3211146111461128211146111461114611146111461166211146111461114611146111461164211146111461114611146111461163211146111461168211692111461100211146111461114611,
  0x3c7716231128221b7611beb61743213341177db12b21103231b7711149616432133eb1b63112431173221222b162b222962128211b73112341166211286712862122b1103311b7721224216421166611663132433173311232b1149716321166411b733121421614313dbb1286310021164611b7731,
  0x73211642127cb1128e3133411b31613cb11bb6212b2113eb116432116961b7711bb211b63113cb3124311b7421b321162b6166211b7712b731166b2123411bb63122b1132b2164211b62b1b7721b2b1166411bb721bb611b74316321168161b6b11128216821166b31bb7117796100211b3321,
  0x1661173211b8211166111661116611166112b2111661116611166111661116611b63111661116611662111661116611282111661116611b7311166111661164211166111661103311166111661116611166111661163211166111661173311b83111661169211166111661100211,
  0xb44112241168e3173211b3161b76113cb112b2112413366611b7411682217321266211b1761b77117cb3124311b3211282110313373221b3eb1642112296122b11bb421234117eb71033113172274331bb61163211232b1bb32132b11b6b1168211733112872277321bb711,
  0x2822166611643212241173211b76112b21128e3377221662113cb3203231b631129621b176174321b7711243112821128621642112241273221b731122b11b7712772316143123411033117617163211b3171743316441124331b6b1128631617212242173311,
  0x141101411b8211014110141101411732110141101411014110141101411bb2110141101411014110141101411b32110141101411014110141101411b7311014110141101411014110141163211014110141101411014110141168211014116921101411,
  0x774113cdb166211032133d6b12b211b761173211224112867129621b63116461177711222b164211286212821124311b7711743213c771b312222b11b731167411b62b1bb3226321166d720331121411232b16172128631b6b1124331b7721,
  0xb141177311be33128e3162b612b2113cb1177411beb217321177961b6311bbe7364211b741128621b2b2128211b321124311662b1674116816122b1177eb1b7311beb3163211bb61166b31b7712033117eb7121411682116631132b11,
  0x7d671b82117db11696212b21169e7114212b7611bc731b8631732116922114212224117db3162961282111421214212243111421269631b7711b9b61b87216321114212691617771169231b297103311698611182121411,
  0xb1411be7312423128e312b211682213cb1166b21642113eb11b6311bb21173211222b1032313cb3128211bb631b3211beb112431167eb122b1162b2163211b7421b731132b2166311b2b1131721232b168211bb721,
  0xb316177d71242312b21129621642116143167411b7611b631128621773117423173211032312821176961b176122411289622431122b11632116172166311b7711b731166b1228631077217432131721,
  0xb1411b821112411642111241112411124111241112411b63111241112411124111241112411732111241112411b32111241112411632111241112411124111241112411b7311124111241168211,
  0x64211764112b21124131bbe713c7611497128621b6311b761122961222b1bb21333db12821103131732116631177311632117671124311b312222411683222863174313b7311b7711,
  0xb1411682212b21128e31717217cb117641168161b63113db11bb2113d76114922bb631282113cb316172166b316321162b21b7411146922431166d71286316412222411b3121,
  0xb82112b21169e317db1174311bc31369221b6311696317d73166311bc331b812128211691617db3163211b669269212732113cb92698612431169613b832177311,
  0xb14112b2116816173121be331241313cb1174311032133db11222b1b761177db128211b2b21632113d76162b21b321122b11bb61173211b74112431129761,
  0x2b21128621b2171663117312124131b6311bbe7161721743113cb32b76112821163211717213c761146920313122b1176411b1761b62b173211,
  0x32111421114211142111421114211142111421114211142111421114211632111421114211142111421114211b3211142111421114211,
  0x32113c73128212772113d6b1b63112413173121b9961682126321128211b761133db174311bb1222863122b110313129761,
  0xb1411032117cb213c731b2171b63113cb117721116d6163211641222821166d61b7611616b128631bb61174311b3211,
  0xbc311032111316113161b6311b96111316163211131611316177211b8121bc331b7611131611316164311,
  0xb14116bb610321128e31b6311bb631632117cb11bb2113db112821162b2173121be731772113cb31,
  0xbe1713cdb103211b631163211b2171716313c731241312821128631643117c33273121,
  0xb1411bc3117db12032117dcb17db113cb117de7269e7128211bc332b8121bb611,
  0xbb21206211b6311032113d6b169961643112863128211241313c731,
  0x6211bb631b631128e3103211222b13cb11bb211282113db11,
  0xb861164311791617d331032117db117916128211,
  0xb14117421177922073117cb21032113cb11,
  0xb631128631714117421107311,
  0x111001110011100111,
  0xb71113c721,
  0xb4111,
]

private def depthFiveReplayRows10 : Array ℕ := #[
  0x100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x7cb41b7461b7761323413eb613eb71324313423103231b6321b732122b212433123431666332334164623343222224232b6132b71222b133241234326164233421646323432166221642216322100221024212472124421bb76224241224712966273322224413334166142bb661b6b6133431bb7712282166231642312b6212b721024312473124431243412864223441284217333222b612bb21777422b8216662166421646216442166321643216332100021002411284102441247712474166641284316644164661,
  0x3eb2123241b76413cb41b744132431b774134231b6431b6321b3221b7321b7431243311646123431164613324132b41233413eb31164611646133421164616622116461642211646163221682210022112821024211646124721164612442116461164611646124241164613343116461662311646122821164612b621b33212b7212b421024311646124731164616662116461664211646164621164616442122b41663211646164321668216332168321000212b43100241164616444116461666312b64166431,
  0x69e717cb417db7132431b7461b66313423162331b63210323122b21b73217323124331b773164632234316322332b61b6b22334216622123341b832264221b33413432163221b6331692210022111821733210242164322617422472122b62bb66124421334316623173322b83326423124241228212b62166641666212b7211183166421024316644164621247312244164421244312bb21663212b821644616432169621228316332169421693210002169241664310024162b61646311284169661,
  0xbb221124413243112441b6631124413423112441b632168e31b32217cb31b7321124417323112441b7731124416622112441b2b21124416422112441b33411244163221bb62168221b6b2100221bb72112821bb241733211244112441124412472112441bb321124412442112441124411244166421bb63162b21b6b31b3321bb7312b421124416442112441124411244166321124412bb2112441643211244166821124416332112441683216882100021124412b43112441644311244112441,
  0x3243114241b663114241623313423114241b63211424122b210323114241b732114241662213342114241b7731142416422114241142411424114241632213432114241b6331b6b21002210332114241b7331142410242173321142411424114241664211424114241142411424124421228211424114241b6b316442103331142411424114241663217333114241142411424164321142412b82114241142416332122831669211424168921000211424114241142411424166331,
  0x3eb21234217db4162331b643134231b7641b63211146122b21b322166221b7441b732132b4124331b743164221b7741b77313eb3123431114616322111461343216822169221b6b210022132b21033211282166421bb24102421114617332111461646211146124721114612b621114616442162b2124421b6b312b721b3321663212b42166431114610243111461643211146169621668212b8211146163321114616942168321693216982100021b3331663312b43124341,
  0xb772162331234217cb413423174332b63216622122b21b8231334210323121422b7321642212433132b61b77617323166621b7731632212343123241343216746166421b6b2100221b832133431033216774164621642310242123141b62b17332166631644212b6212472128642228211494266431663212b7212442129822033312472264631643210243129962284212bb21616412b82163321247312414122831b6bb1614716992100021244312247129761,
  0x732211642116421164216622116421b6321164213342116421b3221164216422116421b7321164211642116421164211642163221164211642116421682211642116421164210022116421164211642103321164211642116421024211642116421bb32173321164211642116421663211642116421164211642116421b332116421643211742117421174211742117421174211742163321174211742117421683211742117421174210002116431b3331,
  0x662217322176741b772166621b63216746122b2169e3164221222417db310323166421b73216774124331222b163221643226623173231646213432169221b6331b6b2100221229626423111821644210332166431b7331bb24102421232b12b62164332663217332164631228216923124721b6b312b7216966164321118316443169621614712442124722024312bb21633212b821663316942161741228316932124731661410002129761,
  0xb742116621166217322116621b632116621642211662116621b322116621166211662116621b732116621632211662116621166211662168221343211662116621166210022116621b83211662116621166210332116621166211662166321176211762117621176211762173321176211762117621643211762117621b33211762129421176211762117621176216332117721177211772117721683211772117721177211772100021,
  0x33421766413423129662732217eb41b772124313234216663177731646217667103231b31616322176b6124331bb661224323343169622343212224173231b6b2100221b77612343161641334126463122141033217677129621bb24102421b777124412bb76121241228212966173321b6b31297216614124721628212314161741228120333162b61633212b921024312b82124421641412864122831228617333129761,
  0x3eb21011416422101141b6321011417322168e31b7721beb21b3221011417db317cb316322101141b73210114164421bb62168221011416922101141b6331b6b210022101141bb421beb3166321bb72112821011410332101141b733101141bb321bb63162b2101141643210114101141b6b3173321bbb216682101141b3321bb731294210114163321011412b9210114169421011416832101141693216882169821,
  0x6462134231b9661b632122431777216623173221b8231b7721b33412342163221644210323133431b7321317222433164231646313432179762b6331b6b21002216632173231b8321b77317976223431296216443103321232b1b7331bb2410242164321617412282122b6122141b6b31297216633173321b833162b6121241247216332161771033312b921284212b8210243164331641612283129761,
  0x3eb213423129e71b6321b742122b21b3141224311142273221b3221632213db7121421b76410323111422b732168221243313eb31343211142266321b6b210022111422b2b6176b417323132b21296211282121431b62b103321666b16432162b2102421322b122821b7741663316682129721bb17162821622b173321b3321633212942124721296412b921114322b82168321024311694122831,
  0x7732111241b63211124167421774211124169e3111241632217322111241b772111241214210323111241b732111241692213432111241b6331b6b210022177431112411124111241296217323111241b773111241643210332111241b73311124102421228211124111241b6b312972111241112411124111241633217332111241112411124169421669212b821112411124169321,
  0x243213db41b6321be331773213d6b1b74213dcb36322173eb1b3221beb61732213db71b7721bb62168221b2b21b7321be6b134321beb41b6331b6b2100221b2b61b7431bb421b832176b1632b21bb72164321b62b1b7731bb63103321bb321b7331bb24102421b2b41bb141b6b3129721b332216961bb43163321bbb61b3321bb73173321166922b921b331268321bb33129761,
  0x24321b63213ddb122b21764313343163221773217eb416423174331b3161663217322122431b77210323121421b73213432124331b6331b6b21002216616176b612962177331b31716432174332664126633173231b8312777210332121431b7331228210242166171bb8212972162821644126332124712286416433114941166926142173321228612982103331,
  0x3eb2124321b314122b2129e71632217db4174721b742166321b32217732116412bb62168221732211641269221b7641343213eb3124331b6b210022116412774211641264321b74311182132b21bb721128216962162b21732316682103321676b122821bb24102421b6b3177721622b16332129641643311694161421b332169421294212b9216832173321,
  0xb63212432122b2163221642316632167431b8231671417eb41b31617176174721764317732174331732210323134321b732121421b6b210022129621643216633161771b832177141b3171717417742174731229617733116961732310332122821b733121431024212972163321643316142161341b8331228126283277721774312b92129761,
  0x1100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011,
  0xb82112b2112431123411224217717169e313432229661b3161b766169671243137db316922166171641613432103231b6311b731122b11243312142122431bb76269621343121182162b612296176b6169761214226923133411298623431166211642116321100211024112471124411717716963169421118316816129761,
  0xb441173211b741124311666b12341129e7122421b2b22bb6213eb1164161b7421bc331beb12663313db7134321bb422b6311b3211b73117eb71b7721bb16177321676b1b832166821bb63132b21bb72112821334112996266211bb71264211662b16321168211002111281102411766b124711bb171244116683129761,
  0x2b211b76117321124311b771174321234117966177231224217966176421797617976164321797613432129621b6311b6b2122b11b73113172124331b772174331214217976177321224313341166211797617976164211797613431163211797616921100211118117331102411b7731797612471129761,
  0x32117cb11b7611114217321111421b7711114212341111421bb21111421692211142111421114213432111421b631111421b321111421b731111421114211142111421114216621111421b2b1111421642111142111421bb32163211bb61168211b6b1100211bb7111281111421733111142111421,
  0x3211b9671b7611bc7312431173211b8231b7711b69612341174321be763b1761bc3312242134321b8631b6311b6b2122b1103231b8721b7311bd7716621133411b8321b7721b62b16421174331b8172b3171bb7616321134311be772b1771b6b110021103311b8731b73317697202411,
  0xb4411032113dcb1b76117c2b224311b74117321129e71b77113eb1123411bb213743217cb3234321b7421b6311b6b2122b11b321166211bd6b1b73117cb332433162b2164211b62b1b772132b212142112821632116bb86343116821169211b6b110021132b11033111281166411,
  0xbc3110321177221b76116432124311b3161169617321169221b77112962123411696213432174321b63116621122b1122421334110323177231b7311642112433129962118213172166611b7721632112142169631343117433166411b6b1100211b83116942103311,
  0xb44111641103211164111641116411243111641116411bb211732111641116411164116621116411b6311164113341116411b3211164116421116411b731116411164111641116411164116321116411164111641168211164111641116411002111641116411,
  0x742317db110321134322b7611b316124311222b129621772216621173211b9421b771166611b6311b6b2122b11229616421174321732120323166411b73112141224331b9b616321177231614313172164611343116921121421b6b110021129761,
  0xb4411bc3111661103211166111661116611662111661116611b741116611166117321116611b631116611642111661116611b321116611166111661116611b7311166116321116611166111661116611682113431116611166111661100211,
  0x77711796223ddb103211b3161b761116d7124311bc7312241233411b8631343217796173211b6b21b77117972223411692123db7164611b87210323168161632113d771243312141222421bb76169161343112286131721b6b11,
  0x66211be7317db117cb11032113d6b1b7611be331bb211b2b613eb1129e7164211b2b21b6311b6b2173211b7412b7711beb11b32113db71b7421bb42163211b62b1b73111282264411bb61168211bb72169211bb32129761,
  0x69621bc31177411773110321133411b7611731222431164211646113432122961b6311b6b21777116143173211b8322b77116963123411632116441103231232b1b73117db712433161721743213431129761,
  0xb1411296217c3313341166b210321133cb16421111412243113eb1134321bb161b6311b741122b1111412bb63162b2173211b3211632113db7121411b7421b832111412b7311682112433132b2134311,
  0x33411b81617db117cdb16421103211be761b761166d712431177311b9421b6311b6b216741177411be762b1761bb76263211732113eb92b7711b62b1214110323177971b7311bb76169211,
  0xb141168e31642117dcb17cb11be73103211bb211b76117c2b12431168212b6311b6b2177311bb631b741107962632117cb31b3211b3eb1732113db71b7711bb61168211b2b11b7311,
  0x74311b31616143107321224116741103211be971b76113432124311b6311b6b2122b11b9961bc3316321177311691616172174231166926631173211b8321b771103231,
  0xb1411674113dcb17431177e31073217c33103211bb161b76113eb1124311b6b2122b1162b216321166b3174711b741166311b321177311b62b1bb6116821173211,
  0x7d331b6922bc31176411714217431107321032113432122411b63112431122b116321161721663117db31b9412343126923169861228617471129761,
  0xb14111241112411124111241112411bb211124110321112411b6311124116321112411124111241112411124111241112411b32111241168211,
  0x7962179621796217db117962179621796213412103211b63116321122b11243117972122411797217972179721797217972179721,
  0xb1411696313dcb1bc311bb1616631133cb1341216bb61032113db11b761172996243117d6b17172129e7122411616b1bb611,
  0x222b16631133d71b823161721691613412106211b63110321122b11b761173121243116412274311bc33129761,
  0x1141111411772111141111411bb2110621111411b63111141103211114111141111411243111141111411,
  0x71631b7d3369e31bc3110621177211b8611b6311b692122b110321177922b7611b3d7124311,
  0xb1411bc7217296106211729613412162b21b6311b6921772113db110321172961b7611,
  0xbc312062113ddb1b98617db1171631b6311b692122b11b81217d33203211,
  0x621166b127cb21bb631bb2113d6b1b63117cb1122b11b28213db11,
  0x6613207311b82313412169961b6311b692122b1121861,
  0xb1411bb63162b210731113161b6311b692164311,
  0x79161b8611341217916164311b6921,
  0xb1411be72164311bb211b6311,
  0x742113412121861,
  0xb1411bc711,
]

private def depthFiveReplayRows11 : Array ℕ := #[
  0x10000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x7cb416233122b2124331234313e6b123341682227cb32b6631b6321b7321b7731222b1323412343233eb13243134231032317323166221642216322100221024212472124421b6b212424122471b3341b6331b7331b2b4233241b77726962233421b62b134321033217332166231642312b6212b721024312473124431b6b316832223441628216882228241333412bb21024336963233431666216642164621644216632164321633210002100241128410244124771247412447162831283416646166441,
  0x732211644122b211644124331164412343116441b8231b6431b6321b3221b7321b7431bc331164413243116441662211644164221164416322168221002211282102421bb62124721bb721b832116441b633132b21b73311644133421164411644116441343211644103321164417332162b212b7212b42102431bb63124731bb731b83311644128421b3321664212bb2164621164416442116441663211644164321668216332168321000212b43100241164411644116441024411644128431b3331,
  0x69e71732217db7173eb22433132341b66312343177722b632169e317db31b73212334166221b773133eb164221773321282263221bc3336922100221118212966202421b6b21b334124721bb241b63312442133421b73316682266231024232424134321247222247103321333416923173321666216664102431664212244124731646216644124431644212bb2124341663216464162b42643216962123441633216942169321000216663129661002416643111841128416463129761,
  0x3eb2122b217cb4173221b764124331b7461b6431b7441b632168e31b32217cb31b7321b77716422177722b2b2132b416322132b61682213eb310022132b71bb6216432202421bb421bb72122b62334216714232b21232b124421b2b6164231b62b134321b2b412b6212472203321322b12b72169422733216433202431bb4316442122b6133431622b1b33212bb2124431242b164321669426682122b4163321b2bb1683216882100021122817333162b6100241296416443129761,
  0x22b2177db17cb41b6631732212433177eb266221b632174332234313243164221b7321bc331b6b223423163221b773132b612334103231002216646132b71b3341b6b210242133421b8321b633166621247216466164231b73316642124421343212b621bb4616462129642033212b721bb4716442124241733210243133431663212247128421247312bb216432162832664312443134331633212966166921243416892100021224416443114181733310024129761,
  0x322169e71b66317cb4166221b64317322173eb1b6321b746164221b322123431b8722b7321b776163221b7431b77416822169221b777100221bb6216662112821334213432202421bb72166421777226423132b2124721bb64164621b62b134321b97722442162b21644216433203321bb631666312b4216632122b6173321bb731664317773264321b3321696216682164631296616332133172694216832169321698210002111281692412b4316633129761,
  0x3221682223324166441692223d6b12433173221324317db72777412966223241234316322134231666213334132b61128227742200221032313342167461b6b21343222334102421732316462167441bb24116962b2b42247212b6213432166631b77626433229422244212b72103321334313ebb1b6b3162821b3322024317332164631694232bb21296612424124731633213433161441696822824122471699210002103331614712864129761,
  0x3eb21032217c2b1773317cb4164221be331b6321beb2173221222b1b3221b746163221b3141b7321b2b216822132b6166231b7761002213eb3103231b77416462132b71bb421b7771b8321beb3173231b2b6164421b77322b621b62b134321bb32162b21b2b4166321b77622b721322b103321bbb212b4212472264321622b1b833129661733212bb21b33216287263321242b134331bb331683210243368821296410002122b4103331bbb31,
  0x68e320322164221767413334132431b6321243312214169e3173221632217db31b746134231b7321234316922133421646210022123241b776111821b6b213432232b7132b22644210242177471b7771732312b62123141b62b13432166321247216923133431646312b7216832222b6103321643212442129661696216443102431242b22bb2173321633216964162b6169421663312473169321bb33361741000212414129761,
  0x64221b643103221141416642114141b632114141243311414163221b322173221141416462168221b73211414123431bb62100221b7431642311414164421128216643114141b6331bb72102421141412b62132b2166321141413432162b21b73311414124721bb6312b7211414164321141410332129421141416682124421bb731024312bb2163321b332173321141416692168321141411414168921141410002114141,
  0x1662116621032211662116621b632116621166216322116621166211662116621732211662116621b73211662116621002211662116621166211662116621166211662116621b83211662166321176211762117621176213432117621176211762117621176216432117621176211762117621033211762117621176211762117621633211772117721177211772173321177211772117721177211772100021,
  0x3eb21b742169e71032217db41b63217eb416322168e3124331b3141b3221b7641682217cb3173221b3161b732176b610022124333234313eb311182176b4112821bb42166321b2b6129621b7761024212471232b21b62b134321b7741bb3212966164321b2b4129721b777169621322b166821622b103321bb4316633162b61633212b9210243124172b33212964168321242b173321688216982129761,
  0x23421662317473103221b63216322177721743313342124331644212142234231b3341642317743173221b732100221646317733122241b6b21663212243303231b63312962177731232b13343102421644316614134321bb241643211183273231b733129721bb82102413628212472166331b8313033212314163321641412b9212b4120243161771286413433124421643316616173321,
  0x774217ddb177321b74210322169e13334217eb417473173eb1b7721b3221342312142277721bb621bc33164172002217167266321bb641b6b216421277331128212962122433b8321bb72111812296610242132b2134321b6b4177731bb6312441233412297216682166331b7732b6b3162b61247212942103321bb741b83312b921284211696102431b332134331773326416129761,
  0x616416742106221b63210322177321774217eb41646316423124331b7721692217473166141616716632100221b7321321716421277721118216743129621b6331032317733177431b3171617416432102421343216923122b6169621671416633129721b73312214162b617773111831bb171063212472103321169612b92169421669216433102431343316932129761,
  0x3eb21062217ccb1b63217c2b103221b3141beb21be3316822173212b322177eb166321b2b2174331b764100221be2b1b732177232b6b213eb312962129661bb4217432303231232b164321b317162b2176b413432122b6166331bb321668212471229721b2b4162821622b1bbb21322b106321169612942129641033212b92164331644126832116941b332129761,
  0x7331b8621b6321b7712642310322121421764317eb4166321342312433177321b3161b7721642120022174331b8721b7321b6b212962132171b8631b633176b6164321b83212143166161b3171663313432102421773316641277721bb2412972124712b8731b7331b6b3106321b9771bb171661712224164331033212472128421221416142134331,
  0x3eb213db41b632169e7122431222b10322168221214217eb4169221b322124331b31617db317db71002212966133431666b1b732134322118212433364321128217742176b6103231bb721696212296134321668210242162b6176b41676b12972116961b2b41bb141063213431277721b77616433129421694212b92103321683212472129761,
  0x74321b63216632107331b3341674310322122962617412142171761671412433174721661610022176431b77212962177321b73216432174331b63316633132171bb161617710323171741641613432177421661710242174731317222972162821b77310632177331b73316433114941bb17161421b77612b921613410332177721,
  0x3eb21b6321b314174321222b16822168e310322164212b74217eb41b3221b3161b2b2174233002217cb31296210321364321b7641b73213eb3177321bb42112821232b1b832122961bb72162b61343211696132b2164412bb3216461329721622b10632129641643311694161421322b177331bb431294212b92168321b7761,
  0xb63217614171641764217723174321073310322134231664123343122431214212433100221296216432166331b6b2164161b7721b7321b6331696217472176431773217433116961032313432169761b317122432214310242129721063216433161421b6b3161141b7731b73316942177421747312b92177331,
  0x110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011,
  0xb7611b7711222b1bc731b8231334313241134211032117321174321643212962122b11243312142122431b6b21b8631b872173212b6311b7311b7721232b1b8b22b8321b4332beb7134321032313172166211642116321100211024112471124411b6b1134312b87313dbb133822b7331b7731,
  0xb4411b7611b7411bc3113d77132411beb21342117d6b103211be33173211b2b2122b113341277231b2b6121421169612243162b61b6311b3211b73117eb71b77210772269231beb3166211b832364211662b16321168211002111281102411bb61124711bb711b8311681611183132b11,
  0x7db11b76117417132411b771177161342113d771b74120321166d72b942173211118221696174321b6b2162b612142177712b63112243164171b73117167166211b7721b62b1642116296177171632112242369211002111181129eb102411b6b1168161247116692129761,
  0xb44117cb1132411bb621b7411b6b22342116741229621b3161032113eb1122b11b176173211b7421b6b21668217432122961b631162b21b3211232b1b73111282164211b62b1b2b11bb72163211214226821132b2100211b3171bb611b743102411bb411bb71129761,
  0x3241164321b7611bc311224213421129621b7711b316166b320321122b117d761b17616976173211243312296166211b631174321214217db7164211b731177231224313432163211b7721bb41274233032310021168161b3171bb821b6b110241133411,
  0xb44112341138221b76113822134211b74117722138221b7711382210321138321383213832166211383217321138321b63113832164211b32117432138321b73113832163211383213832168211692113832100211bb61166611128113341138321,
  0x169613341223411b7611342113d6b179722b3161bc73122421b77110321168212b8631b6b21be6b1bb161243317321179722b87213d7717796168322214216321134321666117972268161128122243100211614313341169161b6b11,
  0xb4411be7317cb1116d7134211bb21174231b31616621166b2122b113eb11032112296107721b17616421162b21b6311beb1173211bb631b321167eb16321112821b7311b2b1168211bb7216143166b3100211b43316942129761,
  0x296217db1162b61342116621123411b3161be7327423122b11b942122961032116421122421b176162961b63112433112822002127321163211bb7226816134321b73112142169211334116461100211b943129761,
  0xb441166211b6922342117ecb166611b316123411b2b6122b11b741164211be331032113432266411b1761b631121412243310021263211b321173211b62b16461168211b73116297221421bb61100211bb321,
  0x16611166113421116611bc3111661116611166116421116611166111661116611032111661116611b631116611166116321116611166111661116611732111661116611b7311166111661100211,
  0xb441166b21342117cb11bb211be731642112296122b117c331234113eb11b741162b210321173122b6311bb63163211bd6b124331b9b61b3211b742168211128217321174313b7311bb721,
  0x7cb1234211b8231642117741107321b761122b116461177311bb1612341161431bc73103211b63116321177711742313341124331644116916134321b8321617211181273211,
  0xb44113421168e3164611b3161bc31169e71b7611662b1b28213d761774116816177311b74110321166d7133411b176111821bb421b7711b32113432116d7177711bb611,
  0x342117431174711b316167d716143122b11b761107321b9421b6b21341226741106211b6311032117731177411b1761731226172124331b77116921129761,
  0x3421122961b8231bb211743117996222b1177e316741162b21073213eb11062117c331b631166b310321167eb1beb11b176168211b62b1b321129761,
  0x2431171421b31616741169e31bc311743117d331b7611334110621107321b8611b63116923161721032112141111821b17616631134321,
  0xb141124311796217db117962122b1179621334117962106211797213eb1179721b631179721797217972103211682112141179721,
  0x16d612431166d61b86313341176411749710621171421b76116172174311b631166311073210021233db103211bc731,
  0xb1411b3161bb21116d6122b117cb11062116b86161721bb631663113eb11b6311be7317431100212682117c331,
  0x224117c3222431122b11062116172166311b6921b942173d71b7611b63117d6b2696b27641171421,
  0xb141112411124110621112411124111241112411124111241112411b6311124111241168211,
  0x772110621122b11243117cdb122411bc311b86116986169231b6311b76117d331,
  0x6211bb21122b11bc31277211bb6317cb11b9b612241164122b63113db11,
  0xb82310731166b127d17124311b6921341227721179322b6311,
  0xb141122b11b2171073117dcb124311b2821bc31121861,
  0x22b1164122b217179861073112431121861,
  0x382113821138211382113821138211,
  0x3e13179161b8611b6921,
  0xb1411be7217cb21,
  0xbc321,
]

private def depthFiveReplayRows12 : Array ℕ := #[
  0x1000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x7cb41b7461322413cb61324213422103221732217433228231b6631b6321b7321b773166221642216322100221024212472124421283222424132b6132b7132341b6b21bb241324313423103231732316614228321b3341b6331b73312872266231642312b6212b7210243124731244312434114962234412862128721b6b313342122b613432103321733212876228b2166621664216462164421663216432163321000210024112841024412477124741333412863128731666613343166461,
  0x3eb2123341b76413242128e3134221b7741032211466173221b643166221b322164221b743163221682210022112821024213cb312472132b41244213eb31bb621b6b21bb721bb2413423114661032311466128321146616623132b2164231146612b62162b212b7212b421bb821146612473114661286211466133421b6b31666211466134321146610332122b41733211466166321b332164321668216332168321000212b431bb8311466164641146612863114661334312b64166631,
  0x1666132421166613cb4134221b8231166610322128231166617322169e317db316322116661692210022111821bc33102421166611666124721166611666124421166611666134231b8321166610323128321166617323116661166612b62116661692312b721118311666166621166612862133421628212872128421166611666134321b8331166610332128b211666173321696211666163321694216932100021692411666166631176612863133431628312873128431,
  0x32421014617cb4101461342213eb41b6631beb210322101461b632168e31632217cb316822101461002210146112821014610242101461beb41bb62124721b6b21bb421bb72124421bb241b3341beb312832101461b6331014616662101461bb321b2b4166421014612b4210146133421bbb21bb741bb63164421b6b31bb431bb73134321014610146101461033210146166821014616332101461683216882100021014612b4310146133431bbb31296410146164431,
  0x66221234317cb4134221b6631642213cb712823103221b632163221233416666173221b7321002213c3316664128622b77310242132b613243177323b6b212472133241342316662164231244212832103231664212b62128722b62b173231646212b72124241334212862164421024313334122b61287216632124731149223432166631643212443128b21033216643163321243416692173321689210002128661334312863164431002412144129761,
  0x3eb2114241142413422128e31b8231b64312823114241032211424169e31b3221692211424100221142411182112821bc3313cb31024211424114241b6b2114241142416642114241b832114241283211424124421142411424132b2169231142413342114241286212b4211424114241663211424128721b6b3128421142413432114241696216682128b2114241033211424169421b332169321698210002114241286312b431142411424166331,
  0x64221b6631342217cb4123431296622823106221b632103221b746177741643226662100221b7321676416623123341324316642102421b7731b6b2164231b3341342316462124721bb762283212b621b633103231644212442133421666312b7212862124722663212892222b61664310243128721b6b3164321242413432164631247312966128b2106321224710332164431244313343169921000212863128671663312434129761,
  0x1462114621342211462114621146210622114621b6321146210322114621b3221146210022114621b73211462114621146211462114621024211462114621bb4211462114621146211462128321146211462114621334211462114621bb321663211462114621146212b4211462114621146216432114621146211462134321146211462114621063211472114721147210332114721b332114721000211463114631146312b431,
  0x28e71342213cb41696420622128231b8621b63213cb717db3203221b8722286220022169622b8721b7321283223c33164231b83227db330242128672697626442162822b8172b832128321b86313342111832287226632169422286212b72169632b873124421289226282164321149222872169621694232842134321286616287206321289216932369421692422873203321286712863100021286411187224431,
  0x3eb2134221b64310622128e31282313d6b1b63216822123431b764103221b322100221b31413243166822b7321128213c3313cb3164421b6b21024213eb3134231622b22b621b743228321b77416632162b2124721b62b12862132b212b7216832261641bb761643212942124421622b1287216682102431322b134321bb771063216b14228921242b16692168321247312964103321b3321000216833224141,
  0x34221062216432266231b772164621b632166631772327433123431032210022132431642311696264421b7321664313c33177331b6b21b7eb102421342312b62133421663212832164631b633161641231412862124721032312b72122b61643212966164431b73316147128661287212442124722024313432106321334316633128921617412867116692773322863124731033210002129761,
  0x342213822138221382213822138221382213822138221382213822138221002213832138321383213832138321b7321383213832138321383213832166321383213832138321283213832138321383213832138321383213832164321383213832138321383213832138321383213832138321383213832134321383213832138321383213832138321383213832138321383213832100021,
  0x243310733128e717732114962b63212224164421b6b2264231324310022132161234317433128322b334122141b732176b616632133421296213423102421b6b61244122832121241b63312862164431296616432122b6129721b97412472166141231412996266972b733128721663313343106321343210243128671244212892114961641412863161771169616433129761,
  0x3eb2177421b74216442168221b63213d6b1773213c2b1b7721b314100221b4321bb621b764177721141166632112821b7321b6b212962168212342313eb3102421b74312832162b2128621b433264321b62b1b7731bb24129721b4331bb6316682124721622b1663312942128721b6b310632162b1234321676b10243129641289216832124421242b164331616b369921,
  0xbc312b862128231b8231b63216922173cb1774212867269e3100221b1821b9671663217db311182133421696613c773b7321bc3313c33177721bc2b1149720242128321b832164321692312872277431696416962129721b1831b87326282128312118312472169316287210632128671149613432128421694216692128921b833164331693212871224421,
  0x1421014216822101421b632101421014210142101421014210022101421b432101421773210142101421014210142101421b73210142101421014210142101421643210142101421014210142101421014210142101421bb32101421014210142101421014210142106321014210142101421343210142101421014216832101421014210142101421,
  0x743212823124331b6321314310772266321073317eb410022176431334213cb71b772132161b31612962177321b6b2121431b7321342313c33164321286212832102421b633122b6128722663313217122241297216616133431bb76177721b9741221410632128721b6b3124721b73313432121241643312863128921024316617129761,
  0x6822128231112416922128e3111241b742111241112410022111241b1821b432111241112412962111241b872112821112413cb3164321112412862162b212832111241b8321112411124166821112411124129721b8b2162821b4331112411124106321112412872129421112411124134321112412842168321289211124169321,
  0x7723131431b632124331674317432133421b33410022161741073312966128322296217472128661b7721b6b21643217643134231b732121431663317732122961b63310242171741743313343114961297217742128671bb761bb2410632174731b974128721b6b31643311669234321b733124721614212892129761,
  0x3c3213db41b63211416133421beb21b3341bb6210022114161b282114161b432114161be3311416164321b6b21b7721141612862114161b732114161283211416166821bb72177321beb31b6b41bb6312972114161bb3211416106321bb24129641bbb2177421b6b3129421141613432114161683211416124721,
  0x69221b6321b8231bc73176421b967128e710022169e3169641743217d771b816164321118217db31b6b21b872128621b772169621bc331b7321283216923174721b8321287220242128671697617732162821b817106321283122864164331118312872161421694212863134321696311497177421,
  0x3eb21b6321b3141214217c331bb621beb61002213c2b176421b742164321b4321743216821207331b6b2128621128213423162b21b772166821b73213eb31b633168322bb721beb7102421b433274721622b106321b743177321b433161421bb24128721b6b3128631294213432168321b7731,
  0xb63213c3213d77122431214212433100221296216432166331b6961761417164174621772317432107331149613423122961334311696128321b7321b63313c33107722b62b121431024212972106321643316142161341bb8217472174631773217433114971b97413432129761,
  0x11000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011,
  0xb7611b77113c311643212962122b112433121421224313d77114961b31612862164412b6b213343132411342110321173211743212832166961b6311b7311b7721662116421163211002110241124711244112831216692149712863128721b6b116816129761,
  0xb4411b7611b74113c31128e3122b11b6961243313cb112142168212286213eb1133431b74213241162b213421112821032113cb31732116832266211b3211642117eb716321168211002111281102411bb7612471162b1224411b4331bb611b6b11bb711,
  0x7db11b7611bc3123c311b771179722bc31169621bc731b942121421692123c7713241128671b8631342113cb71b87210321128321bc2b173211629612872263211b2971692110021111811149710241128312b943124711797222872124411,
  0xb44117cb11bb211b69613c31168e31b77117c2b13cb110141266821b2b6132411b6b2162b210141234211bb16112821beb110321177eb1b6311bb63163211be77168211bb721002110141212811bb761024110141266831bb61124711,
  0x1696107321b761122b113c3113343128621b771124331b316132411077216621121421b176134211b892264211224312832103211b6311632113d771b62b173211b7311002113c3316816174321b7721024112899629761,
  0xb44117db113cdb1b761128e313c311b7411bc3113cb11662117d6b1bc7313eb11118213cb32342110111669231b7421283213cb3103211bd6b3bc331b321169211b96b200211696b21181112811694216982202411,
  0x334317416122b11b7611073216621116d7132411b316124331b7711b6b2164211be76234211b176121421bb7622832106211b631103211b7eb122431681616661100211b7311073313c3313d77129761,
  0xb4411bb211662111461114611146113c31114611b74111461164211146111461114611342111461114611146110621114611b6311146110321114611b3211146110021114611b73111461114611,
  0x2862177311b81617d671324117d7313c31164211b94217d331666113c732118213421169231149710621128321b8611b63113cb71b9b6103211bc331b83210021169161b8711b7311,
  0xb441122b1177e313241128e3164211be7613c3113cb1107321b7411243313eb1134211be6b1062117c3312832112821b63116821121421b742103211b32110021162b12bb721,
  0x22b1132411642117cdb177711b7611664113c3117731122421073212433134211062116816161431b771164611b63117416116d717423121421032110021129761,
  0x64211382113821138211382113821138211382113821138211382113821134211382113821138211382113821138211382113821138211382113821100211,
  0x331234117431177212299623c7317741167d713c3116816106211342112433107321224217731116692b63112863164411b62b16172129761,
  0xb441164611662b12341162b2174311bbe71b76113cb110621177e31342113eb1177411b74116441168211b631112821773117c331b7711,
  0xbc321796217db117962123411796217962106211bc3113c311342117972179721b86112832179721b6311692117972177411,
  0x1411be3110141101411014110141106211014110141101411342110141101411014116821101411b63110141101411,
  0x16d616741100331b31610621171421b692121411b7611342113c31161721743112832124331b631129761,
  0xb1411bc3213cdb10621128e3169e31b6921b94213cb1134211793223c31168211283217d6b169211,
  0x2812206211b3161003313dd73b6921617217641134211b761121411663112832121861,
  0x621168e31be3113ddb1617217cb113d6b1bb6313421114312682117c2b13c311,
  0xb863107311729617db116631172961b942134211b8611bc311b7611,
  0xb1411663117ec71073117c321003313d6b1342116821121861,
  0xb31611669277211b692107311003313421121861,
  0xb14111241112411be311124111241134211,
  0x286313dd72b69213341121861,
  0xb141133411b692121861,
  0x7d32122411,
  0xb1411,
]

private def depthFiveReplayRows13 : Array ℕ := #[
  0x100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x7cb41b7461b7761b823173cb1773223e6b16622164221062210022102421b6321b7321b7731242412247174332bb72222441b7432beb61bc33129722b6b21bb24132b716282266822b83212942277332b433266231642312b6212b72102431b6331b7331243412964223441bb461bb47128421169623ebb122b612bb21b6b3133432b8b32628326683266621664216462164421663216432106321000210024112841024412477124741244712444114382284312b6612284166641,
  0x3eb211464114641146416622114641642211464106221682210022112821b6321b4321b7321b743124421146411464114641242411464114641bb621b6b21bb7213eb31146412244114641662311464164231146412b62162b212b7212b421b6331b4331b733114641244311464162821146411464114641666212bb2166421bb73164621146416442114641663211464164321338210632168321000212b43100241146411464114641024411464162831146412834114641,
  0x662217cb417db71642213224177cb206221b7761692210022132421b6321024217db31b73212472164322b77312442133eb1b8322be6b129722b6b212424176b426623132341247226423129422bbb222b621b7762692312b72132431b6331024311696266621247316666166421244316664164621243412bb21644213324166441663212344164661643216962164641063213342169321000216924164441002412b661666311284162b6166431024412b761,
  0x3eb21642217cb41b8231b764106221b746168221b744100221b7761b632168e31b43217cb31b7321773222472133422b7731221422442132b41b6b21bb421bb7213eb316423132b71b8321247222b6217772266621b2b612b721b62b1bb321b2b41b43316433264621773322473122b6164421622b1244312bb2166321bb431bb731024336432122b416682124732063217773268321688210002129661bb331296920024162b6164631296411284129761,
  0x7cdb174331233410622112822b6631773313242100221b6b22b6321b1821b77610242174323b732166641b77712472166231b773166461b6b2124421642316662166441bb24132b712b62166421b3341b4332324312b72164621b6331b183122471bb821644216282122b61696322473166321674412bb21b6b3124431643216663177723224413342106321664316692129661689210002164631bb87162b6121441bb831644316283129761,
  0x3eb21114410622111441743316822169221b64310022111441b63211282169e31b43210242111441b73211144166621bb6212472111441b6b211144166421bb72124421114412b621114416462162b2169231114412b72111441644212b42124241b43310243111441663211144166631bb631247312bb216432111441696216682133421114410632133821694216832169321698210002111441644312b43111441114410024111441,
  0x622166441b82317cb413242177471b86210022167661b6321666217cb3266231b87210242167641b732166421bb72264231be6b12472167461bc33164621169622b62102423b8321674413243164421b86312b721b62b1b633166631bb46166321b87310243168822b73316643128421643212bb21247316283233421646312966106321b7742b83316b14229432644316992100021111812434161441229426633129761,
  0x3eb21073317c2b1682217cb41beb2177cb100221b7641b6321b282166421b7461b43210733202421be331b732132b4164621b7761b6b2132b61bb421b77412b6213eb3164421b777162b21b2b6124421694222b721b62b166321bb3212b421b2b416282161342bbb21622b16432169742646312bb213342129661bb431242b1063212114233821bb2b16832162b616882122b41000212964166331bb3312b43129761,
  0xb77213242107331692216642166231002217db71b63211182122962743316774164621642310242123141b7321bb72233eb1b6b2166631644212b62124721b3341b773132431b74326923166431663212b72124421b63311183122b6124722668326463164321024317463369621334212bb21b6b3161641644310632124731241416942162b61696416932161471663310002124431224716924129761,
  0x3242168221b7721b6431b86217cb4100221b6b22b632173eb1b76411282164231b4321b8721bb6210242107332b732129722b6b21beb412b621b743177331bb7212472162b216632123eb1b863132b712b721b62b1b633122b61244212b42164321b4331b8731bb6313342166821284212bb21b6b31bb74106321666b1614713382166921683216633132bb1689217473200021676816174129761,
  0x334227732164621b7721766410022166631b63217743164231b182116962bb4226442177232764710242166431b7321b6b212b62133341b33412314166321bb322767412472164631b7731bb2412b72161641b63316683264321628212966124421334217732276b4202431614712bb21b6b31063216b142776416932366331bb3326924224731617417433328641000212824129761,
  0x3eb216922169e71234317db41002217cb41b6321169626442168e3112821b7641b4321b3141774317cb3102421b7461b732132b6166321bb4213243176b41bb7213eb31692317614324721b77612b72122b616432129661bb321b774133421b2b416682168eb124421b7771024312bb210632162b6166331bb43169421242b16832129641693216882169821024330002129761,
  0x166211662116621166210022116621b6321166217732116621166211662116621166211662116621166216632117621b732117621176211762117621176211762117621b83211762117621643211762117621176213342117621176211762117621176211762117621176210632117721177211772117721177211772117721177211772117721177211772100021,
  0x64421b7421774217c33100221b6b22b63217eb41b7721be6b2b1821bb62177321b43216632164212296210021202421b3161b732176b612124162b2174331bb72164431b74316432122b6129721b62b133421b8b216282166821b18312942177331b433166331bb141063212b92102431241722442133821296416832164141bb73161771169616992129761,
  0x743217d331616410022174431b6321646312343177421b772166321073317db717cb322962177321b3341b6b210242174731b73216443176b617772169231643217433122b61683223342169621b6331bb2412472177431b7731663312314162b6169eb106321773312b921b6b3102431694216692161771244217773169321643316892129761,
  0x3eb21b82317ccb100221beb21b63210772266321b2821bb621b3141b772177cb1b43213343277421b7641b6b21be3317732129661b7321b2b616432176b61bb7213eb31b8321b817229721beb317772176b4166331bb3212472162b6129421bbb2106321b7761774312b9212842129641338211696168321b774164331242b12442129761,
  0x62b223cb410022166321b6321743213d6b1642127eb41b18212343129621b7721744310733132431b6b2122241bb7220242164321b732177321247123342176b6122141bb1612972166331b633162821b8171bb241b3171b183124721063217772166161244132b921b6b3128641211410243164331b7331773311494133431,
  0x66321b77120022169e71b6321b74217db41bb621743217eb41296211282121431b4321b77217db71b6b21b31616432162b2102421bc332b732122b6169621bb721773216682177421b62b1b6331b743122141bb63174331b3171063212942124721b4331b77312b92169421338216433168321777216441269321bb741,
  0xb82310022164212b632107322662b23d6b1b9671296217eb4174321bd77131431214310021264321b316107331bb722334210242122b61b7321bb32266161bc331b83212972162b617732122241bb71224412b82b206321169617433122141b7432247212b921643312842166171212413343102431b7761,
  0x3eb21002217cdb1b6321bc312bb621b3141b742168e31b18217eb41128217db326432100212b6b21b3161334217cb3166331bb42102421bc2b1b732166412bb7213eb3129721b62b16282176b61b8b21169610632174172b18312964129421b2b41643312b921774211694168321b82b161421bb431,
  0x2217ddb1b632169e7167141764217d33111821696413143164321beb127d7710021233421743212143169621b772169231073310242168322b7321beb136416174721beb71b6331697616617106321771411183102413bb2417732169eb1694212b92133431614212472169631b7731,
  0x2213db41b6321bb6212962121422bc731b771264321b7421746211282133421b4321b6b2162b21b8721229617432166821b772162b6102421676b1b7321bb721b8321b62b1b6331bb63106321247127472176b6164331b74317463129421614213382177321683212842129761,
  0x331b632129621b7412b3341643213143168212b942133421b81617164100212b6b217462122961be6b17723162b612143174321b77210242107331b73212972162821b63310632168822286416433114941b81716142133431bb241747212b921b6b317463129761,
  0x3eb21b6321b31416432169e7166331b2821334217db417d331b7712b74217eb41b4321b31616682162b616923116961bb421be33177231bc33274321b7641b73213eb310632129641643311694161421bb321334312471269421b1771294212b9216832129761,
  0x6432100331617713143133421682123d6b177db1bc73121422797223d771b6b21b31611696164412b8721b863168322bb16177171761412143102421b7721743216433161421613416114133431bb71279722797227972266921797222b921b6b31,
  0x1100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011,
  0xb7611b771100331073216962107721118211696169e31bc31100212b6b21b3161b176169231be6b1b18127db313d771641716621164211062110021102411b6311b7311b772168922073317432169421118317eb726816129761,
  0xb4411b7611b7411b7711169610732168e31668212296107721b2b6112821b31613eb11b1761b7421b771266211bb421642117cb3106211682110021112811b6311b4311b73117eb712441177712bb321681617432129761,
  0x7db11b76112142100331b77112243107321b94217d72374231b6b21b31610772166211b1761bb1616421162961779610621133431692110021132411b631102411696b2b73112471168161b77212441107331,
  0xb44117cb11be31166821b7411be731b771162b210732177db16621112821742313eb1164211b176107721b7421062117c33168211bb63100211b62b1b6311bb721b431168161b7311668312471133821,
  0x7c322bc321b761122961003312142166211b771100212073212243164211b8631bc731742313343106211b872121422077213241100211b62b1b6311b181162b1202411bc331b731129761,
  0xb44117db11beb2166211b282162b21b7411214217c2b164211b316107321662b13eb117db3206211b1761bb4216821169211bc2b100211be331b631112811bb721b431102411beb31,
  0x77311b3e72bbe71b76117d671118216421169e312142169231bc311bb1610732106211be732224317d331324117db31b861100211b62b1b6311666116942161431b8711,
  0xb441133d717cb11be3116421177c310033100212b7411be7312142112821062113eb110732173eb168211bb631beb1167eb100211b7421b6311b281166411bb721,
  0xb81616421133d717cdb1b761133431b94217731166611bb161062112142177922b771132411073216921166411614310021122431b63111181129761,
  0xb441174311b2b61b282168e31b761169e71b6b21b316106211b741177311681613241168211b7711bb421b8611b17610021166d71b63117cb31,
  0x3343177212bc3217431166411b76117771106211793226816167d7132411b2812bc7617731164611b77116916100211b62b1b6311,
  0xb44117c321774117cb11be31179621062117972179721797213241179721682113eb11692117972121421797210021179721,
  0x1661116611166111661106211166111661116611743111661116611bc311166111661116611166111661100211,
  0xb441174711b2821062117cdb1b6921b316132411bc17200331682117431177db164411b74117741129761,
  0x16d61062117db11bb161b69213241174711b761164411224217c32269211617217431129761,
  0x6211334127d72116d6132411be3117142169e7168211bb6316172112821bc3113eb11,
  0x744110731132411bc321b316116d613d6b161721b7611714210033121861,
  0xb14113141168e3107311b316176411682117c321b9b616921121861,
  0x214110021261721118210731169e316986169e717d721,
  0xb14110021221411b3161682117cb116631121861,
  0x212b69216631121411b942121861,
  0xb141177211682117d32121861,
  0xb6921b3161bc721,
  0x6821179321,
]

private def depthFiveReplayRows14 : Array ℕ := #[
  0x10000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x662216422106221002210242124721244213eb712424122471b842107332b6631b6321b7321b773122b627772202423247226962223142b6b21bb241bc2b107333bb82232b6166231642312b6212b72102431247312443124341b62b123441bb8216414262821b6331b7331bb76122b612bb2102433247326963233423b6b31288216662166421646216442166321643210632100021002411284102441247712474124471bb8312328162831283412b66162b6166661,
  0x3eb210622168221002211282102421b774124721144612442114461b8721b6431b6321b4321b7321b7431b7731144611446114461bb621b6b21bb721bb2416623132b41642313eb31b832162b212b7212b421024311446124731144612443114461b87311446128421b4331b7331144616662114461664213382164621b6b316442114461663211446164321668210632168321000212b4310024114461664411446102441144616464114461284312b64164441,
  0x7331692210022111821b74610242177331b776124721b6631b777124421b632169e317db31b73212972224241b7731b832222471b6b21247227443364231b6b6332b612b62121142692312b721118317772202431b8732b62b124731666216433224431664216666124341646212bb21bb771644216646123441663212882128862643216962166172063216942169321000216924111871002416444111841128416663162b6102441664312b761,
  0x6822101441002210144112821014410242101441b282101441b842101441b632168e31b43217cb31b73210144166231bb621be331b6b21bb421bb72101441bb2412b6210144162b210144166621014412b421014416642101441bb321014416462101441bbb210144164421014412bb210144166321bb63101441b6b3164321bb73166821014410632101441683216882100021014412b431014416643101441bb331014416463101441bbb31,
  0xb8231002217cb41073313eb6173cb102421b7461743313eb7166661b6321b7761773316623166641b7321b77716282264231b6b21b773166621617722b621bb2412424166421b83212b72164661bb66164621643320243164641b6b616442122b61b633128421bb761663212bb21b7331674412244164321b6b3128821666316134206321334326692166431689210002112181214416463162b6100241b6bb1223816443129761,
  0x3eb21002217c331118211282107331b764102421b6431b74613eb71b6321b744124721b432166621bb722b7321b774124421b6b216642132b412b621bb6323234162b21646213eb312b72112142118312b42164421b62b1024311214267441bb46166321622b124731b43312bb213382164321242b1696216682128821121420632122b41694216832169321698210002111281692412b4316443129641002412238121441,
  0x2211424114241b66311424114241073310242114241b8421b6321142411424174331664211424114241b732114241b6b2177331244211424114241b7731142411424114241644211424114241142411424114241142416632114241b8431b6331142411424133241643211424114241b733114241b6b3128821063211424114241142411424114241699210002114241142411424114241142411424166331,
  0x221144211442114421144211442114421144210242114421b6321144211442114421b4321144211442114421b7321144211442114421144211442114421144211442114421b8321144211442114421663211442114421bb321144211442114421144216432114421144211442114421144211442114421063211442114421144216832114421144211442100021144311443114431663311443114431,
  0x6623166421118217d3317cb4161772767417773102421b6321646213234169e31b7461169627db31b696324721b73216442166631bb661b776132b6169231bb762244212b721663216643111831b777122b617747122242b8732024316432164631bb761696212bb2177741334322424124731063212882161441694211449262b61693216964124431000216633161471692412473229761,
  0x3eb21b77213db617732112821646217c33164231be733b6321b7641073313db71bb621b432164421bb7222b621b6b21b732176b417433162b21bb721b743166321beb432b7213eb3124421b7741773312b42162821bb46164321622b1b63312beb129661338212bb21b433164431bb47106321b6b3128821666b16692168321bb731bb33268921296410002122b4124431bb28129761,
  0xbc321b8621b77213edb164231666317732132421b6321024216442177431b872162822231412b62166431b6b2164332b73212472166321777317433161342b33412b721b8321bc331b8631b77312442164321616417733132431b63310243164431284212bb2162832628720632161471b6b3128821b733124731663312214274332334212414100021b83312114229761,
  0x3eb211164177721beb21b7721116413242111641b63211164177321bb62169e3111641b4321116417db31b6b216632111641b73211164124721bb721b3341116412b721116413eb31bb24164321beb312942111641bb3211164166821bbb2133821bb6312bb21bb141063211164111641b6b316942111641683211164169321688216982111641000211164111641,
  0x7432164421003316643132421b772123241b6321b18217772102421747312b621773216632107331b6b21b294261641b7461b732123141b334124721774312b72122b61643217433164431628216147132431b773132b71b63312442177731024312bb2106321773316633107333b6b31288212218233421b7331694322864124731024330002129761,
  0xb7421bc3211662174321166211662116621b6321166211662116621663211762117621b4321176211762177321176211762117621b73211762117621176216432117621b83211762117621176211762129421176211762117621176211762117621063211772117721177211772117721334216832117721177211772117721177211772100021,
  0x29e7132421221410033177db174321b632166321b77217742133341024217db71244123db71b6b217db31b8412073316923177321b73216432122b61777210241324721696212314132431bb241b841307332bb821b633166331b7731063212b92102431241722442133421669212882169761641416932177331689216433129761,
  0x3242129e71b74213db4166321b2821b6321bb6217432168212b772173eb10242133822b4321b6b21774217d6b37cb31bb42164321b2b61b7321bb7217732129422beb7169eb224721b62b1b8b21bb24129421bb32133821bb63106321b2b412b9212b4123342133832b4331b6b31683212218216961bb43168821b4333b7331,
  0x66321bc32122241bc73100331b632129621bd7717eb41b967174321b772102421b8721b6b213db717443164321b6b61b316122b6107331b732129721b863176b61b832177321663312472128862bb24124413b63310632121141b317133421284217772102431b8731b6b31288216616164331244216641229761,
  0x3eb211182129e7177231b7421b63217db4164431bb42222241b314174721bb63274321b4321643213db7169231b764122141be33269621b7eb1b73216682166331bb161671413eb3177421bb712773212942106321676b13342176b412b921296416942116692743316832128821bb17169321242b177721,
  0xb77123cb416743129621b63210033177231b1821771417eb4107322617416432102421b7721743217472122b61b316111832671416633129721b7321073316282171741b62b176b61661616177106321334212124177321774212b921286410733264161643310243128821743317473129761,
  0x3eb2112141bc321bb621b632112141b7421121411214168e31643211214162b21b6b21b432112141b772112141743217cb31668211214174721bb721b732112141b8321121413eb311214106321bb631bb3211214124721121412b92112141773211214168321b6b317742112141b7731,
  0x296211124111241b632111241112417642164321112411124169e3111241b6b2177231024211124111241b7721112411124174321297211124111241b7321112411124133421063211124111241b63311124111241764316942111241112411124111241b6b317732169321,
  0x3eb210732179661b63211282164321b3141b9421b74212143162b2174621b6b2179761b43210242166821772317c331b77217976129721b76417432179761b73217976106321338210733129641bb8212942174721bb2412b921b7431247216832161421b6b3128821,
  0x7717179722643213ddb129e71761413d77100331bc731b696121431b6b2161771be771b872102421b3161314313db71b8631b77211696133421797222471274321644127972279722797226433179722bb761717612b92161421797322842124721b6b31,
  0x64321be731b6321b28210732129e71b33413d6b1696213ccb3b7421b6b2166821b2b61b43216832202421bb4217db31beb413342133eb1b7721bb72106321be331b7321bb6317432162b12b6331bb32161421338322b921bb24168321b2b41b7431,
  0x6631b63217423161771b334107321b942177db10033166171b6b2162b617eb412143131431b316102421334217614129721628217164106321b77210764164331b73210773161421b63317432161341669212b921b9431bb24129761,
  0x3eb21b6321b3141bc321128217423162b21073216682100331b6b21bc731b742131431b432133421bb72202421bb161297213db71063217c331bb72133821b8321b1741b73213eb31b6331bb712bc33129421743216832107331,
  0xb632169621b3d71771617417122961077217423107321b6b21b872231431334217eb41b31617d7412143102421297210632164331614216134161141b294132413b7721b73216942169631bb761024132b92129761,
  0x110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011,
  0xb7611b771122961bc321bc761214222242333421b6b2173cb100331073217423107721662116421106211002110241124711244113db71b62b128822b84110732262832b6311b7311b772129761,
  0xb4411b7611b7411b771112821334210796269231b6b2169e317d6b166211b2812642113eb11062116821100211128110241133821247113db712441172972b87117c331b6311b4311b7311,
  0x7db11b761133421b8161b7711b942116d716621129e71288626421100331b31610621107321692110021111811b77120241107721b62b124711666926816124411b631129761,
  0xb44117cb11b76117932266211b2b61be311b6b2164211be73116d71b7412062117932268211bb421002117932212811bb63102411b62b1b2811bb721b841179322b6311,
  0x6621111c31b761133d716923164211b6b21b771169e3129e71062117d73100331bc311b1812002116963107321318227db310241169421724317d33129761,
  0xb44117db117c3216421112821b9421b7411be76177c3106211bb161be73168211692113eb110021133821118111281107321b742102411b7eb1bb721,
  0x64211769617ddb1b7611bc321b6b217731106211be761b8631b7711bc761b6972003310021131822b8721b1761bc731b62b10732102411,
  0x14411144117431114411144111441106211be31114411144116821114411144111441100211144111441114411144111441114411,
  0x796217db117962121421062117972166611797217972179721692117972179721002117972166411118117972179721,
  0xb4411777113ccb10621112821b76117c321743116821166411b74116143133821002113eb11b7711bb72277311,
  0x7d3210621166411b692168161b76112142161431777117431133431288630021164611bc311b8611,
  0x6211be3217db117cb11774117ecb1682113d6b169211696b233821bb63100211bb4213eb11,
  0x6143107311646113ddb1b8631bc321b7611b31616916121421774110021121861,
  0xb44111661116611073116821116611166111661116611166111661100211,
  0x33431b69217db11b9421073116921164411b76117471121861,
  0xb4411b69216821168e317cb117296107311bb631b7611,
  0xb6921214127441161721224217d32169e31,
  0x682117932179321692117932179321,
  0xbc721716317d31221861,
  0xb1411b7d317c311,
  0x69211,
]

private def depthFiveReplayRows15 : Array ℕ := #[
  0x1000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x344313463103431003310733174331773313e6b1b6821b824122b6229722b2b623c321b6321b73212832166822622b22942222821bb24133eb166231642312b6212b72102431247312443124341289222344168322242b2286212872168822b68312beb122b612bb21bb4613c3312b821b733128b216683262b42666216642164621644216632164321063210002100241128410244124771247412447124441bb6b12863128731228612b66162b612b761,
  0x24721144412442112c31003317c3310733114441b6821144417733114441b6631b6431b6321b4321b7321b7431b7731bb62122821bb72164231144412b62162b212b7212b42102431144412473114441244311444128621144412872133821b683114441144412bb21666211444166421b4331646211444164421bb63166321bb73164321668210632168321000212b431002411444114441144410244114441286311444128731338311444114441,
  0x16461bc3211646111c31244217d331b8621b6821b8421b8721743311646116461b63213c32128321b732116461164612282116461164612b62116461692312b7211183116461b83211646116461bc331286211646166621287212842166421b8431b8731646211646116461644213c33128b21663211646116461643216962116461063216942169321000216924116461b8331164611184164441286311646166631287312843166431,
  0x3eb21034317cb4124721b7641b2821b746124421b744107331b7761b6431b7741b632168e31b43217cb31b73212472222821bb4212b621b683262b21073322b72132b412b42132b61024313eb3166421b2b6124731b62b1bb321b2b4124431622b1644212bb2124341242b1663217742328b2122b41643212473266821bb4310632122872683216882100021122812b4312966100241b2b816643162b611284129641bb33129761,
  0x3431014617cb41014612472100331b6821b6631014612442107331b8241b632101461283213c32101461b732122821666217733101461b7731bb241664210146101461014610146164621014610146101461014616442101461b6831b3341014616632101461014612b82101461643213c33101461b73312283106321014616692101461689210002101461014610146101461646310146101461014610146164431,
  0x242112441bc32112c31b862128e312472112441b84217c331b872112441b63211244128321b43213c32112441b73211244112441bb7216923112441646213cb31118312b421b83211244164421b8b21628213382128721124416632112441b84312bb21b873112441643211244169621668213c331124410632112441694216832169321698210002112441692412b431b83311244164431b8b316283133831,
  0x24213cb61662317cb4166621b682100331247213224164231b7461b632107732283212442123eb23c32122821b732129422743317777133eb12b721bb24164421286217733124241b74320243132341663212872166631b6831bb461247312bb2164321b77322b82162b4228b21244313ebb10632122831b733129432743322434169921000213324164431286316833222861286710024129761,
  0x3eb2177321beb21b6631b28216642177cb164231b7641247213c2b1b6321b74612832116962b4321b74413c32128722b7321b77616442132b412b721b774128621be3312b421b2b61663213eb3133821beb3128721bb32166431bbb21643212bb21247312114266821242b128b212966106321317723c331287326832122b416882162b61000212473228631296412b431282b16633129761,
  0x1146102421bc3213cb41773211146111461b84211146111461b632111461283212b6211146111461644213c32111461b732111461114612b72128621114616632111461b83216643162821114610243128721114616432128421114616962111461114612b8211146128b21063211146111461694213c331114616932111461114610002128631114616633111461b833124341,
  0x14621146210242114621146211462114621146217732114621b632114621283211462114621b432114621146213c32114621b73211462166321146211462114621146212b42114621146211462114621643211462114621146211462114621146211462114621146210632114721147211472114721683211472114721147211472100021146311463114631146312b431,
  0x74321b772102421b68216663123141766416442100331b63212b6217732129642247217743122821b7461764716632107331b73212b72133eb168322244217773164631b7761b3341643217433128721bb821b68316164132b712bb2164431286612b8210632128921221422473162b612283124141024336633128671b73310002122861bb6812443129761,
  0x164211642116421743211642116421164211642116421b63211642128321164211642116421b43211642116421164213c32116421b73211642116421164211642116421643211742117421174211742117421bb321174211742117421174211742106321174211742117421174211742168321174216932117421174211742100021164311643116431,
  0x68e3274431b682102421b7721743217cb412b621b632100331283216632123141bb72222821646312472128621773213c3212b721b73210733132b6164321b3341296617743164431244212872128661b683102431b77312bb2132b71063212b82162b61289216633112282bb47122831617412473128631773313c33100021b733129761,
  0x3eb21b6431b682112c310242128e312b621bb6217432133cb12832173eb16164162b2122821b4321286217c33124721bb6413c321bb721643212966107331338216147129421bb2416682128721666b124421b6b41024312bb2106321bb6312b821073322892114692b77416832122831b433128631bb74169921b777100021bb731,
  0x166211662116621bc3216632117621b8421b63211762128321743211762117621176211762117621176211762117621643213c32117621b7321176211762177321b83211762117621176211762117621176211762106321177211772117721177216942117721177211772117721693211772117721177211772100021,
  0x3eb2166321b2821296217c2b10242124712b63217eb41283213c2b162b2177cb174321b3141b4321b76416432122b6129721b2b613c321b3161b732176b6166821622b129421be331773213eb3166331bb321063212b92102431b2b4124421b3171289212964168321242b17433128712688211696164331b7741,
  0xb68212962177231b96411281202421b63213d6b12832124412b7721286212282121241643217432122b61286612972174431bb3223c32124721b7321be33276b61231416633128721bb241b683106321773212b92128671024312b821b9741289212442177721286312283122861643317433129761,
  0x73210114101141b7421bc32128e31b6321011412832162b212862101141643210114101141b43210114101141743210114101141bb7213c32101141b73213cb31b83212942128721011410632101141011412b921284210114177321011412892168321286310114169321011410114169821,
  0xb7c31073213cdb17714132421b632102421283212862164321286612282100331b77213cb7168322b334174721149222942274321024133c32167141b732124721beb712872106321b6831bb241073312b92121141324312b82177421289212863177321228612283164161b7731,
  0x142101421014210732101421b6321014216432101421014210142101421014210142101421b4321014210142101421014210142101421014217432101421b73210142106321014210142101421bb3210142101421014210142101421683210142101421014210142101421,
  0x1142231421bd7412866164321b94212832102421bc731692312282169621b8721003317d7713cb71b77217db717db31628217d331b8631221413c321286717432128721697612472111422114222b92169421284212b821b94312892102431b8b126932133421,
  0x31421be7316432112c31b632162b2107321b74210242122b61228217eb41746216682100331b43212972133821b7721beb4107731bb721b764123eb1063217c331b73212942174321bb631247212b92164331b1771747216832128921b74313342129761,
  0x742312143128621b6321661612832106631073210242122821b33417eb4166412617710033129721746213cb32b3161b7721641611696106321077313c32128721b7321b683131431643317432124721286312b82122861334216142107331,
  0xbe321286217dcb1b632169e7128321b3141692317db41073213c2b1bc7317eb41b87213c732b4321bc73262821b3161b86317db710632128e737d331b7641b832114692b73217d33269421bb3212863114d72743216943228921b2b41,
  0x772114161b6321b7c31283217423114161b3341228210242107321141617eb4114161297210033114161b3161141610632171641b9241b772114161287213c321b6831b73211416161421334211416129821bb24124721,
  0x3eb2162b21b632112c3128321668212143162b612282133cb102421b7421073213382129721b432100331b3161063213d77129641bb72164331b62b1b7721bb6313c32129421b73212b9213eb31683212982129761,
  0x3cb41b6321bc76128321b9421bc321b81610772128e712867102421bd74116412073216282116412063213c771286416433114941164126142128721b8321334213c32116412b7321bc7711641229821,
  0x3eb21b6321b314128321169613c731644122282168e31214313c2b102421b7712b7421bb421b43212964100331169416142177961bb7217cb313342124712286313d7713c3212b921b73213eb31,
  0xb6321b3341283211492228671b7c31228213d6b12896228e7121431024212972106321077216142107321003317cb32b892133421b62b12872128631b683122861024133c321b7721,
  0x11000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011,
  0xb7611b77113cdb17796133d7122821b7c3164171662116421106211002110241124711244113342131431be7320033107321724310772122861b68117716129761,
  0xb4411b7611b7411b7711b2b616621133d71642113d7610621168211002111281102411b316124711b176124411b771200331b62b10732168161b681129761,
  0x7db11662113cdb1b9421642113c761bc3210621111c316921100211118113c73102411b872169631bc31128631694212441128721b8611b6811,
  0xb44117cb116421112c31b741133821062117c3216821133d710021177c3112811be731024113eb1128631bb63124711b7421b2811bb721,
  0x7431167d71b7611228210621177311be312b7711b7c31002113143101412b316101412024113c73122861b17616692124711,
  0xb44117db1111421062111142111421682116921111421002113cb11118111281111421114210241111421bc31111421,
  0x334210621122821b76111497174311bb1613143100211b7c31b7711286317731122861b74120241129761,
  0x6211338217cb1112c316821128e3131431681610021133cb13cb11be31166611bb631614313eb11,
  0x14d6107311b9421bc171692117d321b8631002112863111c3174311694216916166411,
  0xb4411146116821107311146111461114611002111461114611b74111461114611,
  0x6641131431bb1613c23107311b7611002112286162b122243177711,
  0x68211164116921116411164111641100211164111641116411,
  0x646112142128631714213c23100211b761107311,
  0xb4411286317c3112142168e310021121861,
  0x7d31116611166111661100211,
  0x64411b68126172112c31,
  0x7163121861,
  0xb4411,
]

private def depthFiveReplayRows16 : Array ℕ := #[
  0x100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x7cb4133441b7761bc3213346134341b8621b8721346310343100331073317433177331b6631b6321b7321b7731b6b21642312b6212b72102431247312443124341bb76223441b8321773222864232b612842177722b62b1bc33122b612bb21b8631b8731bb661b6b61bb761bb77174332221826662166421646216442166321643210632100021002411284102441247712474124471b833122381628826617228431777322b66162b612b761,
  0x3eb2134341b7641b7461b744134431b7741b84213e6b10343112c31003317c33107331b6431b6321b4321b7321b6b212b62162b212b7212b4210243133eb12473133821244316832224341b8b21628213eb3123441b62b128241622b12bb21bb6616662122b4166421bb76164621bb77164421b82b166321b433164321668210632168321000212b43100241142816664133831024416833266441b8b3162831bbb71283412b64124441,
  0x69e717cb413443124241b7461346313eb61b7761034313eb7111c31662317d331b7eb2b632169e317db31b732164142692312b72111831333430243161772bb76224731169627eb762443132b61666212434122b6166421bb6612bb2164621234416666164421bb7616664166321bb77166461643216962166441063216942169321000216924164641002416134211841128412b661644410244162b6166631247712b761,
  0x24421beb21b282116661bc32116661b74613eb41b872116661b6631166616423116661b6321bb621b4321b6b21b7321bb7212b721bb2412b4211666166621166611666116661b832116661be3311666128421beb31bb321bbb21644211666116661bb4616632116661b334116661643211666166821bb63106321b6b31683216882100021166612b4311666166631176611766117661b83311766129641bbb4128431,
  0x7cdb177db12442129722662313eb61b842103431b6631642313eb710773200331b63212b621617726662107331b73212b721169626642174331b7731024316433264621773316282124731bb661644212244164641244312bb216632166172b843124341b3341643217724267441b7762b6331063216134266921214416892100021296616643114181b77330024162b616463122381628311284129761,
  0x3eb21662317db417cb413eeb124421b7641642313e6b166621b643111c31b7441b63212942266421b432169231b7741b7321be6b1646212b4216464133eb17433132b4164421bb66167461b7432773313eb3166321b6b612bb2176b4224431242b164321bb76169621668212434122b4106321bb771694216832169321698210002111281646312b43121441683320024129641644311428111841,
  0x2472166621773217cb41bc321b663103431244216642174622b74612b621b63210033166b166462124722b77612b721b732107331242416442114942b777102431b7731b832132b6166321211422842124731666312bb2132b7164321b334161342244316643174632b773206321b6331296612434164631247326992100021b733162b61296926443177242628730024122381b8331,
  0x3eb21b28216642114241b6631142417732114241b64311424124421bb621b63211424162b21b6b21b4321bb42164421bb721b7321142412b42114241b7431142416632114241b8b211424174331be3313eb31bb321643211424114241142416682114241142411424106321bb631b63311424168321b6b3168821bb43100021bb731b7331142412b43114241142411424166331,
  0x7432169e71b6631247216462103431169627db712b6217732132241b63212442164421b6b2164332b83222b7216663124722b7321b7eb1663210733122b6107732024316643168922b77312424164321743312bb216962124731646312114229661224710632177331696616942124431644316932162b61b8332000216144169641b733124341663311187133241,
  0x3eb21b6631b7422743213edb1bc321b64312b6213d6b16442112c31b632162b2177321b6b2124421b43212b72133821663217c331b73212b42122b61bb24107331b7431b8321b6b6164321b7741284213eb312bb21668217433162b42bc331bb76106321b4332644316b142669216832177331b6b3168921b4331000213383166331bbb61b73312b43129761,
  0xb7721697623db6166631644217432124721766417d32311832b6321becb17db32b6b2166431663217732124421764716963261342b73212472262821bb241646316432102431777317674133422b33412bb21077162214261641644310632124731241412218269242b63316669221142b6b316147166331000212443122471776417d773b7331,
  0xbe3217dcb1b77217c2b12b6213db417cb41bb6217432177cb1b632173eb166321b6b2169e31bb632b4321be7337db31bb72177321bb762b7321b2b6164321bb24132b61b2b4269621b62b166821bb461bb32111176b7731b2b4106321bb76132b71bb631694217dbb168321bb4716932168821698211117600021bb77122b41bb73177331,
  0xb9661664312b621b772174431bc3217cb4173cb166321b63217432177721b6b21b9671646312b721003317473122b61b74616164164321b73217732129661bb241b8321644310243107331284212bb21b77616147106321b7731bb761bc33132b71b977166331b63317433177731b6b31b7771617410002124141bb77129761,
  0x3eb212b621b6431034313edb166321b74222314162b21b632112c3124721b6b2174321338212b721b432100331b314164321bb7626282129421b73217c33124421668217732176b41bb821b74312bb213eb31063216b142b2b41bb76166331242b132b7168321b63312964124731b6b31699213383100021b433166141,
  0x732166321034316463177db161641b77217cb41b632169231231417742124721744312b7217432164321003316443111831b6b61696217d331b732132b61b33417772124421747310243177321063210733166331629b6617416942166921b773166141b633169321771726892124731669610002174331,
  0xb7421be32107321176211762117621bc32117621b6321176211762117621176211762164321bb421b432117621743211762117621176212942117621b732117621b832117621176211762106321bb321177211772177321177211772117721683211772117721177211772117721177211772100021,
  0xbb661034312124107321b84217723169632b63217eb41b7721b6b21643213314129721b8161247213db7123141628210732274321b7eb174431b3161b732176b6166331bb241063212b92102431b81712442169863bb76107331b84317732128641b6331b317177721b6b316433129761,
  0x3eb21bb621b742169e7162b21073217db41b6321beb616432133821b77216832274721b314169621b43212472166821bb721622b123141294217432133eb1b7321beb71063217c3312b9212b412774213eb3169421b7431244216832107331242b1693217dbb17732169821b7731,
  0x3431331412471229661be771717616432179722bc731b6b21b872121241b7721617413334179722797223db71247210033179722b7eb1b3161b8631231417432164141797222b92128421797320243161771bb76179732169617973224421643316616179732b6b31,
  0x2421be731be3213db41643217c2b1b6321be77107321b6b2112c3168e3129721b6b61bb421b2b61b43217cb32b3341bb721247217cb3129421bb16106321b62b1b7321bb71274321bbb21bb321bb63166921bb76168321b2b416433112282b63316882124421,
  0x242164321617413d77169231b632122b61b7d3374421073217eb41297210663111c31b8412b7721b3341771411183107731003312472106321617716616107322b73212b921169616942174321211410243164331641610077269321b633129761,
  0x7c3210242179322be7313edb1b6321b7421bc321b6b21314216682107321be771746217932222141b4321b772179322bb72179322063212942124721b62b1b832129641b73217933228421bb241643316832174321793327472116941b6331,
  0x6714102421b7712b8421b632106631698623142171641661612972122241073216282161771244126641274621b77210632122141003317d7326416124721286412b921b73216433121241bb241149416617102431b177174321,
  0x3eb21112417c321be321b6321be73131421b6b21b742111241297211124169e31bb4210732111241b43211124106321bb721b7721112412942111241112411124169421bb631b7321bb32168321112413eb311124169321,
  0xbc7610772102421b632131421b6961b6b21bc3217423129721b3341b872176141bc7311696107321063213d771b8921716413db71b77210033164331b83212b9216692124721b732177923614212214129761,
  0x3eb213cb4133821b63217c32107721b6b21be7313d6b129721b742162821622b17eb412942206321b43210732129641bb721bd6b16343129421b7721169412b921b17416142168321b7321bb76122241,
  0x7d32131421b6321024217d731b6b2166171b334107721697610796269e31644120632111c3172972729721183107321729727db313db716942161421b772124412729726963161341b7321,
  0x314213db41b63217c2b2be321b6b217c321b2b61bc321be73112c31bb722063216882229641bb161b4321be73216941bb72107321b62b129421bb631b8321bb17668321be771bb321,
  0x3cb41b6321b9421644120242133d717716129721628217417106321b77122864163431149410772161421b31617243161341b62b107321611412b921003316943229761,
  0x3eb21b632122c317d321b6b210242177c31297217c3210632112c31634311694161421b742111c31b4321b8921b7d7269421b62b16692129421073216832100331,
  0xb6321b3341bc172b6b2121431024212972106321bc321614216134161141b8721b8631b77127eb41b3161b9861bc7317716174171b7eb107721b8321,
  0x1100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011000110001100011,
  0xb7611b771166211642110621100211024112471124411b3d7169e3133d713d76116d716963169421118317d731b62b1bc31129761,
  0xb441164211b74110621168211002111281102411be7612471112c31244117c321b872177c31328213eb11bb631b7421bb721,
  0x7db110621179721692110021111811797210241179721797212471179721797212441179721797217972179721,
  0x62117cb1168211bbe31002117c2b2b771168e31773117c2b1bb421be76124711be2b1be311bb63124411,
  0xb692107311b761100211066137797174311b771102411bc3213282177311be7612471129761,
  0x682116921179321002117932111811b741179321793217431179321793217932179321,
  0xb7d316963100211b76110731166d3269e71318213342102411b771174311,
  0xb4411b7d3100211bb161b7611b3c7107311be321b7411bb42102411,
  0xb9421002116661133421b7611bc171614310731121861,
  0xb44110021166831318217c311664111281121861,
  0x21177411b7d31b863172961b7611,
  0x211be1717db117cb117d311,
  0x3117471121861,
  0xb441100311,
]

private def depthFiveReplayRows17 : Array ℕ := #[
  0x10000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x7cb41b7461b7761b7771666b2b842166822b314233441b7642beb42334613434166231642312b621b6321b7321073317433177331beb7123441774226832233eb17c332628217db3328241698226433222b612bb2132b7107332b776269632bb742b843166832bb461bb4716662166421646216442166321643210632100021b733112841024412477124741244712444168332bb861bb8716283128341bbb712b66162b612b761,
  0x3eb217cb41b7641b7461b8621b7761bc321b77713434173eb1662317472264231717632b621bb621b6321b4321b73217c33107331beb4174331b81727733123eb17443216962b8321643327742222b6132b412bb213eb3132b71666210733266421bb64164621b6b4164421bb74166321747326432166821063216832100021b4331b733114281128416617202441bb2816646132bb1664412b661b8331bbb41244412b761,
  0x334617cb417db7134341b7461b314266231b77612244164231b7771b76422b6217cb3269231b6321118317db31b73217d331be6b10733168322169627433133eb164332773316662122b61bb821664212bb21234416462132b71668326442166661bb4616632166641bb471643216962122942063216942169321000216924111871b7331646411184112841644612b661024416444162b6124771666312b761,
  0x3eb21be3217cb4166231b7641b8421b746164231b744171762b77612b621b7741bb621b7771b6321bb421b43217cb31b73211696266621bc2b10733164332664217d332b8b2122b616462132b41773312bb21bb3213eb31be33132b716632122b41b843107332643217cbb166821b82b10632111872683216882100021bb431b433169432b73312b66166631747321284162b616643129641b8b312b761,
  0x77321b86217cb41b31426423124241bc321b74613e6b12b62122471617726664166621b632129642169626646166421b732168322643326644164621073312244122b61b832164421743317c3322bb21646416632177331b863132b71644616432174432bc3310733267441063212144166921b8b32689210002112181296611418166431b73316833262b617443364631128412974229761,
  0x3eb2169e71642317cb41773217db71666213eb412b621b746124241bb6216642116962b6321b776111831b43216462163432b7321b77717d3317c3316442122b61073312124332b4166172663212bb2174331768723eb31bc3326432132b71696216682166631bb441063210733269421683216932169821000211128169241b43316463162b61b73313177229641142816443129761,
  0x7432177731774417cb41b8421664212b621773213e6b177471b74616764164621b632124241b764277741b77616746164421b7321224716282122b61b77716744166321073317d332779622bb21be332666316432174331bb4612824132b71b8431664310632177331224412966107332681426992100021111812294262b61118b26833264431b7331214416283129761,
  0x3eb2177431be321743217cb412b62177cb1bc321b7641bb6212214277321b7461b63216343264421b7441b4321761437cb31b7761b732122b6166321b77417c33132b41b8321b7771073312bb2164321bb321664313eb3166821be3317433132b710632129661bc33122b4168321b9b7268821073320002162b616443129692b433129641666816b942b733129761,
  0x7647164621169622b6217cb417432173eb277431674416923164421becb1b6321b7461773211183177731666317db316632122b61b7321b7761242417d33133eb16643177441643212bb21073316962122471bb4617c33264631296610632132b71743316942169661bb471693216443177741000210733277331692416964161441bbb616633129761,
  0x3eb217cdb12b62177db1b84217cb4164421bb62174321634326663173eb1b63217db3277431b746166321b43217732122b6162821bc2b1b732123eb177731b8b21643217c331bb8212bb21646316682107331296613eb31b6b41063217d772b843132b7166921683217433162b6168921bb7410002111872296410733266331b43317733129761,
  0x2b6216442166631bc731b96617cb4163432bc321764417473174321b6321663216643168322b9671b746122b61be6b1764717743177321b7321643216463133eb1b8321b77612bb2129661b8631777312424107331063216443161441b9771b777132b7162b61bc331bb471224717433100021663316147168332779420733229761,
  0x3eb210732169e71be3217db41bb6217cb416923107722663217db71b6321b764174321bb4217473122b61b4321b7461646317cb3164321b3141b732176b417732129661668212bb217c331b7761bb32122142063213eb3107331b77416942162b616832132b71693216882169821296410002122b4174331bb4316924129761,
  0x664316343207321b84217c322663217cb41744313d6b166922b6321beb61777216463122b6174321668326282164321b7461747316164129661b7321beb7133eb1644312bb2177321bb461b947106321b7761774316147162b6107331b84317c3326633132b7124141bb471282410002128641777313314129761,
  0x3eb217ddb166321bb621073213db41774217cb41bc32174172b6321628237443122b61616410772264321b4321743212966177721b74616443166821b7321b8172b83212bb21b8631666b1063217c3317732162b613eb31b7761663316832107331bb1417743132b7169921646b100021296922414129761,
  0xbb42277231646313d7626923107321616417cb413d6b1b63216832222b61774216432111831296617443164431696217db317432161471b7461b1742b732133eb12bb2177721063217d33162b61747316633169421669217732133141b776169321073316892132b7169461000216614129761,
  0x3eb21bb621bbe31b8421be321772313d762073217cb41b632122b616432129661bb4217db3262821b7641b4321b314177421bc2b1744310772274321b7461b73212bb2106321bbb2166331bb32133141beb317c3313eb316832129641b8431be33177321b77610733132b710002129761,
  0x17621176211762117621176211762117621176216432117621176211762117621176211762117621176211762117621176211762117621176211762117621743211772117721177211772117721177211772117721177211772117721177211772117721177211772100021,
  0x3eb217c3216923169e7164431296616432122b61b63217eb4107321bb64169621666b17472166821b3141b4321b7641beb417db3123eb10663162b61063212b921b732176b6174321b6b4169421676b177421683213eb317c33169321bc332bb141698216433129761,
  0x7442129661b8421643217176122b6166141b63213d6b17eb417c32207321628213d7623314107731be6b17cb32066317472162b617db7206321717412b92133eb1b73217eb7276b616414174321b817128641617717443116961b8431643317742129761,
  0x3eb21643213d7717c32122b61be32177db1b6321bc2b2bc3217eb4166821bb42107321b3141066313d762b432162b6107731b7641063217cb31b86312b921b8321b8172b732129641bb32176b616832116961743213eb3164331688216892129761,
  0x7d3217423122b61331416964169621b6321b28123d6b1744217eb410663177141118310732162b6167141717613d762063217db31bb161077312b921617716976169421b732116961661617472176b6164331693217d3317432129761,
  0x3eb2122b61b84213db41742317c321b632166821066313d771628217eb41b314162b6174421bc31207321b432106321bc2b161771b8b21771412b92129641169610773166412b73216832164331b9b6164161b17713eb3129761,
  0x33e71b8671683226714106631b632172431221413d6b1bc32162b617eb413d771bc7316616161771063210732121241bb161b8631169612b921b82b2b832133eb16416163431b732107731717617714129eb129761,
  0x3eb210663133e717d32169e71b6321be3217c3217db4172431b3141bb4217eb4111831be2b1063213d771b43211696107321296417db312b92169421b7641bbb217431368321bb321b7321169416932129761,
  0x77171b84210772133e71b632162b6161771628213d6b176141be312724317eb410632116961641617c322bb1612214128641073212b921634316692166171149417db722124111282b732129761,
  0x3eb2177c313db41be741b632133d7107721bc2b2b31417c321bc32116961063217eb417243173eb1b8821b4321b863123eb1634312b92107321b6941b832168321b1741779616142129761,
  0x62b617c312be322b6321641617d32133d717d73169761077210632166171118317eb41be6b1bb16172431634317d741694212b9217db3176141073216142133eb16963129761,
  0x3eb21b84213d761b63211696162821b3141be32133d7106321bb4217c32129641077217eb416343177961b432116941b8b212b92161421b3eb1683217cb310732129761,
  0x1696177161b63217c3123d761bc76174171063213d6b133d71bc321be31263431bb1617eb41b86310772161421bc7312b921be7327243161341b832129761,
  0x3eb213db41b632116d71b314177961063213d7617d32177c316343133d71118317c321614217eb4169421b4321669212b92107721683217db3129761,
  0xb8421b632162821be322063217c312be83163431149413d76161421bb16133d7161341b88217eb4161141741712b921beb32bb82129761,
  0x3eb21b6321b314106321bbe31634311694161421be321bb42116d71bc3213d761b863133d717c3217eb41b43212b9216832129761,
  0xb63210632163431614216134161141beb12769613d6b1bb1617d3211183169421696313d76133d717eb412b92129761,
  0x110001100011000110001100011000110001100011000110001100011000110001100011000110001100011,
  0x311073117431177311741612be927d312bb1613d6b177d71b8631bc32166921b86b26816129761,
  0xb4411003117c31107311b66927431169e7177311bb421be3217d17211831681617d32129761,
  0x7db11003117d3117797107311bb16173d71743113d6b168161773117c31229761,
  0xb44117cb1100311bdcb27c3112be920731168161b8631668317431129761,
  0x696317497100311bb161681616942169e71073113d6b121861,
  0xb44117db1168161003117cdb17d3117c311bb42121861,
  0x16d61bb161b2812003112be92b863121861,
  0xb4411668317cb1116d610031121861,
  0x666117db116143121861,
  0xb44117142121861,
  0x21861,
]

private def depthFiveReplayRows18 : Array ℕ := #[
  0x1000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x3c231b7461b7761b6821b82413cb613cb710732266231642312b6212b7210243124731b6b21bb241b6631b6321b7321b7731149623443128621287210033107331743317733122b612bb217724224732b62b1bb2433283228b213c321b7732b7762b683166621664216462164421663216432106321000210024112841b6b3124771b3341b6331b73312228122381b7772286312873164163613422284162b612b761,
  0x3eb213c231b7641b6821338216623128e31642313eb612b62162b212b7212b421bb621b6b21bb721b6431b6321b4321b7321b743128621bb6322872112c31003317c33107331622b12bb213cb317733122b416662132b41664213eb313c321bb742644213383166321bb47164321668210632168321000212b431bb631b6b31bb73124382b6331b4331b733122381286316b8862873168832244412b64164641,
  0x14661b8621b6821b8421b8721b8241146612b621bc321692312b7211183114661b6b211466114661b632169e317db31b73211466162821287212842111c31666217d331b832166421146611466164621146611466164421146611466166321b6831b8431643216962114661063216942169321000216924114661b6b311466111841b63311466114661b7331146616283128731284312834166631,
  0x3eb21166417732116641be321166412b6211664162b21166412b721bb6212b421b6b21bb421bb721b632168e31b43217cb31b7321166416642116641b77311664164621166412bb21166416442116641bb3211664166321166413eb3116641643211664166821bb4410632116641683216882100021bb6312b431b6b31bb431bb731b633116641b433116641b733116641664311764117641,
  0x74321b68213c2313cb612b62177321b8241b74613cb712b7216662134431b6b210732202431b632128621bb2412244124731b73212872122b61077322443164421003312bb21328322434166321073317796228b21b6b616432174331b68313c32123441063217733166921b773268921000216663114973b6b310733200241b63312863162b612866112841b73312873129761,
  0x33821b68217db417432101461b872162b2169231014617732101461118312b4210146101461b63210146169e31b43216282101461b73210146128421b8b2111c310146166321014617d3317c331282410146164321014616962166821b6831014610632101461694216832169321698210002101461692412b4310146101461b63310146101461b43316283101461b7331,
  0xb68212b621664213c231777317432134431b66312b7216462164641b6b217732128621b6321024316442177741bb24122b6128721b7321247316632167441149222bb2100331b773124431643216663128b21717620733122441b683106321664313c321247327433114973699210002164631b7732b6b317733128631b63310024164431223812867129761,
  0x73217ccb122c313cdb164621be321b6631bb621743213e6b1b6431b6b2164421bb421b6321bb72177321b1742b4321bb24166321b7eb1b7321beb7166631b2b612bb2133eb164321b62b1b7731bb32166821b2b4133831b74320632128eb122b4168eb168321be33168821bb63100021b433262b61b6b3164431bb431b6331bb73177331bbb61b4331,
  0xb7c3107321b8421bc73169231b8721142416442114241bc321743211424114241b63211424114241663211424114241773211424114241b7321142411424164321b83211424169621142411424128b21b86311424106321b68311424169421b84311424169321b8731142410002114241bc331743311424114241b6331142411424166331,
  0x3eb212442162b210732122c31bb62128e312b721b643128621b6b21764712b421743213db71bb7217cb3202431b432128721bb24124241beb326432112c312bb2132b412473166821003313cb3128b2133831063217c331b68313eb3166921683210733122b413c321bb471000216668128631b6b31243412b4317433111142bb731,
  0x3cb61744316343224421073213c2312b721286210772266321247223cb71b632122b61bb66174321b746102431287211492264321be77207322b73212bb21242417732129661247310033128b2106321211422866164431b2b92bb761b334162b6124431073313c3210002128631286716633124732bb771b633129761,
  0x7c32114621b842114621146211462166321146211462114621bc32114621b63211462114621146211462114621643211462114621146212842114621b732114621b832114621146211462106321147211472114721694211472168321147216932114721147211472100021146311463114631bc33114631b6331,
  0x77421b77216632114d72286212b7217cb410732124421bb66174431b632164631777213214164321328212872102431b746174321bb241616412bb21b732164431286613386206321289210033124731b77617732124141bb76177431b77316633128671286310002132b710733124431b777129761,
  0x3eb21bb6217c32128621b64312b72128e3177421b6b2107321bb632b63212b42164321b7641bb7213db7128721b4321024316682177721b31417432112c31b7321b62b10632133831289213cb3100331b74312473168321663313eb31773217c33169921bb24300021b774177431b6b3107331,
  0x7d321b842169e71b7c31b7721b9641b8721b6b21bc7311183164321628217db71244217972269621287217972279722024317db31284212bb2179632796327432111c31b863177721797326942166921b68317973224731693217d3316892179732286410002128241b8731b6b31,
  0x28621be731b64313cdb17c3213db41b7721be32164321beb61b6321bb4210732173eb168e31bb72124421b2b61b4321beb4177421b7eb12bb21bb24106321beb71b732133eb174321bb3213cb312218268321b2b41b7431bb63177721b6b92bb14129432000213cbb1b7731,
  0x3214124721b96412b721b7c3164321b6b21b77217cb41b6321328210773128661073213cb7128721b88213db712442132341024312bb2106321bb24106631b7461b73212892174431bbc3174321b683100331bb7612863177923b974124731331410002129761,
  0xb7421b8421176216432117621176217c3211762117621b632117621bc321294211762117621073211762117621b4321176211762106321177211772117721b832117721b7321177211772168321177211772174321177211772117721177211772100021,
  0x6432174421297217176124721b6b212314132821b63217eb41b772166141b6812b6b6128721617410732106631077310632174721024317174124421bb241b334128921b732176b6114961b683128631641410033161771743216433174431,
  0x3eb2129e71b74213cdb1bbe31b6b2174421bb641b63213d6b1bb421b74222942168e3128721bb721b31417c322b43213db712b921b7eb1bb8217cb31bbb21bb24124421b6b41b73217eb7228631bb631beb316882168921b6b923eb31,
  0xb8421297216962169641328217d32162821b6321118317966174421bc32179761b772169e317976106321797617976107321284217db310243169421b8321289212864111c31b7321b68316932174721797617976169921,
  0x3eb212972129e7132821b7421bd74128e31b6321622b1247217c321331412942128721b31410632122c3121141b43212b9213383107321b76410243112c3128921683212863122182b73213cb312442129eb1b2b41,
  0x297213282129e71b6b2133e7133141b6321b7c3162b6172431247217eb41287210632128671b9241b77213cb712b921744212114116961073210243128921286316343122182b6831b7321bb76129761,
  0x3210142101421014210142101421b6321014217d321be3210142101421063210142101421014210142101421b43210142101421014210142101421073210142101421bb3216932101421b7321,
  0x32123c31b6b210772166161b63217614161771b7c31bd74106321287217eb4124721724313c771212412b92164161b772166921634313142128921024310732122182b683129761,
  0x3eb2100321b6b2123c3177c31b632128e3107721b742106321b31412872129421761417c32124721338312b921b43216343122c3131421683212892112c3102431b174107321,
  0xbc431003211124111241b6321112411124106321b8721b7c317d32111241bc321b8821112411124169421b8631bc731314211124111241b7721b83211124169321,
  0x3eb21b6b210032111141b6321bbe310632111141bb42111141be32168e3129421be73107721bb7217c32111141b43211114168321bbb2161421bb631b7721,
  0xb6b21be76100321b63210632114d713d76123c317796128721b7c31634312441233d717eb412b92131421077216142124721222412892129761,
  0x386213862138621003217932179321793217932179321793217932179321793217932179321793217932179321b4321793217932179321,
  0xb7e3168421b342100321be7613c76106431b3341287217716121c316142114d71314212b9217eb4161341b62b1bd741b9241,
  0x68421b7e31b3421bbe7100321b741228e31bb421614213d6b133831be32131421be6b1b7421bb72168321be731b4321,
  0x79721b34217972179721003217972179721287217972169421314217972179721bc321797217d32179721,
  0x3eb2161421b7d313d7217c2b20032128e31287213383131421b3c7214971294212b92168321bb721,
  0xb34217124171431074213d7210032128721314211497166921be76128e712b921b7c31,
  0x11000110001100011000110001100011000110001100011000110001100011,
  0xb7611b77117991634411346110341100311073117431177311b8821,
  0xb441134411b741134611338310341112c11003117c31107311,
  0x7db11244116942162832034111183111c1100311,
  0xb44117cb11b76113cdb103411bb421b7711,
  0x16d6124711b76110341121861,
  0xb44117db117296103411,
  0xb681221861,
  0xb4411,
]

private def depthFiveReplayRows19 : Array ℕ := #[
  0x100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x7cb41b8621b872166231642312b6212b721024312473124431bc32103432b6b21bb2417cb3268322242b2b6631b6321b7321b773168922334416343222b612bb2134341b832134431346310343100331073317433177331744322beb16662166421646216442166321643210632100021002411284102441bc33124741b6b3124441681426833229742b3341b6331b7331bb681622812b66162b612b761,
  0x773217cb41b8421b74612b62162b212b7212b421024313eb4124731bb621b6b21bb721bb24107322b6631b6431b6321b4321b7321b7431b7731b8b21622b12bb21bb8217174234631247326662133831664217c33164621697426442132b616632132b7164321668210632168321000212b431002411428112841bb631b6b31bb7316666107332b334161342b6331b4331b733162b612b641b8b31,
  0x743217cb412b62177321692312b72111831b7761024313e6b1b7771b6b21b86326832224431b6b4232821b6321b88217db31b732122b6166621344312bb216642134631024336462103431b62b164421003317d33166321073316666164321696216664106321694216932100021692416644100241b433211841b6b316134264641b33412b66132831b6331b883164441b73312b761,
  0x3eb212b6217cb4174321b76412b721b746177321b7441bb621b7761bc321bb421bb721b77716662163432b632168e31b43217cb31b7321622b1646212bb2134631242b1b8321b2b610343122b4166321b2b410033132b416432132b61668213eb310632132b71683216882100021122817733161342bb6312b692bc331bb431bb731281426663162b61b63312b641b43312b761,
  0x7321b84217cb41334612b721743212964266621343410243177321b663166421328212473162821b632164621344312443166441b7321644212bb212434128241b77316632103431b62b1646416924264321003312344164461bb461063210733166921644416892100021743316814266631296610024177331b334166431328311284162831b63316463129761,
  0x6662162b21073217cb412b7217db71664212b42174321b7461b6b2122c3164621bb72177321b7761b632122b6164421b43217db31b7771b73212bb2166321b7431644613383103431b62b16432112c3169621668210033132b61063217c3316942168321693216982100021bb741664312b43174331b7732b6b3162b6164631bb7317733100333b633129761,
  0x7743179322646610732177441793226462177731b6631b6b2174321bc321793226442179322b6321bb2417732128421793226632179322b7321674412443177771b83216432122441b773166631243413863238632063217933279332664317933229661699210002111181793326463121441b3341b6b3174331bc331793326443179332b6331,
  0x3eb217c3217c2b12b721bbe310732177cb12b421be3216442121c32bb421b74617432122b61b6321b744166321622b1b4321b7761773212bb21b7321b774164321bbb2103431b777166821bb32166431b2b4106321beb310033129661683213eb3168821b82b10002132b710733162b612b431be3316443129641bb431b77327433129761,
  0x7d32169e712b721be32264421b66310732132821b6b2124241b7e330243122b6166321b6321743217cb323463122471bbc32247312bb2164321b7321773216962103431b62b133eb1244317797206321b77316463169421003316b142693217d331696610002162b6164431692410733132831b6b3177741696410024129761,
  0x644217cdb12b7217c321b87217cb41328212b42107321b64316632122b61bc321bb721b632122c31346310032374321b4321643212bb212473133831b732166821b8321b62b177321b74310632112c312443132b616692168321003310743368921bb441000217c331b873132b71328312b43107331077326633129761,
  0xb84212b721b663134431328217cb4166321b6b217d32207321628216643102431b63213463174731b74616432124241bc2b174321764716463124731b73210343177431b77610632122471bb46177321282416443124431b77310033177731b843100021b3341bb4713283132b7166331b6b312864107331,
  0x3eb21bb62169e71663217db417c3217cb412b42122b61be321bb42107321b7641b6321622b16432168e3164631b7461b43212bb21668217cb3174321b7441b732132b410632122243bb321b776169421b2b416832162b617732168821698213eb31000212964166331b77717c33132b712b43129761,
  0xb7721244217972268322b872179722b6b21be831bc7313d6b17972234631643210243177721b88217972228421296612bb217963279632796323214103431743212473124141bb461b8631bbc3132b61b77612beb179732294326147100331000212443122471bb471b8731bb861b6b31,
  0x321be731b7721b3d7224421b6431b6b217c3217742124722643217d322b6321bb7210732129661616416682174431b432164431b7461777210077206321b62b1b7321666b17432162b61614716832174731b743106631b776169921bb63100021bb243b7731676812443129761,
  0x32123c3169e71b7721118317d321244216432134631beb6169661b63216962177c32774210732169e317c3222bb2100323bb2417db310632103431beb7169641b732169421669217772174321b83236932111c3168921294323283100021003316833269461b7731,
  0x3eb210032122b61b64317c2b164321bc2b2294217cb417c321be321b632177cb1bc321be2b102431b7641073212bb21b43216287206321b3141bbb21b7461b8321242b1b7321bb3216832132b6124731296417432102433b74313d732000213eb3100331b7761,
  0xbc43100321643213cb41b6b2162821b7721b74227cb4132141b63212442177942b94610773102431be6b12bb2107321063216b142bb2410343106631bb461b7461b1742b732133eb132b6132341744312473132831b2b827432100021b843129761,
  0x63421b64310032169e71b6b21be73169621294217d32166821b63217c321b8322bb7212442133831747212bb2106321b432107321003230343122c316942121c326614168321b732132b616932112c313283169821774217417200021b7431,
  0x176211762100321176211762117621176211762117621b6321176211762117621bc32117621176210632117721177211772117721073211772117721b8321177211772117721b732117721177211772117721177211772100021,
  0x3eb21b74217cdb10032133e71668213d77174421bb421b63217eb41be321b2b617c32168e31063212b921b8b21b3141b4321b764103431b62b1073217cb3168321242b1bb321b3161b73216882168921b2b416343129761,
  0x247217ddb1b6b21003212314161741be32272431b6321066317d32174421b77210632162b122b9212b412024317d7717cb3269421244217db31bb24107321b3341617716932107731b7321634316992174721,
  0x3eb216682124721b7421003217d312b872129421b6321be731724313383106321bb721bc3217c3217442123eb102431b432103431b62b1b863168321b8321b6b410732122c3163431bb631b732112c31,
  0x62821b6b210663124721003217164162b61b6321be831671410632121141b882123c312b921b77213d77161771bb821034317442177141b3341003133283163431244210732171761bbc31,
  0x3eb2107721622b11183162b6100321bbe31b63217db410632133e71be731be3217d3212b92172431296417c32116961b4321bbb21683216641263431b174169321bb3216882129761,
  0xb6b21bc7617cdb1761410772100321b632106321617716616173cb133e717eb412b921bc3212842123c3166921b7721024316343132831bb712b832112282bb24129761,
  0x38621386213862138621386213862100321793217932179321793217932179321793217932179321793217932179321b4321793217932179321793217932179321,
  0xb7e31b2812118312214168421b3421003213334162b122472164161077212b9216942169e317d32176141034313183121c3102431b7721693217db31,
  0x3eb21b7e317ddb168421b2861b3421bb4210032129641b7421b3141247212b921be3217eb41bc321073126832116941b4321779327c32129761,
  0x1696168421bc431b8161b34212224177961003213d7613d6b1064312b92124721b334122141318310343133d71077216142129761,
  0x68421779611183133831b342169e7174171294210032177db169421b742166921bb721247216832161421be7317d321b4321,
  0x644123d721b7e31b3421771610643116d71b8721003213d6b12b92174171614213d76128421bc321b62b129761,
  0x797217972179721b342179721bb4217972129421797210032179721797217972168321be3217972179721,
  0x643111831b3421b7d313d7216142169421b3341bb161003216134169631b3d7169e3103431,
  0x3eb2122c216142133422b7d3111c123d72129421b87212b9210032168321b8631bb721,
  0x3cb41b34217ddb1bc431074213c741669213d7212b92173c310032129761,
  0x3eb21b3421b314169421bb4217143116d41074212b9213d72168e31,
  0xb3421b334112c1231831bb161b7d31711412b921b8721,
  0x1100011000110001100011000110001100011,
  0xb7611b7711bb161bb7226816121861,
  0xb4411b7611b7411b771121861,
  0x7db11b761121c21,
  0xb44117cb11,
]

private def depthFiveReplayRows20 : Array ℕ := #[
  0x10000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x74321773210243124731328212434133c3123441118333eb61b6b21bb24169762228326282123c322824103432b6631b6321b73212bb217442324732111822b821696327dbb26924233441b62b111c32334612283166621664216462164421663216432106321000210024112841328312477124741244712444122892b6b3122381668922987262831283412286122871b3341b6331b7331,
  0x7c321073212b42174321b744177321b77412443179322bb621b6b21bb721bb241bc321793222842179322b6631b6431b6321b4321b7321b7431b773122b412b82138632b83213863266421b62b164621b7432644213863266321bb66164321668210632168321000212b431743311428177331793320244179332bb631b6b31bb73179332bc331793322843179332b33412b641b6331,
  0x7d321328210732102431b7461743212473133c3177321b6b21b77713eb71bb241b832206432b66310343222b61b6321666212bb21b732166421024332b82164621247327796264421b62b134431663212283134631643216962103431063216942169321000213283107331002416644174331128416466177331b6b31646412b661247716446162b61b334164441bb841,
  0x321164617c3211646107321bbe313cb41bb62174321b6b21be321bb72177321bb241b6631164616642116461b632168e31b43217cb31b73211646164421bbb21b7731164616632116461bb321b2b41643211646166821beb310632116461683216882100021164617c33116461073311646116461bb63174331b6b31be331bb7317733116461b33411646166431,
  0x321b87217cb41bc731666210732116661b7461b6b21664217432116661b6631bc321284217732116661b632116661644211666116661b73212b8216632134431b8321b773116661643213463122831166611666106321034316692116661689210002100331b8731166611666166631073311766117661b6b31664317433117661b3341bc33128431,
  0x3eb21003212b4217d3217c321bb621b764107321b6b21646213e6b1bb721b744174321b643164421beb61b63213383177321b43216632122c31b7321b314364461b74316432122b41696216682122831b6b610632132b4169421683216932169821000213eb31003312b4317d3317c331bb6316833207331b6b316463129641bb7312974274331,
  0xbc43100321077226462123c310243134341b6b2107321628216442122b61247313eb71bb24174321b6321663212bb2124431344312244177321b7321643210243324341346313d73266631b77310632124732696330343132831664316992100021b84312144100331077326463162b610024122892b6b3107331628316443129761,
  0x3eb211244100321bb62112441124417c321b6b21b6631bb42107321be321b64311244166321bb241b6321124417432112441b4321124416432112441b7321124417732112441b7431bb3210632112441b7731124416832112441688211244100021124413eb311244100331bb63112441124417c331b6b31b3341bb43107331,
  0x118316442100321764717cb417d321b6b2174731be83107722663210732176741b7461b8821b6321774312bb2169e3164321743212b8216962166431b732177731b62b1b6b610632177321774416942164631034316932132b61bb761000212244111c3169241644310033111871228617d331b6b316964177741,
  0x3eb21bb6212b4210032114241b6631b6b21663217c32123c31b6431bb721142410732133831b63211424164321b8b2114241b43212b821668217432114241b732122c31063211424122831b74316692168321773211424168921142410002112c31b84313eb31bb6312b431003311424114241b6b3166331,
  0x7772179722b8721003213db61b6b217972202431bc731797223443133c317972228421643213db712bb217963224731796322b821346312247129661b6b617432179732b7761228312443179732b8631034317973232b61bb7610002179732b7771614417773122861b87310033179732b6b31,
  0x6621be7312b4211146100321b6b21bbe313db417d321114617c321bb7216432111461b6321114610732168e3166821beb41b432111461bbb217cb310632111461b732111461743211146168321b2b41693216882169821114610002111461b7731bb63106631114612b4311146100331,
  0xb6631bc431774210773100321344317cb41228320243164321646317792233c31b6321bb762777217443107321346312b821242412473106321644316144122182b73212283102433747317432103431b776132b6124431000210663161471b8431b7731b33412473277431,
  0x3eb21b77212b421b8721b6b2100321b643164321622b17742133831bb7217c321b632166821bc32177c3234631bb24107321b432106321242b177721beb71b8321b3141b732168321b863122c31034312943274321b74310002122b412443112c31b33413eb31b7731,
  0x747217cdb1b7721b6b216342100321779227cb41bc322696217d321b8322b632133c312bb217742123c3169e312b8210632107321121827db3132831694216692122831b7321bc32369321777216892132b61bb7610002131761b8732b33417dbb124431,
  0x164211642163421174211742117421003211742117421174211742117421b6321be3217c3211742117421174210632117421b4321174210732117421174211742168321bb321b732117421174211742117421174210002116431164311643116431,
  0x724313db61b6b21b872124421b772100321b86717cb41bc77102431b6321284212bb2133c31bc321063212b8213214123c313283164d720663107321b832122831b863124731b7321034310243332b61bb76100021744312214229761,
  0x3eb2111c212942169621be771614716682100321b74227cb41666b1b632133cb17d321b6b61063217c32174721b764106631b432169421b31417db3168321073212964169321646b1b73216982166141bb7610002122c3177241,
  0x73c31b6b21bc431744213d77172431be77100321b772124421b6321b88212bb210632162b61066312b821bb821bbc323db71bb2416614174721166920773169242073212864103431b732124731b33410002129761,
  0xb74211762129421176211762117621bb421176210032117621b6321176210632117721be32117721bc321177217c32117721b4321177216832117721b832117721bb321177210732117721b73211772100021,
  0xb6b2111c21661417d7313214134412346310341200321b632106321b77217442124172244217d32133c3169421729727d7713db71bb24169761228316932123c3122861034316992107321b7321,
  0x3862138621b74213862138621386213862138621386210032179321793217932179321793217932179321793217932179321b4321793217932179321793217932179321793217932179321,
  0xb7e31066312314134631b872174922b696168421b3421003212b921284216414102431b772107431bc32133c31bc73124421b7eb17442122831b832106431b33410343171761,
  0x3eb21b7e312942101141b7421bb4216842101141b34210114100321bb72101141be73169421be321b7721011416832101141b432101141693210114168821bb32174421,
  0x34631b7e313cb41bc4316842107721b8161b3421318312b92100321b87127eb412b8216692171641bc2b1b772133c31064310743122831b3341bb24124421,
  0x3eb212472129421684213dcb1b8721b7421b342112c120772177c310032133cb12b821b3141bb82168321bc321b62b1b7721b4321bc731242b1b8321,
  0xb696168421247212124169e7131831b3421169612b921331416942100321077217614106431024317d73122861b2941693217d3217d741,
  0x68421be76129421b7e31bb4213edb1b34217c2b1b74211143277961bb7210032168e316832111432be321be731b3341bb412b4321,
  0x169613d72131831b7e3177961b3421bc7612b921b882106431284212b82100321661717eb417717102431bc32129761,
  0x3eb2131831294213d721b7e31b342122c21694211124166921b7421bb72163821003211124169e311124169321,
  0x79721797217972179721b34217972179721797212472179721797217972179721003217972179721,
  0x3eb21b3c7129421bb421b3421b7d31b8721be76122c21bb16161421bb721b742123eb100321,
  0x742164d7116692b3421244122b921614213d721be761298216963124721bb821,
  0x3eb213cb4129421614213dcb12b921b7d31b8821638213d721b8b21bb721,
  0x714312be92b3421669212b92107421b8721b33412982128421,
  0x694213db41b34217dcb12b921bb16163821b7d3107421,
  0x3cb41b3421228612b92171241bc43121861,
  0x3eb21b3421294212b9216382121861,
  0xb3421b33417d7217d431,
  0x110001100011,
  0xb7611,
]

private def depthFiveReplayRows21 : Array ℕ := #[
  0x1000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x344213462103421003210732174321773213cb71b6b212862128721becb1b7e33b6b427c3220643222b612bb21bb632b6631b6321b7321b77310343228b213d732288210773229432b62b177962666216642164621644216632164321063210002100241b6831024413443134631034310033107331743317733174432b6b3128631287316617229942242812b661bb8412b761,
  0x346217cb410342112c21003217c32107321bb62174321bb7217732173eb123c31338313c2b122b61622b12bb21b6631b6431b6321b4321b7321b74316662177962664213d7326462122c3164421077326632121c3264321668210632168321000212b43134431bb7413463132b710343112c31003317c33107331bb63174331bb731773312b6616646162b61664412b761,
  0xbc63103421b7c3111c21003217d321286210732162821287217432114461144617732128241bc321666211446114461b632169e317db31b732128b211446164421b83211446166321144611446164321696211446106321694216932100021b8631b6831b8431b873111841034311446111c31003317d3312863107331628312873174331283411446177331,
  0x3eb21034217cb4112c21b764100321b74617c321bb42107321b776133831b774174321b7771b66312bb2177321242b1b632168e31b43217cb31b73212473266321b2b61b7731b62b164321b2b416682168923063216617268321688210002132b412b43132b61002413eb310343132b7112c312b66100331b77327c331bb431073312b641286612b761,
  0x3421666213344128621247310032166421b746128721244310732164621b7761b882124341743216442133461b6321b2b42773216632128b21b7321288213283164321b62b1b7731287322442306321344316692112c32689210002134631b683132b61bb47100241034316663132b712863112841003316643128661287310244107331,
  0x34210144128621bb62111c21014410032128e317d3217c32128421014410732101441014412bb21bc321b8b21743210144169e31b432128b21014416432101441b83216682101441014410632101441694216832169321698210002101441b68312b431b843101441034310144128631bb63111c310144100331014417d3317c331,
  0x6462101461b82417cb41b7c31b6b2100321644210146101461b663101461bb24107321663210146101461b63210146123c3174321643213283128821b7321014610146177321063210146101461b77310146101461699210002101461b6831014610146101461034316463101461014610146101461b6b310033164431,
  0x3eb21bb6217c2b1644217cb41b6b2122b6100321b7641bb721622b166321b7461b6431be32107321b7441b6321242b164321b7761b4321b2b6174321b7741b732122b4106321bb32166431b2b4177321296616882132b41000213d7326463132b612b43162b61034313eb31bb631296416443132b71b6b3129761,
  0xb872102431bc43162821b6b21b7c312872100321bc731284217d3213cb71797222bb2179632796326432179632bc2b16962128b21282412882179632796327432179732287326942179732797326932179732b86310002128661b68316924179732b843103431282b1b8731002412867162831b6b31,
  0x3eb21be7310243112c2106621338312872128e3100321bb721be831b6431b88217c32164321b7461b632123eb1073216682128b21b432128821bb6410632129661b732128732743216832134631b743168921b6b41000213cb316443122c31286312b43103431bb6313eb31bb7410024112c31,
  0x66217772102431b6b21b663128721b7c3177972003216643174431643212bb2124731bb241b632132831344310343207321646312882106321764712443123c31b7321b776134631bb4617432164431774310002124732b683128631b7731b77710343161441317710663177731,
  0x144211442114421144211442114421144211442114421003211442114421144217d32114421b632114421bc321144211442114421b4321144211442114421b832114421b7321144216932114421144211442100021144311443114431144311443103431144311443114431,
  0x3cb61b6631b6b217742128721b824163421b7c313c73100321beb612bb213443132831b6321bb241777210343228b2106321288212866107321beb713cb323463122471b732123c3124431bb69233eb10002128631b683106631638322473203431282b1b7731,
  0x1462114621146211462163421146211462114621146211462100321146211462114621b632114621146217c321063211472114721b4321147211472107321683211472114721b7321147211472114721000211463114631b74311463114631034312b431,
  0x28e716342169e71287210243111c21696213443128421b8671003213c7317db71b6321b94617d32106321bc32169e3128821bc73269421669217db31b8321073216932103832b7321b947128631000213c732b68312443169eb16924103431,
  0x3eb21b6b21622b1b772129661bb42133e7174721bbe31bb7212bb210032177cb1b6321b2b6106321be32128921bbb217c32162b61b4321b62b168321b746106631bb3210732129641b7321b2b410002176b4174431beb31bb63129761,
  0xb6b21b96412872172431b772102431b7422328317cb412bb213d6b100321b6321063213c7313cb7128921bb2412882134631077310663124731bb46128671b746177c322863107321b73210002124141b683132b6123c31,
  0x244213862138621386213862138621386213862128421386213862138621003217932179321793217932179321793217932179321b43217932179321b8321793217932179321793217932100021386313863138631,
  0xb7e3128721244213cdb1744217942202431b77212bb217cb4168421b3421003217943206631289213463128821bb2417174132141bb461794327472128631247316614107731b746100021b7631b6831,
  0x3eb21287217cdb112c21bb4212442177db1024312bb21744217cb41b34217c432003213c2b12892168e31be321242b168321b7641b4321b31417c32168821bb3217cb31247317793200021b2b41,
  0x17621176211762117621176211762117621244211772117721b342117721177210032169421177211772117721bc321177217d3216932117721b83211772117721177211772100021,
  0x28721b7421b7e3112c210663177c31684212b92102431bb721b34217eb41b7721be7310032107312288216832174421b62b128631b43213c73177932b6b417c3210643129761,
  0x663121c21b7e31716416842162b122b921bd74102431b3421346317714124421b7721003212882107312bb1610743161771bb241169617442106431be73231341,
  0x3eb213c6317dcb1b742169e71bc4312b921284217db41b3421b87126942129641289213c2b100321bc2b128631be321693217db71b43213c633b8321bb321,
  0x231416842164141b7e3121c212b92107721b8821b342102431bd7416692128921b7c312882100321b77212442106431661613c7716892129761,
  0x68421344123c63112c21b7e31b742121c2128e31b3421bb7210772122c212892163821288212417200321be731b77217796124421b4321,
  0x3c7613d7213c631b87212b921bc43128421b342128641b3d7102431289212863107721b7c31bc2b100321b2941b8631bc321,
  0x1421014210142101421014210142101421014210142101421014210142101421014210142101421014210032101421,
  0x1696134631779612b9213d721b7e31b342128e71064312863128921bb82128821b924121141b7c31bd741,
  0x247217972179721797216942179721b34217972179721b7421797217972179721797217972179721,
  0x33141247212b921064313c631b3421286313d72166d712892121241288210243121c21,
  0x3eb21bb4212b921247213d741b342116941638217c2b1bb721bbe3161421bbb21,
  0x69421074211441228631b342128421bc4316142128921696313d721,
  0x3eb212b9212863112c2161421638212472128e3128921bb721,
  0x614211416114161b3421b8821141610742124721,
  0xbb4213c72103821b3421038212842103821,
  0x3ed3171241b34216114121861,
  0xb114106821b342113c21,
  0x3cb41b3421,
  0x79421,
]

private def depthFiveReplayRows22 : Array ℕ := #[
  0x100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x7cb41b7461bc631bc7313424134421284210342100321073217432177321b88212bb21717622473224423bc32132831b8172b6631b6321b7321b77312218223c31b8321628726662166421646216442166321643210632100021002411284102441bb761b8631b8731244413344132b71b773233461343413387234431284310343100331073317433177331b8831,
  0x3eb2134241b7641344213383134621b6b210342112c21003217c321073213eb7174321242b177321b8b2132831b2b42b6631b6431b6321b4321b7321b7431646217cbb264421b62b166321bb24364321668210632168321000212b43100241bb4611284122c31b843132b41343413eb312474122381344317cbb334631b6b310343112c31003317c33107331,
  0x344217cb412434134621b7461b6b2103421b776111c21003217d321b83220732166621771427432166421b66317732164621b632169e3164421b73217164366321b7731b62b16432169621bb24306321694216932100021692416664100241343411184112841bb77166441024413443164661247713463164641b6b31034316446111c3100331,
  0x3eb211644134621bb62116441b6b2103421bb72112c21bb24100321164417c321164410732116441be321164417432116441b632168e31b43217cb31b7321164416432116441bb321164410632116441683216882100021164412b43116441b863116441164411644134431164413eb311644134631bb63116441b6b3103431bb73112c31,
  0x34621777316282166421b6b21034213cb416664164621bb241003212bb213283164421b663107321be7726644166321b632174321247326466164321b732177321b62b16464106321b77316692123c316892100021121816134214181644410024134431b843132b6166631128413463162b616283166431b6b31034312b761,
  0x3eb21bb6217db4164621b6b2103421b7641bb72112c2164421bb24100321b74417d3217c32166321b643107321b7741b632122b4164321b43217432166821b7321b62b106321b74317732168321693216982100021bb461666312b4313443132b4100241bb4716643114281346313eb31bb6312964164631b6b3103431,
  0x74771bc63124731b6b2103421284216464122441bc731244312bb21003217963233461774717963277731b776164321796323434177741bb66179632b777174321034326663177771b6b612144169921000212966134431b8631bb76179732797320024132b6134631b8731bb771797327973212841b6b31,
  0x64421be73122c21b6b2103421bb4213cb41bb721066213eb412bb21bb2410032173eb1b8b213eb7164321be321b6321beb4107321b2b61b43211694306321b62b1b7321bb32174321b2b4168821681420002133eb1b7731166922b43168eb1bb4417cbb1b8431b743229641bb631644316698222c31,
  0x22b6169e71b6b21034210662124731328317db71b66312bb21b9142bb2410032164321244317d32169621b632102433bbc3269e3107321063217db312244169421b73212473269321344317432100021774412828269241b77316966123c3134631644310024121441223813d73229761,
  0x3eb2106621b6b210342122c21284213eb61bb72112c212bb21b764163421b643100321242b16643166821b63217c321bc321b744106321b43210732122b41b832168321b7321312b668921b774100021b7431b863132b41644312b431346312964177731bb471bb63122381b8731,
  0x14241b6b210342132831bc431b6631142411424163421b882114241be831142410032114241bb821b632114241142410632114241142411424114241073211424114241b732114241142410002114241bbc311424114241774311424114241b7731b843123c3106631,
  0x3eb21b6b21034217c2b1bb421be73163421bb7212bb21bbe3169621beb6166821bb2410032123eb1b6321bbb210632168e317c32177c32b4321beb71683217cb310732168821b7321b2b4100021b6b4132b4112281b7431beb312b431bb44106631bb631b7731,
  0xb6b2103421b6631634217742133e71242412bb216463107731becb12473129661bc73100321b6321063217772122182bc321b6b61644317443103432b832162b616144107321b732100021b86310077234631bb7610663174731282422434129761,
  0x38621034213862138621386213862138621386213862138621386217742138621386213862100321793217932179321793217932179321b432179321793217932179321793217932100021386313463138631386313863138631b743138631,
  0x342107431747216962177db1296612bb217cb417c432b914211c21616416443168421b342100321077317742169421669217d321b62b169641693217db3168921614710663100021244312247174431bb761692417793229761,
  0x3421b7e31b7721bb42128421b74222bb21bb72174721be73122c213d6b168421b2861b3421bb241003212218268e31be32168321b62b1b432116692b8321bb3217cb31bbeb100021b2b41b7631068322443133eb129761,
  0x2431b7e313db61b77213cb412bb210743173c317cb4134431684217c432b9461b3421b6b61bb2410032124731692423db7106631034327dbb20773124141b7461346310002128641b9471b7631bb76129761,
  0x6682174421b7e317d731b6431b77217db41bb72112c21684217297211c2122c21b3421242b169421bb2410032168321747213db7169321b43217d32169821346317c32100021079722414111281b7631,
  0xb872102431b7e31284212bb2174421b77216842121c217cb4162b6107431b342106631bc77122182bb24100321bc73161741bc32133872b8172b832174721b86310002122242b746129761,
  0x3eb2114141bb421b7e312bb211414168421bb721b7721141417442114141b3421be73166921141416382168e310032114141be32168821b432114141bb32114141000217cb3114141,
  0x244217ddb1024312bb216842162b61b8821b697261741b77217cb41b3421be83171142744213d77107431bb2410032103432346317d7716992124731b2b920002129761,
  0xb742117621176212442117721177211772117721177211772117721b3421177211772117721177211772117721177210032117721bc321b4321b83211772100021,
  0x7721684212b92102431b7e3124421bc431b8161b87127cb92b34217eb41b77212218221c21321413441234631641410032161771074310643174421,
  0x68421bb421b74217ccb107721b7e317c2b1bb721244217db92b34213d6b16382122182b77213882306921be73168821bb24100321be321b4321,
  0x62832b8721284213811602431b7e3168e920772166921b342124421617717eb417164134631b7721b62b121c2168921bb24100321,
  0x3eb212b92129e713d721b7421b8821b7e31bb721b8b21b342163821077212218224421bb1610643177c31b7721b314121c21,
  0x2b9213114129e71697616942102431b7e3176141b342166161b3d713463111c21069210772124421b294169e31,
  0xbb4210382128421038210382103821b7421bb721b34210382103821038210382103821038210382103821,
  0x79721797217972179721797217972179721b342179721797217972179721797217972179721,
  0xb1141694213d7416692129e710643106821b3421b74213d7217db41069211694111c21,
  0x3134128421b8721b882129e7134631b342102431b7d31bc7613d72129761,
  0x7421be4313ed313db410682129e71b3421bb721bb821b7d31b7421,
  0x1124111241074211124111241b3421112411124161421,
  0xb11412842106821b8721b283261421bb161bb721,
  0x247216142177d313ed31b342121861,
  0x6821381612472138161b3421,
  0x284217792121861,
  0xb114166d31,
]

private def depthFiveReplayRows23 : Array ℕ := #[
  0x10000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x7cb4162821b776128241b6b2132831169623244122b612bb21344213462103421003210732174321773217cb32bc2b1be6b162b42b6631b6321b7321b773166621664216462164421663216432106321000210024112841024412477124741bb4612444123c31b84316814206832bbb3232b6132b71628312834168832b6b31228412b6613346134341,
  0x3eb217cb4128421bb621b6b21bb721bc73122b61344212bb21346213eb410342112c21003217c321073216692374321b817277321b6431b6321b4321b7321b743166321b62b164321668210632168321000212b431bbc3114281bb641b8b7202441bb441b863128142b87310773232b4132b613eb3132b7128431bb631b6b31bb7312b6412b761,
  0x69e717cb4132831b6b21b746134421bb241b776134621be73266621034211694266421003217d3216462107321b66316442174321b63216632177321b73216432169621b77310632169421693210002169241334410024166641118411284166461bb47102441664413346123c316466134341247416464162b61b6b316446134431,
  0x3eb21bb6217cb4134421bb421bb721b7461664212bb2123441b776103421b7741b8b2122b4100321247327c321bc2b166321bbc32b632168e31643217cb31b7321b62b106321b2b41683216882100021122812b4310343200241b82b16464168eb1128417d772b843132b410244132b61628313eb31bb6312b64134431bb431,
  0x3442128421b6b21bc6317773134621666412bb21bc731796320342166461b776179632234410032133441b7771be6b1796326432164661796327963279632743216464166921797326892100021334612beb114181bb4610024134341b86312b661bb4711284166631b873132b6179732024413443128431b6b31,
  0x64621be731b6b217cb4134621bb721644212bb21bb24122c2103421007720662112c2111c21b776100321b6431643217c321b63216682107321b432106321b62b1b73216832174321698210002111281b77312b43166631b6b410024174972bb4411428166431bb7411284132b6134431bb6316463129761,
  0x22441644213462123c2124431bc4312bb21668320662103421282412434177431be732bb8216342100321b7761b1742b632133461beb710632107321b777121441b73213434169921000211118129661bb4616643133eb1bb742002410683262b61bb471b84313443162831128412974229761,
  0x3eb212842133e71bb4217cb41066212bb2124431b764103421bbe3122c21b74616342102433b6431bbb210032122b41b6321be3210632124732b4321b774107321bb321b7321b2b410002133342b7431034322b4312969264631beb310024132b4134431296411428132b616443129761,
  0xb6b21066216744133e717cb412bb2123c21744310342124431634216663162b426962111c21747417473100321b6321063217d32169e3169421b62b17db316932107321b73210002164631bb4616924133143774417773169661344310024164431bb4713d63332b6129761,
  0x3862138621386213862138621386213862138621034213862138621386213862138621386213862138621386210032179321793217932179321b4321793217932179321793210002138631386313863177431b7431344313863138631386313863138631b843138631,
  0x2842122471bc631777212bb2106421b6631034216283221c21bb241beb6162872bc731244317792368421b342100321bb142b8172bc321beb7177c32b8321243412473200021b7631644310343234431b86310683222441b877174761b8b3277431b7731,
  0x3eb2166431bb421064212bb21bb7217cb41034217c432668217db7177721b764112c212966168421b2861b3421b74610032168e316832122b41b432168821bb3217cb3100021b2b4134431b776169241296412b43132b41b7431b77410663129761,
  0x6421b7e3168e322bb213d74277421034216463173c317c43229661bb24121c216842168eb2b9461b342128241777210032164431b62b13238262b61b1742744310002161441b9471b76312beb106832243410663133eb12864129761,
  0x284217ddb1074312bb2124241bb721034217cb4124731b6431b86717c4327742112c2121c21bb641b342122c21beb416382100321b7461bc321b4321b83212968200021bbeb1b7441b6b41744312473232b412b43161471b7761,
  0x696217cdb12bb21747210743103421696617cb4124241247316842164431bb241b87236b142b34216692102433774210773100321344316892122471244310002106631614711218106832b763177c322473229761,
  0x3eb21bb4212bb21b7e317c2b10342122142644317cb4168421242b124731b2861bbb217c432b3421b7641638217db3222c21b62b100321be321b4321bb3210002122b4124431b2b4128641b3141b763176b41,
  0x3c4312bb21b7721b7e3103421b8821b8671684217cb4107431bc7713d6b124731be831b3421be6b1344312414121c2106631beb3200321bc321b832100021b746107731b8631b17422443129761,
  0x3eb212bb217442177c3103421bb721684213db41bb6417cb416964162b616942112c21b34216382111c217c43206921b62b1747216982100321b432100021676817db31b7461b314129761,
  0x2bb2161471711420342168421b772174421bc43162b617cb41b94613443106631b342107431247313d74271741b62b1024336174121c21003210002128241724712414129761,
  0xbb42103821038210342103821bb72103821b77210382103821038217442103821b34210382103821038210382103821038210382103821038210002103831b863103831,
  0x68e32684210342162b61b3c720663134431b914269421bb8217cb4171461b342177932be6b17442111c216614124731699213d74238921000217324129761,
  0x68421b6431034213d832b8821bb721b7e31b8b21bc4313db82b772106821b342113c21be831bc2b173c31be73171461bc6b1744213882100021b4431,
  0xbc63103421177211772117721177211772117721177211772117721b342117721177211772117721177211772117721177211772100021,
  0xb4141034213ed313d7213d761694217c2b1b7e312964106821bbb21b3421bbe31b77217987268821b62b169821169613882129761,
  0x34213d4323ed31244213d721669213d761b7e310772128641b34216696171641be6b1b772138921064313214173c31,
  0x3421bc4323c431b742129641bb7212442106821b7e313d761b3421169610772113c213892177961b772138821,
  0x243169421b88213ed31741417c832b84123d72124421b34210692106431389217eb41be83107721,
  0x7972179721797217972179721b7421797217972179721b34217972124421797217972179721,
  0xb8721024313c431311413ed316641206431bc761b3421389213d7216416129761,
  0x6692131872024310682106431bb72164161b7421b342177db1b7d3129761,
  0x64161064310243121141749613ed3138921b3421bb161bc431,
  0xb1141074213441202431b3c71bb7213ed31b34213d741,
  0x381613816131341074213816106921b3421,
  0xb11417c83138921b8b2177921bb721,
  0x38921b8721614213c431,
  0xb11417143121861,
  0xbcc31,
]

private def depthFiveReplayRows24 : Array ℕ := #[
  0x1000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x7cb41b7461b6b213c73122b612bb21b7c3123c213cb7133862121823eb613244128b21342413442134621034210032107321743217732166621b6321b7321644216632164321063210002100241128410244124771247412447124441b6b61bb761bb77138932b68313d6333d7322863128731b334332b6132b71b7732b6b3162b612b761,
  0x3eb21bb621b6b21bb721bb2412bb21b7741b7c3128e3123c2177c32342413e6b13442122c21346213c2b10342112c21003217c32107321b643174321b432164321668210632168321000212b431002411428112841bb66102441b6b61bb461bb761247413cb31b68312974228631143822873132b41666613eb31bb631b6b31bb731,
  0x69e71b6b213c4313c6312bb21bc631bc43166621bc7313cb71344217963228b2134621796327963203421bc2b111c21003217d3217963264321696217db31743216942169321000216924111871002417973211841bbc3179732282b1024417dbb1b8631b6831b8431b8731628312873128431283417973279732b6b31,
  0x66621b6b21bb421bb72166421bb241b746114661344211466122b41bbe31644211466114661bbb21034211466112c21beb410032114661b632168e31b43217cb31b73216882100021146612b43114661002411466114661bb46164641beb31bb441146612863114661146611466128731146612b641bb63166631,
  0xb6b2133e71646212bb213c631344212876264421b7c313c7313462128b210662123c213eb7103421b66316342124423b7eb100321b632106321334416692107321b73210002112181bb24364461b7731002413c73238932644412b6611284128631b68316663162b61024412873128661664312b761,
  0x386213862138621344213862138621386213862138621346213862138621386213862138621034213862138621386213862138621003217932179321b4321b832179321000213863138631b743138631386316663138631386313863128631386316643138631b843138631386313863128431,
  0x34421744312bb217cb416464106621bb2413462174731b7c3128b216446106421b6631034217743121c21b77616744168421b3421003217773177741b77716992100021b7631b6b612966177771389326643100241b77312863162b6128661b68316463112841149822873129761,
  0x3eb21bb42106621bb7217cb41be73134621bb24128e31014610642101461b6631014610342101461b6431014616842101461b34210146100321be321b4321bb32100021b2b41b7631014612b43101461b7431b6b416463101461b7731bb441b6831014613cb31bb74164431,
  0x149222bb21b86323c43134621697423c631064212824128b2169621bd7423cb7103421069233c7316842128732b1861b34217d433bc73200321bc321b832100021b8633b1871774317d732286612144128631b8771b8631b87327d742644316283128671b8431,
  0x3eb212bb21b7e31346213cdb106421242b12443128e3128b2166821bb821beb6103421b64316842122b413c73112c21b34216382121c2122c2100321b4321000217eb81767413cb32b76312b431286310683264431b74317743133eb1b683132b41b7731,
  0x2bb21346210642131862777217cb4166431b663128b21244317c432b7c310342168421bd742764413434164631b34217443124341b62b121c2100321000213893262b612244164431b763174731b9741282b1bb7612867100241b683174761,
  0x64210382103821bb7216962103821038210382103821038210382103821034210382103821038216942103821b342103821038210382103821038210002103831038310383128631038312b43103831b863103831038310383134431,
  0xb82412473107431b7e31b88213db617742128b213c631bb2416842103421b7c317c432244310773128661b34213db7177721b62b13c7313892100021732412473228631243417443128671b7631282b1066313443129761,
  0xb14416463166821bb721b7e3107431242b128b2128e3168421b6431034213d6b177421b76416443106821b342113c210773122b41389213882100021b44312863129641b2b41b7441066312b43134431bb76174431,
  0x3cb61b66317d731bc631747213cb4128b2168421bc4313c6310342169242694216692173c3128241b342106921bc7317742111c2169e3100021286313c731066317db316924134431b8631282b1b7631,
  0x14621146211462114621146211462168421147211472114721034211472114721147211472114721b342114721147211472114721147210002114631b443114631344311463114631146312b431,
  0xb9641b7721b82413db61684212892166d3224731bb821034213c631bb24107431b6b61b7c31b3421389217793206631286712863100021b21813443124431b7461732413c73129761,
  0xb4141bd7417db42744213cdb128921b8b217d43228e3103421696823c63106821bc7717eb82b34213c2b173c313882128631bc6b100021b2281b8141b44317db817eb8124431,
  0x64d3268421bd741b8241b7721be832b7e3174421034217cb412473106631bb24138921b3421b7c3171741074313443124141000216174129e81749322114229761,
  0x6842168e32be431bb721289217c2b1b7721b7e3103421bbb2106821be77174421bbe31b34216882138821be73113c2168e310002162bb2b28313cb81b4431,
  0xb81637c431bc631289210663169421b914203421b9461bc431389213c77106921b3421286317d731744217db71694610002169e3114d4207431,
  0xb414106631b6431bb7213cdb1b8241b69610342106821b77212964134431646b1b34213882124731be771b7c3113c21000210683274241,
  0x71641b882107721661417c431b8241034213892134431becb1b772128631b34213c631bb241be83124731b7c310002129761,
  0xb74211614169421bb721b8b2116141034211772117721177211772117721b3421177211772117721177211772100021,
  0x3c76128921669213443138921034213ed313d721286310772166961b342168921b77213c6310643129761,
  0xb414128921b7421bb7210682103421242b12863128e313d72138821b34213d6b107721b62b1b7721,
  0x79721244217972179721034217972179721797217972179721b3421797217972179721,
  0xb8821b3c7106821bb721034213db41bbb217c2b13882168821b3421b7d313d721,
  0x3cd313d831286310342166161064312442114d713ed31b342129761,
  0x682128631b8b21034213816106921b74213c43128e31b3421,
  0x3c7213cd3103421bb8213d831311417792129761,
  0x1421014210142101421014210142101421,
  0xbc63103421069213c72107421,
  0xb11410342138821bb721,
  0x342121861,
  0x61421,
]

private def depthFiveReplayRows25 : Array ℕ := #[
  0x100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0xb6b212bb21b7761b777179632796322b821bc631bc731796323d432796323e6b17963229432796322283132441beb61666213442134621034210032164321743210002100241128410244124771247412447133c31797327973279732bb461bb4717973279732b8631b8731284313ebb12286122871034322b66132b61b6b31,
  0x38621386213862138621386213862138621386213862138621386213862166621386216642138621646213862134421386213462138621034213862100321b432100021b74313863138631386313863138631386313863138631386313863138631386313863138631b843138631386313863138631386313863138631,
  0x2bb217cb41bb24102433666212b821324416642166832b31426462162b423424164421294323442106621229423462106421696210342168421b34210032100021b76311187100241b77311184112841bb8426664133c31bb4616646124771bb47166441247412b661646612447162b61646412444133441,
  0xbb42166421038210382103821646210382103821038216442103821038210382134421038210382103821064210382103821038210342103821b34210382100021038312b43103831b743103831b773103831038310383103831038310383103831b863103831038310383128431038310383103831,
  0x74731b7e317cb41bb2416442177431164613cb41bc4310662134421164611646116461064213462116461b663116461684210342166921b342138921000217324116461b763116461002413344116461b7731164616444133c311646116461164616663116461b8431164611646166431,
  0x64421bb721b7e317cb412b821be731066217c43234421b7461bb8213eb41064213d7623462166821b66317497268421b64310342106821b34213882100021b44317db312b431b76312b83200241b74316663114281b7731b873233c31bb44166431779322964131872024412b761,
  0x7ddb124341066212b8217443134421bc6313c4317c43206421774417473134621bc731b6631234416842164441774310342138921b3421699210002166631777317324129661b763129692002416643106832b8b7233461b7731b86311284164631bbb320743234341,
  0xb1441bb721242b1344217cb41bb24177cb106421b76417443122b4134621b7461b66312473268421b7441b6431b286103421b7761b3421b62b100021b2831b4431b3c312b431b7771b7631bb2430024162b61b7431779322286129641b7731298727774129761,
  0x3442169e712b821b882106421bb24128e826962124341346213d432b6631228316842129432be83169421389210342106921b3421beb710002169e313db81692417db316463111871b763106832774313434169661bbc31774416443133c31b7731,
  0xb1441bb7210642112441b7e3112441bc6316682134621be731b663112441684211244112441b643166921068210342138821b342112441000213e43112441b4431124412b4317473112441b7631124416443112441b8631b74311244112441,
  0x74312b8217d43268e322443177721346213d742b6631bc431684210773133461296613892173c31646310342124732b34212244100021744313434162b61229422b83264431732412beb1b763166d7200241747316283129761,
  0xb144177421be431668217db41346217cb412443102433684212966164631b76416942122b41068217c4320342168821b3421b62b10002168e3164431b7441b4431b2b41744317cb3173241b7761b7631331430024129761,
  0x2b82133461bc7713462133d62074317cb41774213c4312443122831389213d6b13d83234341be742034217c432b3421b7461000212473224341b9441be732bb461068322286138832732412289274431b7761,
  0x74721bb7213462129661b6631b8b21684217cb41074313db4138921b6431244310682177421388210342162b61b3421b62b100021b7461077313e43129641b4431243412b43106631b33437324129761,
  0x3462111461b6631114616842174721b7e317cb41389216942166921114611146111461069210342168921b34211146100021772411146169e31114610663107731114617db311146124341,
  0xb1441bb721242b1684213d7716443133e9238921bbb21b6431b28617472162b6138821bbe3103421b7641b342122b41000212964106631b28313e431b7461b4431b2b412b431b3c31,
  0xb77216842124731241417168238921beb61b7e3122831bb241bc431b94613d6b1282410342107431b342106631000212443173c31bb461068322864138832b746129761,
  0x68421bb721b772169e7174421666b169421b64312283106821bb2413882106921228720342169821b3421be73100021bb69222b4111281244313e43169241b4431,
  0xb88217c43138921b7721bc63124731be83222831744213c4310663173cb124141034213d771b3421be8310002122861bb46107431b3343b8141bc731,
  0x174211742117421174211742117421174211742117421174211742117421174210342117421b342117421000211643116431164311643116431,
  0x3d8317ddb169421066317c431b9142b77217493224731069217cb41bb2410342169921b34212286100021742417d7311118134431,
  0x7721bb7213d831b6431bc631068217c43138821b7721796413c431796410342179641b3421796410002177c313443179641,
  0x61741b283279872077213ec3122831b94617c43166141b7721b7e3103421bb241b3421b62b1000217d43229761,
  0xb4141bb721b28610682129641388217c2b1077217db4168821be2b1034217cb41b3421b62b10002129761,
  0x77d311614116141bc631228313ec313d8311614116141689210342117721b34211772100021,
  0x79721b742179721797217972179721797217972179721797210342179721b342179721,
  0x3816164141bb8212283106921344313ec3138161381610342138161b3421,
  0xb4141bb721b3c71b74213d741741416882106431228720342129761,
  0x34431b8161228313cb410643166d71779213ec3103421,
  0x1141bb721244217c83177921b74216892169821,
  0x742177921bc631b82b22442129761,
  0xb1141bb721bbb210742129761,
  0x228317c93221861,
  0xbb821bb721,
]

private def depthFiveReplayRows26 : Array ℕ := #[
  0x10000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0xbe341b7e31b7761b777169632007723eeb13e8323cb41bc4312218273c313eb613eb717d742118726662166421646216442106621064216842100021b6631b4631b7631b773124741244712444169432692433e83322842bb661b6b61bb761bb771749726283128341b84316617224281779322b66162b612b761,
  0x38241be631b7e31be7313824138241382413824138241666213824166421382416462138241644213824106621382410642166821684210682100021b6431b4631b4431b7631b7431b773138341383413834138341383413834138341383413834138341383412843138341b873138341383413834138341,
  0xbb24166621b7e310003366421b86323eeb164621779723d762644213244100772066213eb712bc210642169621bb6826842134421069210002103241b463169e317db31b76311284166661b77310244166641b6b612477166461bb76124741664412b661244716466162b6124441646412b761,
  0xb4441be63164621b7e3114641be7316442114641b7441146410662114641146411464106421146416682114641344211464106821688210002114641b463168e31b44317cb31b763114641b743114641b773114641024411464114641bb44162831146411464114641b84311464114641,
  0x3244164421b882174731000331683206621b74617743173cb134241064212bc2177731b86613442168421b777166921b8671689210002112181b4631b8761bb6610024161342b7631b8771b6b61128412b661b773122381bbc310244133441666313e83328431247712b761,
  0xb4441be631bb24106621b7e3123441b7641be73122182064213eb61696216682134421beb726842138821694210682106921698210002111281b46311618169e31b44317db3117692b76311428166631b74311284122381b773169eb1664312964102441beb732b761,
  0x77317d432bb24134241b7e31692420642174431168322bc2134421774417c4326842174731b663173c3117c2177471699210002177431b463166631b777177741b18710024177731b76316643132b8162b61223811284162831b7731646317c43329761,
  0x34241be6317c2b1be43106421b7e3122b412218234421be73173cb13eb4168421beb613882173eb106821b286168821b7eb100021beb71b4631b283166431b2b41b4431bbeb177431b3c31b763177c326463122381b743168eb1b86317cbb1b7731,
  0x7644106421bc762bb2416962134421bb8210773166631764716842116832b66316942117c21bb66106921664317474100021b6281b4631692413187269e3174731646317db31002413c433b7631b777169661bb761774316443177441,
  0xb1441b8821bb63234421668212bc21b7e312434122b4168421b764166431388216692106821b7461b6431689213eb7100021b7441744316be81b6b6116181b2b41b443121441bb461002412964164431223816283114281bbc31,
  0x34421b8661bc4322bc21664317cb4177721684213c742b66312434117c213c431224410773164631b7461764410002133461b4631b6b6162b61b87613db817443164431b7761746710024134341b763121441b8631,
  0x66821be6317742111441be431bb24168421bbb21b663111441694211144106821be731777216882169821114410002111441b4631114416443168e3169e3111441b4431114417db317cb317443111441b7631,
  0x2bc211424114241142416842114241b6631b7e31774211424114241bc43114241142411424114241142410002114241b46311424107731142411424114241142411424114241142411424106631,
  0xb144174721b28326842177c31b6631bb24117c2138821b86710682107431b643164431b764177421beb7200021b6281b46313db71bc7312964161441bb46107731b443106631b744129761,
  0xbcc31684213e831b663177db117c216942166921644312443177932069213434168921bbc726144100021be831b4631121813db7177241b74610663124341141811187129761,
  0x68421be631b8b2166d42bb821be43138821bb24106821b7e31b643129432747213d6b122b41be6b100021be731b4631b7eb106631b283168e31beb7173c31b2b41b4431,
  0x744217c43117c21343413db613e831bc631bb2417cb41b7e3100033bc771b6b613c431244310002106631b463107431b817266d323db71b9441bc73129761,
  0xb4141b772168e32694213882174421068213e831b643106921b7e31b6b616982106631296410002122b4124431b7641be731bb461074313db7169e31,
  0x1683179661b7721796617c4312414179661796613e83174421b7e3128241bc431797610002179761b46312864179761244317976129761,
  0xb4141be63138821bb641b7721b2861b6431716823db416882168921b7e31be7713d6b100021b6281b463106832be83112281b2831,
  0x7d4317ddb106631168317d741b7721069217c43171461bb241699213e831617410002124141b4631694617db7174241,
  0x388210772106821b2861b64311683129641b7721bb6b27c431bb24128641b7e3100021b6281b4631bb46129761,
  0xb6972bb821bc172b696107721bc631168313d761b772166d237c4317cb4100021661413c43129761,
  0x6821be631b64317ccb1069210793268821be4310772107932b7721bb24100021b7e31b4631,
  0x79721797217972179721797217972179721797217972179721797210002179631,
  0xb7421be6317c831161413c831bc631161411614116141779211614100021,
  0x7d67106921be761779616414179916779217d4310643129761,
  0xb4141bbb21b742168821779213dd72699217c2b1be431,
  0x16961779216693206431bc631be76129761,
  0xb41410643129e7168921b742134431,
  0x77171074213443166d31,
  0x24421be63121861,
  0x21861,
]

private def depthFiveReplayRows27 : Array ℕ := #[
  0x1000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x7cb41b882128b21b7e313ceb16683268e322bc213cb613cb71bc341b7c31b3142666216642164621644210662106421684210002100241128410244124771b6631b4631b7631b7731282b12beb13cb322228132b812974207432bbc3128631287313328168832b7432b68313c7322b66162b612b761,
  0xb44417cb4128b21be631b7e31be73166621b77716642128e316462128732644213882106621b68320642166821684210682100021161810024114281b6631b6431b4631b4431b7631b7431b77313c772244712bc33244416617228631bb44128731613423d7722b661b683162b612b6413cb31,
  0x69e71664217db713338264621286433c432644213cb41bc34106621bc431b7c3106421696213c4316842169421069210002169241b8671b6631b687111841b463169e317db31b7631bc4337d732b7731628b21288228631b8b3262831287312843128341b8631b6831b8431b8731,
  0xb444128b217cb4164421be43177431b746106621b744177731b776106421b774166821b77716842107423068216882100021b2861b6631b6281b6431b2841b463168e31b44317cb31b763161342b743128eb1286312b6612477168eb12873162b61247412b641b68312b761,
  0x28b212bc2166641066213ceb1bb82174731664610642179432794327743166441684217943266921777316892100021b663132471141813c73100241b46317943279432b874112841b76312b661286316444102441b773162b6128731666312477128661b6831,
  0x66213824138241b8b21382413824106421382416962166821bc63138241684213824169421068210692169821000213824173c31b64313824138241b46313834169e31b44317db3138341666313834138341b7431628313834166431383412843138341,
  0x3ce313e83166d32064213ceb123441b7e31bc3413424100033684217cb8277441beb61b7c313442169921000213c63177471beb71b687166631b4631774313c73177741334412863166431b7631777312866177771297422873164631b7731,
  0xb14410642122b41be6317cb4166821bbb2138821b76416842168923be731b746134421bc74268821bbe31000213c2b1b64312966103241b283166431b774168e31282b1b443162b617cb316b94277431b3c311284169942b743129761,
  0x14616962101461014613e83101461bc3416842101461bc63134421b8641bc4310692101461b7c310002101461bc731744310146101461b4631014610146164631014610146174731b874101461b7631014610146164431,
  0x77721668213ce31be631074313882168421028323442128e316692106821b6631be73168921b746100021b643103241b62816463116181b463162b6174431b776100241b4431296413cd336443114281b763129761,
  0xbeb42bcc313ce316643168421344210743177721b7e3129661b66317cb8266d323e6b16463100021b7c3107731be831b68713c631b46312863106832282b16443100241214417443174671b87413c731,
  0xb1441b8b2169e71344217db417d731be431694213c432068217db71069216882169821bc2b100021694323c431b7461692417db3264431b9243b944168e3173c317dcb7b4431b82b1628317cb31,
  0x34421684212966164631bc341b86417cb41b66316b142774213e831074312434117c21000213346164431b7c31b687128631b46313c6310777122441077317c432222810024134341,
  0x684213882174721be6313ce3102832b66310682122b4128e31b7e313114369921b6431000211683277241be7312863166681b4631b74613c631282b1343417cb8106631b4431,
  0x7d8327c431282416942166921111423cb41747210692111142689217d731b9461000217d43211142074313c431b7c31b46317db321114206631bc73169e3129761,
  0xb14413c8317ccb1bbb217c2b10682114692244317cb416882122b41b643177cb1000210003328631b7641bbe313c2b107431b283116181282b13c631b2b41,
  0xbc74174421bc341028327c4313ce312247117c217cb412443134341b7e31000212863128671066313e8313cb71b4631b7c31bb4610743129761,
  0x6942114721147211472114721147217442114721147211472114721147210002114631bc4311463114631146313c431146311463114631,
  0xbb821b772102832bc74117c21614713cd317c431066317cb417442100021b7e317174124431b68713c172b4631bb4613e831,
  0xb4141068213d761b7721b2861066316882168921be4317c4317cb4100021b7c63b7e3122b4174241122812443129761,
  0xbc34117c210793206921b77217d741bc7416992107932282410002128641bc2b1b7e31bc43169461b4631,
  0x17c217c83107721be63129641b6431b77213c8313cd3128e31000217cb417c431b6281b7e3129761,
  0xb8241168316174172942286310772166932b77213cd3100021729427cb41149617c431,
  0x79721797217972179721797217972179721797217972100021796317963179631,
  0x7714128631794616892116831794617792179461000213cd31b7141,
  0x3c721b6431bec31be631779217c831168313db410002128e31,
  0x161413c72116141161411614116141bc63100021,
  0x68821b74217ddb13c721169610643129761,
  0x16961b68120643166d313c721,
  0x742169821b8412b7421,
  0xb681221861,
  0x79421,
]

private def depthFiveReplayRows28 : Array ℕ := #[
  0x100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x7cb4128821b77613e831bb821b7e313387234432bb76273cb16662166421646216442106621064216842100021002413c4310244124771247412447124441b8771b6631b4631b7631b7731b8b7222381b7eb323281bb661b6b6128431bb77132b81661722284161342b8631b87312b761,
  0xb444128821b8b2166621be3416642138821646213c83264421beb6306621b3142064216682168421068210002116181be8311428173c31b62810244168e81b6631b6431b4631b4431b7631b7431b7731bb66123281b6b6162831bb761bbc31bb7712b6616983262b612b641b8431,
  0x28821646217db71be34164421b81423e8310662166d726917606421696213eb6168421694210692100021692411187100241007723244112841b66317db8102441b463169e317db31b76316664124741b773166461244712b661664412444162b6164661288922b761,
  0x64421144617cb41be34106621bbb21be431b7e3106421be7316682114461684213eb41068216882100021bbe31beb41144613c43114461b6631b2841b643114461b463168e31b44317cb31b763114461b743114461b77311446128431144612b641beb31b8631,
  0x662166641be34177771744310642166461b7e313cb4174731684216644166921bc431689210002164661b77711418177731b6631646410724373c31bb661b463164461288322b661b6b61b7631644416283162b61bb761b773166631283412b761,
  0xb44413cc3138821064213ccb1696216682177471b7e31684212294269421068210692169821000211128134241b7741b6631beb7177431b64316444114281b46310683277731b44316663112882b76312974202441b7431664317dbb1b7731,
  0x64213cc31bcc317cb4116661166610773168421b7e3116661b7461bc6313e83169921000211666116661b6631bc731be8313c4316663117661b1841b4631176611766177431664311766117661b763117661176617773128431,
  0x38821be341668210144101441be63168421be43101441b7e31068210144168821be7310002101441b6631014417443101441b6431b28316643101441b4631014417473101441b4431014416463101441b76310144177431,
  0xbe3417d7313cc31168326842164d326663169421be832b7e3106921214417297200021b66316643169241334413eb7111871747417717274431b4631646312883269e3122381118417db316966174731b7631,
  0x38241777213c8316842138241be63138241669210682166431b7e3168921382410002138241be7313824107731b643164631382413c43138241b463138341383413834174431b4431644313834138341,
  0xbb24168421664313cc317db927cb413c3413cb41777210743134421b66310002164631bc431b9461b7461b62813e831764410773103241b4631002416443169243b94716283173c3129761,
  0x68421bb241bbb217c2b177421be63106821bb661344216882169821b7e3100021131421128112281b6431be731bbe31b6b616443113142b4631b2b410773168e3169e312beb1b4431,
  0x296617c43164631bc7713cc31344217cb4124341b6631b867177421000211669262b61074316443122441b6b6103241b74613eb713c431b9441bc731002412238129761,
  0x1424114241bce313442106821be6313c831b6631142416992177c3100021b7e3114241b6431bc431142410743114241be73114241b4631142413e8311424106631,
  0x3442166921bb241b91427c43106921644316892174721becb10002133461b7e31121817d731032416964161441b7eb107431b463106631b746177241,
  0x1442114421144211442114421144211442114421144211442100021144311443114431144311443114431144311443114431144311443114431,
  0x28241b298674421bb24124431bcc313cc317c4317cb4100021b9461b6b6103241b7e3106631bc431b7d723434128641b4631be831,
  0x6821b6631666b106921bb241be631698217442122b4100021b6431066311128134341b7e3169241079323d77177c31b4631,
  0xb77213d761b867116692bb2417cb92614710663100021244317c4317424171741b6281b7e313cb433386129761,
  0xb4141bee31b77216882168921be63129641b6961000213db41be431bb14224431be77133861b7e31bc431,
  0x69217ddb1b9142b772169921bb24117c21000213cc317d9727cb4133861b62817c43124431,
  0xb4141bc76129641077217c831b7721b64310002167681bc631068327cb4122b4171461,
  0x797217972179721797217972179721000217963179631796317963179631,
  0x6882111641698211164177921be63100021bb241b7141116417d431,
  0x68921779217cdb1b7d63661410002166961bb241bc631,
  0xb414116831b6431b94613ccb100021bce3129761,
  0x3db61b91421683166d310002129761,
  0xb742116141161417cc3100021,
  0xb81610643174141,
  0xb414107421,
]

private def depthFiveReplayRows29 : Array ℕ := #[
  0x10000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x7cb41b7461b7761b777166d727d432be3416662166421646216442106621064216842100021002411284102441247712474124471244413c341b684173c316693216943b6631b4631b7631b77316894277d336283128341bb461bb4716228169832613422b66162b612b761,
  0x666213c83166421b746164621b776164421be63106621be731064216682168421068210002116181bc7311428112841b228102441b6281b284128e813c43177932b6631b6431b4631b4431b7631b7431b7731bb64128431b6b41bb441bb7417493262b612b6412b761,
  0x69e71644217db71bcc3106621be34134432064216962177cb2684216942106921000216924111871002413e8311184112841be831beb320244169e81b66312477166661b463169e317db31b76312447166461b7731244416644162b61bbc31228412b761,
  0xb4441066217cb4174431b764106421b746166821be43168421b7761068216882100021b7771bc4310003300241b28613e831b6281b2831b2841b663107243b643161342b463168e31b44317cb31b7631bbb72b743162b61b77312b641b3c312b761,
  0x6664177db10642131872be34166461bbeb268421be74266921664416892100021bc631beb61324416828277431bc731beb713e831b663177731b18413c43164461b463102441b87712974264441b763124771284311438266631b7731,
  0x642169e716962166821be3413c83168421be6316942106821069216982100021be73169241b7761644616134274731b6281b6631b77713e831b64317743174792b46316b94266631b44317773169942b7631b814366431b7431,
  0x74741be43207431be3416842168e3264461747713cb41077316992100021111816444177441bc43174431b7761b66312b66166631774710683274731b7771b463162b61664316283173c317743168832b76312b761,
  0xb4441bbb217c2b1684217cb410743177cb106821b764168821be2b100021b746166631b2861be731b7441b6631b6281bbe31b283174431b2841b1841b77413c4317c43268e3129641b4431bb2b17cb3129761,
  0x2943268421be34176441694216663121441069217c832be83200021b7e31296616924166431b663107731b628100033002413247174741b776164631b4631744313e83169e3112841696617db31,
  0x684217cdb177721bce3166921068217d343be631689213c8310002174172b7e31bc2b1b6631b7461bc431be73164631b64310773168e81b284133381b4631b7761628313134264431b4431,
  0xb866166431be432b3142342417cb41bc43233441bbe32000217c832b867107431022433e6b131471b7461214410683224382002413d742b1841644313c8323c4312beb1b7761,
  0xb14416942129661068217db417742168821698217694300021be431b6631b7641b7e3162b6107431b6281b6431b7461644312964100241b2841b4631b74413164168e31,
  0xbe34164631243416b1427c43116832bcc313cb4100021b66313147177241bc2b1b7e3164431b6281bc4310743102243b74617db72be831b46316283129761,
  0x38241068213824138241747213824169921be63100021382416443138241bc6313c831b7e31b64313824138241772413824107431be731b463138341,
  0xbb24177d3106921be4326892134421b6631000213d7712434112181079326924107932b7e3169641141817d731614410793206631b4631,
  0xb144164431bee313442162b61b6631b2861000217cb417c43116832be43129641b6431b62813c831b7641bc431b283103241bbe31,
  0x34421bb2417168274421b8671beb6100021334617cb41b3c727c431bc631bc771066313d6b1b7e31243410324129761,
  0x69213d7612443169821bec31bb64100021be631bcc317cb4106631b64317c431b6281338617db71b7e313c831,
  0xb66313c341bb2413d76124431000210663161471b94617cb410683271441742417c4310324134341,
  0x68821b7721b286106631296410002122b4124431bc432b64317cb41bc631be4310314129761,
  0x772169921b7721bb2410002171461341417d7413d761244317cb410314129761,
  0x79721797217972179721000217963179631b643179631796317963179631,
  0x29432779212414100021bb241b7141068327e47103141bcc31,
  0xb41417dc31b3c71000213d741b64317c2b1be6317db41,
  0x3c7417dbd30002166d310683203141bec31,
  0xb4141bce7200021b64310314129761,
  0x29432000210314129761,
  0xb41410002129761,
  0x21,
]

private def depthFiveReplayRows30 : Array ℕ := #[
  0x1000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x33c21b7461b7761b777166621664216462164421066210642168421000213ec311284102441bc341b7c3124471244417c432b6281282b1b8641b6871b87413e8312238177142b6631b4631b7631b773174932bb6612bc31bb761bb771613422b66162b612b761,
  0xb444164621b764164421b744106621b77410642166821684210682100021161813ec313eb61bc3413eb71b7c3133cb1b2861b6281b8641bb243244717cb812444122381b6631b6431b4631b4431b7631b7431b7731bb4612b661bb47162b612b6412b761,
  0x69e71066217db71b81420642169621bc4326842169421069210002169241118713ec31bc341bc631bc431b7c31bc73102441b8671b684124771b84413c341b6631b8771286313c4313c63128731284313c731b8143b77317dbb1b877264661,
  0xbbb21144410642114441668211444168421be341068216882100021b7e3114441be731774311444114441144417773114441b283114441be83114441b663114441b643114441b463168e31b44317cb31b763114441b743114441b7731,
  0x74311466133c2114661684210773166921b7461689210002174431b7e3114661bc3413ec3174731b864114661b7c31646417743114661b6631146612863177731b8741b46312bc31287313c6313e831b76311466166631,
  0x668217d7317db4168421bce31694210682106921698210002128e313ce313c831bc341164617443116461bc431b7741b7c3116461b66311646128631b6431164611646177431164613c431b4431284311646166431,
  0x7ddb168421bec3133c2133c72074313cb61699210002132441b74613ce3107731b8641b68923ec31bc7422b661bb66174431b687128631128412238162b612bc3166431b87412873102441344333c631,
  0x684217ccb17c2b17db9206821be34168821b314200021be63128e31be43166631b7e313c8313e6b107731be731b6631b283166431b2841b6431223817443128e33b4631323816463128eb1b4431,
  0xb669269421b814214d42069213cb61b8163000213cb41b683207431bc3413ce3166431bc631b8172b6631bc4312863107731b7c3169e8164631bc73162831b4631b8b722873174431,
  0xb1441669210682177721be34168921014610002177c31be63128e31bc3410146107431b7e31b66313c8316463101461be731b6431b7c31296410773101461b46310146164431,
  0x6643169e9264d23be3417c43133c2100021b8641bb66134241bc3416463121441b6631b7e3107431b74613ec31b68712bc3131471b7c316443100033b463129761,
  0x68211244106921688216982112441000211244112441be63128e3112441be4311244128631b7e311244112441644311244112441be7316283112441b4631,
  0x646311683234241bb661b8641000217cb417c4313eb61bc341b6631b689228631644313ce31b7e3122861b687100241b74610743133861b7c31,
  0xb1441243417c8316992168e32000213ecb17cb413eb616443128e31286311618131471b76413ce31b64312867133cb1002413c831b2841,
  0x7d831689211424114241000217d43114241b663114241286317c4311424114241bc631142413ce31b7e3114241bc43106631,
  0x74421be34162b611669200021b2861b66313db6128631be63128e313db417c431be431b64313d6b106631b283129761,
  0xbe341bc741b828200021b66313147128631bc3417cb41286712286124341066317c43133461b68713ce31,
  0x6982138241382410002138241286317c83138241bce317d43128e3138241b6431bc631382417c431,
  0x34421b66310002128631bc74106631bc34122861614717cb41bcc31be771282b174241,
  0x14721147210002114631146311463114631146311463114631b64311463114631,
  0x7972100021796317963124431796317963179631796317963179631,
  0xb414100021bb241b714122b41bc3416768124431b6431be631,
  0x2122861bb24166d3134141617412983229761,
  0x21164311643116431164311643116431,
  0x31be7613db61bb24124141,
  0xb4141000313db61bc341,
  0xb934200031,
  0xb4141,
]

private def depthFiveReplayRows31 : Array ℕ := #[
  0x100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x7cb41666216642164621644210662106421684210002100241be341b7e3124771247412447124441b1742bc631bc731b628138382b8661b8671b8441b87712bc313eb812beb1b89b228431b4631b76313c43124281bb461bb4713e83162b612b761,
  0x644217cb4106621b746106421668216842106821000211618100241be631b7e31be731024413c8312477134432bc431b6281b2841333812444168e812bc317c432b82b166172b6631b6431b4631b4431b7631b7431b7731bb4412b6412b761,
  0x69e710642169621bec316842169421069210002169241be34177431bb142b7e317773134432beb6102441bb692beb712477166d32068322bc317db816666124471b66316664124441b463169e317db31b76316644169eb1b7731,
  0xb4441668217cb4168421b7641068216882100021b744174431b7761be631be43174731b7771be731b286177431b6281b2831b28417773161342b84416b942b66312b661b64317c4322843168e31b44317cb313c4312b761,
  0x7cdb1684217cb4166921be4326892100021b7461077313cb41b314200241b776174431681423e6b112841b7771bc4312bc312be81024412b66177431b8471628313c34162b61b46317c43228341247412b761,
  0x6842169e7169421068210692169821000211128169241b746177471be6310773161342b7e31b776177741be731744313c83132441b7771b66313c43274731b643166631bc633b4631b863377431b4431,
  0x7ddb17c431747417cb41699210002111181be3410743174771b746164441002417c832b7e3107731bc631b77616663112841b66313db4374431bc731b77716643102441b46312843174731,
  0xb4441068217c2b168821bee310002177cb177c31b7641324416943207431b7461be431b3d72b7e31b7441b6841b283166431b28413c831bbe31b643129641b8471000337443129761,
  0x79320692107932666310002176441be3416924129661becb17d731be832664310743174471b7e3107932b6631079321184107932646310773174741079322beb1b4631,
  0xb14417c8316892177db1000217cb41664313db823d87316181bcc31be631b86713eb4100241b7461074317d973bb64114281b7441b6431b18413c831be831b7761,
  0x77421296617dd3200021b3142be341694327c4313cb41beb61646310777162b6106832b66313e6b1b7e317c83207431bc43162831644317464129761,
  0x68821698213d771000217db417d4317cb4177241b28617c43162b61be631b7641b6631be43177c312964164431b7461b6431b28410743129761,
  0x747217d93200021bce32be3413d7717cb4134241b8671bc4327c431b66316443177241be6b1bc63133861b7e3121441b746129761,
  0x699217ddb10002169432342417c831b28617cb4164431bce31b6631be6317c431b6281b76416668100241b64316283177c31,
  0x342410002162b6164431121817ce726924177d317d4310683214181bcc31224417c43133181314710024129761,
  0xb1441000217ccb17cc31b2861b86717d932b66312964133861bc432be631b628161441beb72b6431b2831,
  0x2111872be34116832b2b42b6631243413cb41bec31b946131471066313c3412864129761,
  0x217dd72be3417dc31b66313d7617d8317dd32066317c83174241be6317d431b6431,
  0x31be341b6631beb610663131471bcc323d7613d872714413346129761,
  0xb144100031796317963179631796317963179631796317963179631,
  0xb7141000317e47166d317dd3169241be943341827d831,
  0xb4141382410003138241382413824166d3138241,
  0xbb2410638200031b7141244313c341,
  0xb4141bb24122b410003129761,
  0x7e283bb24134141,
  0xb414129761,
]

private def depthFiveReplayRows32 : Array ℕ := #[
  0x10000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x646216442106621064216842100021002411284102441bcc312474124471be341b7e31749323eb613eb71b7eb1b6281bc4313328122381b6841b8471be83166d7262831283411184200772b6631b4631b7631b77312b6613c3412b761,
  0xb44410642166821684210682100021b7741774311428177731beb7202441be341be631b7e31be731beb61b2861beb71bc63106832bc7313c831b844114382b8771328b228431bbb72b6631b6431b4631b4431b7631b7431b7731,
  0x7d73168421694210692100021692411187174431079721184174731be3410797277431b7e3123e81777313eb71344322474122381bb842244716666164d322444166641b66310797266461b463169e317db31b7631,
  0x684217c2b1068216882100021bee31b746168e3207731be2b13cb41be34174431be631be431b7e3174731be731b2831b284177431beb3232381bbe3177731bb661b6631bb2b1b6431b6b61b463168e31b4431,
  0x669217c43168921000211218166172074316644100241bc432be34107731646611284117692b7e317443164641bc631223812b66174731b8441bc731b663162b61774316444124741b46312b761,
  0x6821069216982100021112816924177c317d7313eeb107431be341bcc31b7441be6310793207731b7e3177741b7741be731bb6617443107932b66310793266631b64317473107932b4631,
  0x7ddb16992100021747417c4313c87361342b7d72344320024164441074313eb612b66177172b6281b7e31666310773132441bc431b66317db32024416643174431338612b761,
  0x688211666100021166617cb41166617c43116661b7641be3416663117661b7461be63107431be431b7441b283166431b2841b6631be7310773117661b64311766128431,
  0xb81420002166631344327d431bcc32744417c431be341798720024166431bb6617d731b628162b6107431b7e31b6631128416463133861b7761bb24374741,
  0xb14410002168142314417c831664311618114181be3417c431bce310024133381be63177c316463114281b6631b7e3107431b7441bc431b6431be731,
  0x217724121441b81637d9327cb4134182be34164d86646317c43100241bcc313328114d42b6631b7461bc631b7e31314616443107431,
  0x217dcb17dc317cc3164631bb6617c831be3417d43177cb13eb617cc327c431be631b6631b7d7264431b6b6177c31b7e31b6431,
  0x3172471bb661698636693262b61be3413d7713cb41bec31bc2b164431b66317c43107741b6b6162831b7eb129761,
  0xb144100031b31427dd3122942b2861be341644317c8313424129641b6631b6281be631b76417c4313e6b1bc631,
  0x62b610003164431692417cd31342417d8317cb413eb61b663177d317d43169641002413d77129761,
  0x1424114241000311424114241142417cc3114241b6631142417c83114241bce31be63106631,
  0x31432434100031b8671be341b8b63b66313db617cb41b6b6106631bc43229761,
  0xb1441714412964100031be341b66317dc3106631b69617d831be77174241,
  0x38661386613866100031796317963179631796317963179631,
  0xb144179641b6341be341000317964166d31796417cd31,
  0xb63417ddb169241b6961000313db6133461,
  0xb4141b7141be341314713338100031,
  0xb6961be341b714129761,
  0xb4141be34169241,
  0xbe341,
]

private def depthFiveReplayRows33 : Array ℕ := #[
  0x1000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x64216842100021774317773102441247712474124471244413cb613cb7114692282b1be341b7e31beb61beb71068323ce31bc341b7c31b68712863128731bb872bb74234432031432284100033b6631b4631b7631b7731,
  0x684210682100021b746107731b776174431b77717473177d727743128e3177731282b1be341be631b7e31be731b284177d323ce3168942286317cb812873134432be83161342622813c831b6631b6431b4631b4431,
  0x692100021692417d731074313ceb11184107731079323cb6174431bc2b13cb717473107932079327743107932b86417773128631bc431628312873128431283410793207932b6631079323c432b4631,
  0x68821000217cb417c431b764177c31b746107431b744112841b776107731b7741be341b286174431be431b2831b284128631344323ce312b6617743179872b874162b61b66312b641b64312b761,
  0x216646177d31777417c4310024166441b74613cb61074311284164661be341beb6107731024416464128631bc34174431247713ce3128731b7c3174731b663164441bb7422b761,
  0x217dc317d8317c8317d431164417c431164411644177c317d73128e31074311644116441be63128631164410773116441bc631be731bc431164417443116441bc731b6431,
  0x317dd31644617cb41747413ceb1002417c431be43264441b7461be341b8641bcc3107431be6b166631bc341b7e31b68710244107731b663166431b7c312b761,
  0xb4441000317c2b17cc317cb417c83177cb100241b76417c431b286128e31b746128631b6281be631b283166431b2841b7e3129641b66313c2b1be731b7741,
  0x146920003168282b86617d8313ceb13cb617d4317dc32b86416643128631b867132441b7c63b68417d73162831b68710743128731b1841bc431,
  0xb1441296610003116181664317cb413cb617c83177d31282b12863128e317c4311428164631be631bc34177c31b663128e812873129761,
  0x1461014610003101461014617cb41b86410146164631be3410146101461014617c43101461bc341b6631014610146164431,
  0xb14416924169e71000317db417dc317cc3128631282b17c8317db717d431b7641bce31b8172644312814211841be431,
  0x729422866172471000313cb61286317cb41beb61be3410024164431b628172942b6631bc341077417c431,
  0xb144162b61b86411618100031b6832644317cb41be341bcc32002417c831b66313db41bc341be631,
  0x692416434169e713cb6100031b8671282b17cd313cb417d831b6631696416283177d31,
  0xb1441bc741b2861742412964100031282b1342417cb41b6631b628128e31bee31,
  0x3cd72b2b42bc74134241beb6100031be341b66317cb410663129761,
  0x342413866138661bb641bc7413866100031796317963179631,
  0x3c7613cb6166b4124341b6341be3410003171441,
  0xb14413cb61b3c71b63413d741be34129761,
  0x7d341b63417d38269e71be341,
  0x141001410014100141,
  0x79461b7141,
  0xb4141,
]

private def depthFiveReplayRows34 : Array ℕ := #[
  0x100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x317c4310743107731744317473177431777313eeb177d722b69273cb1669323c742699e317692be341b7e316689268942b8661b867128431bc731bb31666943622816617269932613422b661bb661b6631,
  0xb4441000317c8317c43177c3107431b77410773168e32744313338174731bce31774311769277731be341be631b7e31be73128e816283168e81bc431688322beb17cb322b661be797bb6612b641b6631,
  0x7d341000317d8317d4317c4313dbc37d731074313eeb1becb107731332811769274431bcc31be3417473162882b7e31774316134266661777312b661666413edb3bb661be83129e83b6631,
  0xb44417c2b1000317cc317c831169437c431bce3277c316814207431bceb1b7741b286107731be341b2831be63174431b7e312b661be731284313dd73bb6613cb8177431bb641b6631,
  0x6646177db1000317cd317774177d31b86927c4313eeb1777713cb41bec310743169863be341646412b6610773162831b7e3164461bb66174431bc4313dd7364441b6631,
  0xb44417d3417db41000317dc317d8317c8317d431176927c431be4326446177c317d731be34107431bee73be631b774177741b7e31077312b641666312beb1b6631,
  0x7ddb164461111c1000317dd317474117692b8661644412b6617c43123e8174771be341b867166631bb661074317717277441b7e312843166431b6631,
  0x644417ccb17c2b1118b200031176927cc3116d4266631b28613cb41beb617c431be341bce31b283166431be63129641be43107431b7e31b6631,
  0x66617d341296611669200031134d6b28927d83174441664317d431bb661be3417c431be83264d42bb31674471646317d731b6631,
  0xb1441b86611669266341774d30003168e327cd31b2281bb6617c83177d31be34164631296417c4317cc32be63168832b6631,
  0x7cd720669269863772413d77100031bb661646313eeb13cb416b942be3417d8726283107771bb8427c431b6631,
  0xb14417dcb17d3417c2b17db41b286100031be2b17dc317cc317d831be3417c831bee3164431bd42bb6631,
  0x29692bb6613dd7221441bbc61bc77100031b86713eeb164431be3413d771666d373cb1b6631,
  0xb14413d76133381b28613dd72643412964100031bbb637dd31be3416283166681b6631,
  0x64341141817d3413d7617d771bbe81be4170003133441be3417cd31b6631,
  0xb1441b286129641be3c374241beb61bb6413dd7200031be341b6631,
  0x142411424114241142411424114241142411424100031,
  0xb1441614413d7417d341777c1342417db41b6341,
  0xb8671342417114268116bc172b6341,
  0xb1441be74124341b3c71b6341,
  0x714617ddb1b6341,
  0xb1441b6341,
]

private def depthFiveReplayRows35 : Array ℕ := #[
  0x10000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x34412474100341000317c4310743107731744317473177431777313cb41bec310683229742b62812328132281be3416283128341b6841b84713cc31bc4316983233861338712b661338412b761,
  0xb44417cb4100341b7461000317c8317c43177c3107431b228107731bceb174431bc43274731b6281774313eb4177731be63128431be731b844161342bc6312b661bc731388312b6412b761,
  0x118410034111c617d341000317d8317d4317c431681427d73107431068323834207731beb612328174431be3417983274731b7e312b66177431666413cc3177731664612b761,
  0xb4441003417cb4112841b7641000317cc317c831b74417c431b776177c31b774107431b7771b2831b2841077312b661be631be4317443162b61be7312b641bc4312b761,
  0x341144617cb411446166441000317cd311446177d31024417c4311446114461144616464107431be34114461144612843107731b7e3114461bc63164441,
  0x24169e717db417cb417d3417db71000317dc317d8317c8317d4312b6617c431b62813386177c317d73162b6107431be6312b641b77716663138831,
  0x24116461164617cb411646116461000317dd3116461164613cb4116461164617c43166631be341b68411646116461164610743166431,
  0xb4441002417c2b1161c17cb41b866177cb100031b76417cc31bec327c831b746122861b283166431b7441024413443228431b7761,
  0x29661002417d972332817d3416b842338610003166431744417d83122861232817d431be341338717c43164631bcc31,
  0x14410144100241014410144101441014410144100031014417cd3101441646317c83177d310144101441bce31,
  0x7cb9233861002416b842077417cb41634617cc7200031b8671b62812328131441be341bc43229761,
  0xb14416346162b61002417db417d3417cb413144129641000313d7717dc317cc316443129761,
  0x3d76131441243820024172471228617cb4132281643410003123281b6841be341,
  0xb14411244112441124410024112441124411244112441124410003112441,
  0x742417cdb12286113142002417d341338717cb413286121441,
  0xb1441386613866138661386610024138661334417cb41,
  0x33c7122441b867133871b28820024129761,
  0xb1441021c26144169e713d74129761,
  0x66b41228922864129761,
  0xb1441bc76129761,
  0x24341,
]

private def depthFiveReplayRows36 : Array ℕ := #[
  0x1000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x2444134641346610344112c4100341000317c431074310773174431747317743177731b62817983228631287313eb713c172be341b7e31b87413438133841bc341b7c3162b612b761,
  0xb444103441b764124741b744100341b7741000317c8317c43177c310743128e3107731b628174431be6b1747313e6b177431be341be63138831be7313c2b1bc3412b641b7c31,
  0x69e710244111c412b6920034111c617d341000317d8317d4317c4313cb417d73107431bc4326283107731284312834174431b6871b844174731b8741bc34177431,
  0xb44417c2b17cb4177cb100341bb142b7461be2b1000317cc317c831b28617c431b6281b2831bee31074313eb4133871be34107731be631be431b7e3174431,
  0x7cdb1128417cb410034117692141c102441b7461000317cd312863177d312b6617c431b8641287312474162b6107431bcc31bb661244712b761,
  0xb4441118417db41003411466114661b76417d34114661000317dc317d8317c8317d431146617c4311466128431388317d7311466107431,
  0x7447117692003417cb41128412b66164441747413cb61000317dd310244162b616663102831bb6617c431be341247712b761,
  0xb444116641003411664116641166411664116641166411664100031166417cc31b2831664311764138831be3417c431,
  0x1766100341176611766111841176611766166341b86411766100031176611766102831b68411766128431,
  0xb4441003416b84277db1142817cb413ceb1b8641bb66112841b76410003128e310283138831b2841,
  0x3416914262b612866122281b86413cb61338713d771b628112841000310283129761,
  0x241014610146101461b86410146129641014617d341014613cb410146100031,
  0x2413cd72b86413c771338713cb613144164341328612867129761,
  0xb1441002412964164341b31423d761beb617cb411428129761,
  0xbc7410024138661386612144138661386617cb41,
  0xb1441b3c7100241232c13cb61bb64172441,
  0x3c76122c6100241bc74129761,
  0x14241142411424100241,
  0x77c6129761,
  0xb1441,
]

private def depthFiveReplayRows37 : Array ℕ := #[
  0x100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x7cb41b7461344413446134641346610344112c4100341000317c431074310773174431747317743177731338713438133841bcc31b8441be341b7e312b66162b612b761,
  0xb44417cb41b7641b746103441b7761b7741b777100341bc2b1000317c8317c43177c310743166172077313883174431bce31747312b66177431be63177731be731,
  0x69e71034417db71681422474111c416b8420034111c617d341000317d8317d4317c431338717d731074312b661666610773133841be341744312b761,
  0xb4441024417cb4112c41b764124771b746100341b744124741b7761000317cc31b2831b284128431bc43277c3162b61074312b641be3412b761,
  0x7cdb112c4166441024416b84232281003417774124771bbc612b661000317cd312474177d3162b617c431b68412447169932be341,
  0xb444169e71646417cb41338617db71003412b66164461b74617d341b628100031388317d8317c8317d4313eb417c4312b761,
  0x7ddb1128416b8427cb412814200341b8661338820244121842b7461111c1000317dd312843124771bc432b7761,
  0xb444122c717c2b1744417cb4100341b286133871b7641161c1b6281024412b64100031b28417cc31b7441,
  0x3834211841077713e7710034162b616634111c6138342beb617d3417444138342000312b761,
  0xb4441142817968362b61003417cb41128413d77129641b6281b7641b81723286129761,
  0x62b61692433387100341634617cb41077411284132861218423cb4129761,
  0xb1441724713d7610034129641118417cb4169661b62811284129761,
  0x22c613286100341be8723d76123e8164341b628129761,
  0xb14413866100341386613866138661314417cb41,
  0x31441003417244122c6177db129761,
  0xb144100341b3c71b86713d741,
  0x341b314229761,
  0x241bb641,
]

private def depthFiveReplayRows38 : Array ℕ := #[
  0x10000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x7cb41b7461b7761b777132281344413446134641346610344112c4100341000317c431074310773174431747317743177731b6841b84712b66162b61be341,
  0xb444124441b764134641b744134661b774103441b3c7212c41142c100341b6281000317c8317c43177c31074313eb61077313eb71744312b64174731,
  0x69e71247417db71228420344122381338612444111c41338710034111c617d341000317d8317d4317c431666617d73107431bec312b761,
  0xb44417c2b10344177cb1b7641223816664121842b7441b286100341b6281b7741b2841000317cc317c8313eb617c4313e6b177c31,
  0x2441664417cb417747112c412477164661b746177741003412474164641b776162b61000317cd313384177d312b761,
  0xb4441646417db41024412238111c41b7641644610338100341b628177441b74417d3412b641000317dc317d831,
  0x7ddb112c41744717cb416444102441223c1bc2b10034174741b74613cb4124771622812834100031,
  0xb44417ccb13e7712238174441b286162b612184200341b62812b641b428166341b28412b761,
  0x33871128412238162b617cb4106641bbc610034132861bb66102441021c274441,
  0xb4441077412238112841033817cb412964100341b628163461b76413cb41,
  0xbc1723d76122c6163461128417cb410034107741b867129761,
  0xb1441b2861296417c2b17db41be2b100341beb6129761,
  0x3866138661386613866138661003417cb41,
  0xb1441634413d741bbc61bbe7200341,
  0x332c17cdb13187172441,
  0x214417966179661,
  0x29761,
]

private def depthFiveReplayRows39 : Array ℕ := #[
  0x1000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x7cb41b7461b7761b777121842143823386133871344413384134641346610344112c4100341000317c431074310773174431747317743177731,
  0xb44417cb4134441b7461b7441b776134641b777134661021c203441b6281b28413c6b100341161c1000317c8317c43177c31074312b761,
  0x69e71346417db717294224441079423ceb10344169842079423384111c413cb4100341b86617d341000317d8317d4317c431,
  0xb4441346617cb4124741b764103441b746124471b744112c412b66124441b77410034162b61b86412b641000317cc31,
  0x66441338710344122c7177471646612b661247412897277741646413384100341b864177771644612b761,
  0x2441146411464114641146411464114641146411464114641146411464100341146411464114641,
  0x3e77122c61024416444112c413438162b6128972328613cb61b864100341338412b761,
  0xb4441033817c2b112c417cb410244177cb1bbc61b7641b8641b428100341b2841,
  0x38212c413cd72b83420664128661bc2b1024413cb610284200341,
  0xb44413d7610774177db1296417cb41b8641b62816346129761,
  0x2288212841634613d761b86417cb41b628129761,
  0xb144111c4138661b86417db41386617cb41,
  0x1461b8641014610146163441,
  0xb14417ddb121c6129761,
  0x3c761bc741,
  0xb1441,
]

private def depthFiveReplayRows40 : Array ℕ := #[
  0x100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x7cb41b7461b7761b77713384129872b816314d4202842b7d63b6281344413446134641346610344112c4100341000317c43107431,
  0xb44417cb41b7641b7461b744134441b7741344613ecb134641b6281b2841222c103441beb6112c41beb71003412b64100031,
  0x22c61244417db7122c7134641338417d972346616134222861034412b6612287112c4111c4166661003412b761,
  0xb44417c2b17cb4177cb166641be2b133841b286103441b6281b7761b284166441b3c722b641beb4100341,
  0x77441343817cb4122c61247410344133841b7461328616464177741228713cb413287124441,
  0xb4441747417db41034417979264461b764133841b6281247412b64164441b744177441,
  0x344132861644417cb4162b61b866122c61338413287106661b746174741,
  0xb44411646102441164617cb41164617444116461b76411646106641,
  0x3e76169e7123e81066410244107771b628111c4133841,
  0xb4441176612964107741176617cb411766102441,
  0x3866112c413866138661386617cb41,
  0xb1441bb6613d7417c2b17db41,
  0xbce721284129761,
  0xb144172441,
]

private def depthFiveReplayRows41 : Array ℕ := #[
  0x10000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x7cb41b7461b7761b777138142bbe81bc2b138142233c1b628138142bbc61bbc713cb413444134461346413466103441,
  0xb44417cb41b7641b7461b7441b7761b7741b777134441b6281b284161342346412b66134661beb41034412b761,
  0x33841344417db717ec433446122c616134234641328612b661346613287162b6103441666612b761,
  0xb4441338417cb4134641b764124441b746166461b744132871b2841034412b6413cb412b761,
  0x7cdb1774417cb4134661229430284224471b746103441b86617cc7224441b7761,
  0xb44413e771747417cb416446162b6103441b62812b641b7461644412b761,
  0x7ddb16444133841034413e77174471b62817d792066612b761,
  0xb444103441b2861338412b641242c1b628174441b7641,
  0x669820244106641338417cb41622812b761,
  0xb4441386613866138661024417cb41,
  0x6461638820328129761,
  0xb14410328129761,
  0x29761,
]

private def depthFiveReplayRows42 : Array ℕ := #[
  0x1000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x7cb41b7461b7761b77713dd7222c41242c122c6132861328710328134281328413cb612b66162b612b761,
  0xb44417cb41b7641b7461b744122c41b7741b2861b6281b2841779923444111c92328412b64134641,
  0x69e717cb417db710284234441bc2b13c34234461bc1432899234641b8b723cb6132841,
  0xb44417c2b12444177cb1b7641b286134641b6281b7441b2841664417cc72b7741,
  0x2b661346417744122c410328162b61346616464124441342812b761,
  0xb4441144617db41247411446114461b7641144611446103441,
  0x644411466122c417cb4114661146610344124741,
  0xb4441b28612b641149b203441b62812b761,
  0x286610344138661386617cb41,
  0xb4441024413d74123861,
  0x22c4129761,
  0x1441,
]

private def depthFiveReplayRows43 : Array ℕ := #[
  0x100001000010000100001000010000100001000010000100001000010000100001000010000100001,
  0x7cb41b7461b7761b777134281328417ec4322841289422884222c41242c12b66162b612b761,
  0xb44417cb41b7641b7461b7441b7761b7741b7771b28412b66122c4162b612b6412b761,
  0x69e717cb4123c6134281b74612b661328413444162b6122c4134461bbc41,
  0xb4441344417cb4177771b764134461b746132841b744166441b7761,
  0x24471646617cb41774413464124441646413284122c41,
  0xb444162b617db417cb412b6413e771b76412b761,
  0x744413e761346617cb41247412b761,
  0xb44413866138661386617cb41,
  0x664169e7123861,
  0xb444123861,
]

private def depthFiveReplayRows44 : Array ℕ := #[
  0x10000100001000010000100001000010000100001000010000100001000010000100001,
  0x7cb4123c41b7761b777123c6123c71b628166172332c1613422b661bbc412b761,
  0xb44417cb41b7641b7461b7441b7761b7741b28413c38162b612b6412b761,
  0x23c417cb417db712b661b74612284162b61b7761771722b761,
  0xb44417c2b17cb41b286134441b62812b641b284166441,
  0x3284162b61244413e77177441646412b761,
  0xb4441328412b64134641b628174741,
  0x3866174441386617cb41,
  0xb44411644116441,
  0x7741,
]

private def depthFiveReplayRows45 : Array ℕ := #[
  0x1000010000100001000010000100001000010000100001000010000100001,
  0x7cb41b7461b7761b77713cd72b6281bb2433ceb123c4162b612b761,
  0xb44417cb41b7641b7461b74412b661b774162b612b6412b761,
  0x69e717cb417db71bc2b1b746113c823888223c41,
  0xb4441777417cb4166461b764177771b2841,
  0x34441242817cb412284164641,
  0x14441144411444114441,
  0x33c6134641,
  0xb4441,
]

private def depthFiveReplayRows46 : Array ℕ := #[
  0x100001000010000100001000010000100001000010000100001,
  0x7cb41b7461b7761b7771b6281613422b66162b612b761,
  0xb444122841b7641b7461b7441b28412b6412b761,
  0x3e7717cb4162b61b6281b74612b761,
  0xb4441b28612b641b6281b7641,
  0x38661386617cb41,
  0xb444123861,
]

private def depthFiveReplayRows47 : Array ℕ := #[
  0x10000100001000010000100001000010000100001,
  0x7cb41b7461b7761b77712b66162b612b761,
  0xb44417cb41b7641b7461b7441b7761,
  0x62b617cb413e7712b761,
  0xb444133c417cb41,
  0x23861,
]

private def depthFiveReplayRows48 : Array ℕ := #[
  0x1000010000100001000010000100001,
  0x7cb41b74612b66133c412b761,
  0xb44417cb41b7641b2841,
  0x386617cb41,
  0xb4441,
]

private def depthFiveReplayRows49 : Array ℕ := #[
  0x100001000010000100001,
  0x7cb41b7461b7761,
  0xb44417cb41,
]

private def depthFiveReplayRows50 : Array ℕ := #[
  0x10000100001,
  0x7cb41,
]

private def depthFiveReplayRows51 : Array ℕ := #[
  0x1,
]

end OMA.S_oeis_a383586
namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked1 :
    boundaryReplayPackedFirst 204 1 depthFiveReplayRows1 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked2 :
    boundaryReplayPackedFirst 204 2 depthFiveReplayRows2 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked3 :
    boundaryReplayPackedFirst 204 3 depthFiveReplayRows3 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked4 :
    boundaryReplayPackedFirst 204 4 depthFiveReplayRows4 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked5 :
    boundaryReplayPackedFirst 204 5 depthFiveReplayRows5 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked6 :
    boundaryReplayPackedFirst 204 6 depthFiveReplayRows6 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked7 :
    boundaryReplayPackedFirst 204 7 depthFiveReplayRows7 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked8 :
    boundaryReplayPackedFirst 204 8 depthFiveReplayRows8 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked9 :
    boundaryReplayPackedFirst 204 9 depthFiveReplayRows9 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked10 :
    boundaryReplayPackedFirst 204 10 depthFiveReplayRows10 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked11 :
    boundaryReplayPackedFirst 204 11 depthFiveReplayRows11 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked12 :
    boundaryReplayPackedFirst 204 12 depthFiveReplayRows12 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked13 :
    boundaryReplayPackedFirst 204 13 depthFiveReplayRows13 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked14 :
    boundaryReplayPackedFirst 204 14 depthFiveReplayRows14 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked15 :
    boundaryReplayPackedFirst 204 15 depthFiveReplayRows15 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked16 :
    boundaryReplayPackedFirst 204 16 depthFiveReplayRows16 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked17 :
    boundaryReplayPackedFirst 204 17 depthFiveReplayRows17 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked18 :
    boundaryReplayPackedFirst 204 18 depthFiveReplayRows18 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked19 :
    boundaryReplayPackedFirst 204 19 depthFiveReplayRows19 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked20 :
    boundaryReplayPackedFirst 204 20 depthFiveReplayRows20 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked21 :
    boundaryReplayPackedFirst 204 21 depthFiveReplayRows21 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked22 :
    boundaryReplayPackedFirst 204 22 depthFiveReplayRows22 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked23 :
    boundaryReplayPackedFirst 204 23 depthFiveReplayRows23 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked24 :
    boundaryReplayPackedFirst 204 24 depthFiveReplayRows24 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked25 :
    boundaryReplayPackedFirst 204 25 depthFiveReplayRows25 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked26 :
    boundaryReplayPackedFirst 204 26 depthFiveReplayRows26 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked27 :
    boundaryReplayPackedFirst 204 27 depthFiveReplayRows27 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked28 :
    boundaryReplayPackedFirst 204 28 depthFiveReplayRows28 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked29 :
    boundaryReplayPackedFirst 204 29 depthFiveReplayRows29 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked30 :
    boundaryReplayPackedFirst 204 30 depthFiveReplayRows30 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked31 :
    boundaryReplayPackedFirst 204 31 depthFiveReplayRows31 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked32 :
    boundaryReplayPackedFirst 204 32 depthFiveReplayRows32 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked33 :
    boundaryReplayPackedFirst 204 33 depthFiveReplayRows33 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked34 :
    boundaryReplayPackedFirst 204 34 depthFiveReplayRows34 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked35 :
    boundaryReplayPackedFirst 204 35 depthFiveReplayRows35 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked36 :
    boundaryReplayPackedFirst 204 36 depthFiveReplayRows36 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked37 :
    boundaryReplayPackedFirst 204 37 depthFiveReplayRows37 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked38 :
    boundaryReplayPackedFirst 204 38 depthFiveReplayRows38 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked39 :
    boundaryReplayPackedFirst 204 39 depthFiveReplayRows39 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked40 :
    boundaryReplayPackedFirst 204 40 depthFiveReplayRows40 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked41 :
    boundaryReplayPackedFirst 204 41 depthFiveReplayRows41 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked42 :
    boundaryReplayPackedFirst 204 42 depthFiveReplayRows42 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked43 :
    boundaryReplayPackedFirst 204 43 depthFiveReplayRows43 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked44 :
    boundaryReplayPackedFirst 204 44 depthFiveReplayRows44 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked45 :
    boundaryReplayPackedFirst 204 45 depthFiveReplayRows45 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked46 :
    boundaryReplayPackedFirst 204 46 depthFiveReplayRows46 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked47 :
    boundaryReplayPackedFirst 204 47 depthFiveReplayRows47 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked48 :
    boundaryReplayPackedFirst 204 48 depthFiveReplayRows48 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked49 :
    boundaryReplayPackedFirst 204 49 depthFiveReplayRows49 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked50 :
    boundaryReplayPackedFirst 204 50 depthFiveReplayRows50 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthFiveReplayChecked51 :
    boundaryReplayPackedFirst 204 51 depthFiveReplayRows51 = true := by decide

set_option maxHeartbeats 1000000 in
theorem depthFiveUpper : diameterAtMost 204 5 := by
  rw [diameterAtMost_iff_boundaryRows]
  intro a b row j
  have bounds := (mem_boundaryRows_iff 204 a b).mp row
  have ha : a ≤ 51 := by omega
  interval_cases a
  · exact Or.inl ⟨0, rfl⟩
  · exact boundaryReplayPackedFirst_sound 204 1 b _ row j depthFiveReplayChecked1
  · exact boundaryReplayPackedFirst_sound 204 2 b _ row j depthFiveReplayChecked2
  · exact boundaryReplayPackedFirst_sound 204 3 b _ row j depthFiveReplayChecked3
  · exact boundaryReplayPackedFirst_sound 204 4 b _ row j depthFiveReplayChecked4
  · exact boundaryReplayPackedFirst_sound 204 5 b _ row j depthFiveReplayChecked5
  · exact boundaryReplayPackedFirst_sound 204 6 b _ row j depthFiveReplayChecked6
  · exact boundaryReplayPackedFirst_sound 204 7 b _ row j depthFiveReplayChecked7
  · exact boundaryReplayPackedFirst_sound 204 8 b _ row j depthFiveReplayChecked8
  · exact boundaryReplayPackedFirst_sound 204 9 b _ row j depthFiveReplayChecked9
  · exact boundaryReplayPackedFirst_sound 204 10 b _ row j depthFiveReplayChecked10
  · exact boundaryReplayPackedFirst_sound 204 11 b _ row j depthFiveReplayChecked11
  · exact boundaryReplayPackedFirst_sound 204 12 b _ row j depthFiveReplayChecked12
  · exact boundaryReplayPackedFirst_sound 204 13 b _ row j depthFiveReplayChecked13
  · exact boundaryReplayPackedFirst_sound 204 14 b _ row j depthFiveReplayChecked14
  · exact boundaryReplayPackedFirst_sound 204 15 b _ row j depthFiveReplayChecked15
  · exact boundaryReplayPackedFirst_sound 204 16 b _ row j depthFiveReplayChecked16
  · exact boundaryReplayPackedFirst_sound 204 17 b _ row j depthFiveReplayChecked17
  · exact boundaryReplayPackedFirst_sound 204 18 b _ row j depthFiveReplayChecked18
  · exact boundaryReplayPackedFirst_sound 204 19 b _ row j depthFiveReplayChecked19
  · exact boundaryReplayPackedFirst_sound 204 20 b _ row j depthFiveReplayChecked20
  · exact boundaryReplayPackedFirst_sound 204 21 b _ row j depthFiveReplayChecked21
  · exact boundaryReplayPackedFirst_sound 204 22 b _ row j depthFiveReplayChecked22
  · exact boundaryReplayPackedFirst_sound 204 23 b _ row j depthFiveReplayChecked23
  · exact boundaryReplayPackedFirst_sound 204 24 b _ row j depthFiveReplayChecked24
  · exact boundaryReplayPackedFirst_sound 204 25 b _ row j depthFiveReplayChecked25
  · exact boundaryReplayPackedFirst_sound 204 26 b _ row j depthFiveReplayChecked26
  · exact boundaryReplayPackedFirst_sound 204 27 b _ row j depthFiveReplayChecked27
  · exact boundaryReplayPackedFirst_sound 204 28 b _ row j depthFiveReplayChecked28
  · exact boundaryReplayPackedFirst_sound 204 29 b _ row j depthFiveReplayChecked29
  · exact boundaryReplayPackedFirst_sound 204 30 b _ row j depthFiveReplayChecked30
  · exact boundaryReplayPackedFirst_sound 204 31 b _ row j depthFiveReplayChecked31
  · exact boundaryReplayPackedFirst_sound 204 32 b _ row j depthFiveReplayChecked32
  · exact boundaryReplayPackedFirst_sound 204 33 b _ row j depthFiveReplayChecked33
  · exact boundaryReplayPackedFirst_sound 204 34 b _ row j depthFiveReplayChecked34
  · exact boundaryReplayPackedFirst_sound 204 35 b _ row j depthFiveReplayChecked35
  · exact boundaryReplayPackedFirst_sound 204 36 b _ row j depthFiveReplayChecked36
  · exact boundaryReplayPackedFirst_sound 204 37 b _ row j depthFiveReplayChecked37
  · exact boundaryReplayPackedFirst_sound 204 38 b _ row j depthFiveReplayChecked38
  · exact boundaryReplayPackedFirst_sound 204 39 b _ row j depthFiveReplayChecked39
  · exact boundaryReplayPackedFirst_sound 204 40 b _ row j depthFiveReplayChecked40
  · exact boundaryReplayPackedFirst_sound 204 41 b _ row j depthFiveReplayChecked41
  · exact boundaryReplayPackedFirst_sound 204 42 b _ row j depthFiveReplayChecked42
  · exact boundaryReplayPackedFirst_sound 204 43 b _ row j depthFiveReplayChecked43
  · exact boundaryReplayPackedFirst_sound 204 44 b _ row j depthFiveReplayChecked44
  · exact boundaryReplayPackedFirst_sound 204 45 b _ row j depthFiveReplayChecked45
  · exact boundaryReplayPackedFirst_sound 204 46 b _ row j depthFiveReplayChecked46
  · exact boundaryReplayPackedFirst_sound 204 47 b _ row j depthFiveReplayChecked47
  · exact boundaryReplayPackedFirst_sound 204 48 b _ row j depthFiveReplayChecked48
  · exact boundaryReplayPackedFirst_sound 204 49 b _ row j depthFiveReplayChecked49
  · exact boundaryReplayPackedFirst_sound 204 50 b _ row j depthFiveReplayChecked50
  · exact boundaryReplayPackedFirst_sound 204 51 b _ row j depthFiveReplayChecked51

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

theorem lastDiameterFive :
    hasDiameter 204 5 ∧ ∀ S : ℕ, 204 < S → ¬ hasDiameter S 5 := by
  refine ⟨exactBoundary 204 4 depthFiveUpper depthFiveLower, ?_⟩
  intro S hs h
  by_cases tail : 900 < S
  · exact depthFiveTail S tail h.1
  · exact depthFiveGap S (by omega) (by omega) h.1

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

theorem depthSixRow_three_four (c : ℕ) (lower : 4 ≤ c) (upper : c ≤ 232) :
    canEmptyWithin 4 ![3, 4, c, 472 - 3 - 4 - c] := by
  exact boundaryAffineInterval_sound 472 3 4 c 4 232 1
    [(0, 1), (1, 2), (1, 0), (0, 1)] (by decide) lower upper (by omega)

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

def decodeFullRowCertificate (dictionary : Array (Array ℕ)) (code : ℕ) : FullRowCertificate :=
  let index := code / 65536
  let entry := (dictionary[index / 32]!)[index % 32]!
  ⟨code % 256, code / 256 % 256, entry % 16777216, Fin.ofNat 4 (entry / 16777216)⟩

def packedFullRowsCheck (S fuel : ℕ) (dictionary : Array (Array ℕ))
    (count packed : ℕ) : Bool :=
  (List.range count).all fun i =>
    fullRowCertificateCheck S fuel
      (decodeFullRowCertificate dictionary ((packed >>> (25 * i)) % 33554432))

theorem packedFullRows_sound (S fuel : ℕ) (dictionary : Array (Array ℕ))
    (count packed i c : ℕ) (index : i < count)
    (checked : packedFullRowsCheck S fuel dictionary count packed = true) :
    let cert := decodeFullRowCertificate dictionary ((packed >>> (25 * i)) % 33554432)
    cert.second ≤ c → cert.first + cert.second + 2*c ≤ S →
      canEmptyWithin fuel ![cert.first, cert.second, c, S - cert.first - cert.second - c] := by
  exact fullRowCertificate_sound S fuel _ (List.all_eq_true.mp checked i (List.mem_range.mpr index)) c

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

private def depth472RowMoves0 : Array ℕ := #[
  0x1000001, 0x1000012, 0x1000011, 0x1000122, 0x1000121, 0x1000112, 0x1000111, 0x1001222, 0x1001221, 0x1001212, 0x1001211, 0x1001122, 0x1001121, 0x1001112, 0x1001111, 0x1012222, 0x1012221, 0x1012212, 0x1012211, 0x1012122, 0x1012121, 0x1012112, 0x1012111, 0x1011222, 0x1011221, 0x1011212, 0x1011211, 0x1011122, 0x1011121, 0x1011112, 0x1011111, 0x1122222
]

private def depth472RowMoves1 : Array ℕ := #[
  0x1122221, 0x1122212, 0x1122211, 0x1122122, 0x1122121, 0x1122112, 0x1122111, 0x1121222, 0x1121221, 0x1121212, 0x1121211, 0x1121122, 0x1121121, 0x1121112, 0x1121111, 0x1112222, 0x1112221, 0x1112212, 0x1112211, 0x1112122, 0x1112121, 0x1112112, 0x1112111, 0x1111221, 0x1111212, 0x3079176, 0x3791761, 0x1111121, 0x1111112, 0x1111111, 0x3797222, 0x3079722
]

private def depth472RowMoves2 : Array ℕ := #[
  0x3007196, 0x3079161, 0x3079611, 0x3791611, 0x3796112, 0x3796111, 0x2000006, 0x1000116, 0x1001316, 0x1001116, 0x1013316, 0x1013116, 0x1011316, 0x1011116, 0x3797611, 0x3317972, 0x3007972, 0x3007961, 0x3712961, 0x1001461, 0x1000141, 0x1001421, 0x1014161, 0x1001412, 0x1014611, 0x1001411, 0x1014312, 0x1141161, 0x1014211, 0x1141611, 0x1014122, 0x1146112
]

private def depth472RowMoves3 : Array ℕ := #[
  0x1014121, 0x1146111, 0x1014112, 0x1014111, 0x1142121, 0x1142112, 0x1142111, 0x1141222, 0x1141221, 0x1141212, 0x1141211, 0x1141122, 0x1141121, 0x1141111, 0x303c796, 0x33c7961, 0x1017661, 0x1011176, 0x1141241, 0x1111241, 0x3797761, 0x3797722, 0x3079772, 0x3797721, 0x3079761, 0x3797161, 0x3031796, 0x3000796, 0x1013d96, 0x116d961, 0x1001142, 0x1001641
]

private def depth472RowMoves4 : Array ℕ := #[
  0x1011461, 0x1016431, 0x1001141, 0x1011432, 0x1016412, 0x1114161, 0x1011421, 0x1016411, 0x1114611, 0x1011412, 0x1174211, 0x1114322, 0x1011411, 0x1164121, 0x1114212, 0x1164112, 0x1114211, 0x1164111, 0x1114122, 0x1114121, 0x1114112, 0x1014661, 0x1141761, 0x1014116, 0x1014d96, 0x1014461, 0x1001441, 0x1013142, 0x1014431, 0x1131461, 0x1011641, 0x1144321
]

private def depth472RowMoves5 : Array ℕ := #[
  0x1144161, 0x1012141, 0x1014412, 0x1112241, 0x1144611, 0x1014411, 0x1144211, 0x1116411, 0x1121412, 0x1144122, 0x1121411, 0x1144121, 0x1144112, 0x1144111, 0x1176661, 0x3079776, 0x3007976, 0x3079716, 0x303d796, 0x1017d96, 0x1176461, 0x1017641, 0x1011142, 0x1111461, 0x1121741, 0x1011141, 0x1111422, 0x1166411, 0x1111421, 0x1111412, 0x1111411, 0x1011416
]

private def depth472RowMoves6 : Array ℕ := #[
  0x1114661, 0x3383222, 0x1164461, 0x1016441, 0x1111742, 0x1141461, 0x1112441, 0x1014141, 0x1122141, 0x1141421, 0x1164411, 0x1141411, 0x3383221, 0x3383212, 0x3337922, 0x3383211, 0x1146661, 0x3379221, 0x1146461, 0x1014641, 0x1114461, 0x1146431, 0x1011441, 0x1142141, 0x1146412, 0x1121141, 0x1146411, 0x1114411, 0x3383121, 0x3382112, 0x3382111, 0x1144661
]

private def depth472RowMoves7 : Array ℕ := #[
  0x3379222, 0x3381222, 0x3383161, 0x1144461, 0x1014441, 0x1144431, 0x1112142, 0x1144412, 0x1112141, 0x1144411, 0x1141641, 0x1164141, 0x1111141, 0x3794221, 0x3383611, 0x1141142, 0x1121441, 0x1141141, 0x3383361, 0x1114142, 0x1164641, 0x1114141, 0x3038322, 0x3038321, 0x3037922, 0x1164441, 0x1114641, 0x1144141, 0x1146641, 0x1111441, 0x3038332, 0x3038312
]

private def depth472RowMoves8 : Array ℕ := #[
  0x3038211, 0x3038316, 0x1146441, 0x1141441, 0x3797421, 0x3796411, 0x3038311, 0x3038122, 0x1144641, 0x1114441, 0x3038331, 0x3763821, 0x3383412, 0x3038361, 0x1144441, 0x3797242, 0x3797241, 0x3079422, 0x3794161, 0x3797142, 0x3797141, 0x3382411, 0x3763812, 0x3079742, 0x3797461, 0x3079741, 0x3383421, 0x3743821, 0x33c3792, 0x3383241, 0x3743812, 0x3038116
]

private def depth472RowMoves9 : Array ℕ := #[
  0x3797641, 0x37e3821, 0x3003832, 0x37d3821, 0x3376831, 0x3796141, 0x3003821, 0x3003792, 0x37e9782, 0x37d3831, 0x3797661, 0x1112461, 0x111c821, 0x307d386, 0x3003831, 0x3382141, 0x3797441, 0x3079641, 0x112c821, 0x3003812, 0x3038431, 0x3034821, 0x3383441, 0x3383461, 0x3038341, 0x3738661, 0x33e8392, 0x33c7942, 0x3381241, 0x3346831, 0x3079416, 0x3794661
]

private def depth472RowMoves10 : Array ℕ := #[
  0x3007942, 0x3079461, 0x2286d31, 0x3038241, 0x3381641, 0x3003816, 0x3736861, 0x3383242, 0x307e382, 0x3736681, 0x307d382, 0x3776381, 0x3743861, 0x3038342, 0x3382441, 0x307c382, 0x303c792, 0x3000382, 0x3796441, 0x3038142, 0x1011c82, 0x1013c82
]

private def depth472RowDictionary : Array (Array ℕ) := #[depth472RowMoves0, depth472RowMoves1, depth472RowMoves2, depth472RowMoves3, depth472RowMoves4, depth472RowMoves5, depth472RowMoves6, depth472RowMoves7, depth472RowMoves8, depth472RowMoves9, depth472RowMoves10]

private def depth472PackedRows0 : ℕ := 0xf90008787c043a3c021c1d010d8e008686c043234021819010b8c008585c042a2c02141501098a008484c042224021011010788008383c041a1c020c0d010586008282c041214020809010384008181c040a0c020405010182008080c04020402000101
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows0_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows0 = true := by decide +kernel

private def depth472PackedRows32 : ℕ := 0x1fba808f9d0047a7e023c3e011d9e808e8f004727602383a011b9c808d8dc046a6c02343501199a008c8cc046264023031011798008b8bc045a5c022c2d011596008a8ac045254022829011394008989c044a4c022425011192008888c04424402202101
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows32_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows32 = true := by decide +kernel

private def depth472PackedRows64 : ℕ := 0x8920104088081e40040e1e02068e0103068081630040a1602048a0102048080e20044d0f0203070113034080a18044b0b020205011282408061004490702010301120140802080447030200010111a74048af602447a0121bc80909e00482ee02407601
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows64_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows64 = true := by decide +kernel

private def depth472PackedRows96 : ℕ := 0x17b0010b978085ab8042c5a0215ac010a9580852a80428520213a80109938084a9804244a0211a4010891808428804204202272001078f808747a041d3c021c9d81070e8083670041a36020c9a01060c8082e6004162e020a9601050a808265004122602
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows96_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows96 = true := by decide +kernel

private def depth472PackedRows128 : ℕ := 0x20781968380cb21a06030c032c058195c280c0412065608032a8381804180ca80a0653040300018191600087afc04437c02213d01149e40882f004517702203b01141d4087ee8044f73021f39010d9b8086ad804346a0219b4010c9980862c804306202
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows128_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows128 = true := by decide +kernel

private def depth472PackedRows160 : ℕ := 0x91c819b0dc0c226c066b34030819819a8c40c1e6006692e030716819a0ac0c1a5406672803061381998940c1648066522030510819907c0c123c06631d03040d81988680cc23206071803300b8197c580c0c2a065e14032e8981814480cb822065b1003
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows160_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows160 = true := by decide +kernel

private def depth472PackedRows192 : ℕ := 0x14bf01909f00c50f60641790313bc019bddc0c80ec066e75031fb981895c80c7ce006246f0311b601889a40c42cc062063030fb001879740c3ab4061c57030daa01869440c329c06184b030ba401859140c2a8406143f031d1f019b4f40c267806393b03
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows192_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows192 = true := by decide +kernel

private def depth472PackedRows224 : ℕ := 0x3900213478100c38084c1a04028c0212c58100828084a12040188021243810041808730b042405021c824100210087107042383021c01410000808469c03194c818c6580c6126062f90031746818b6280c590e0645850315c201912080c550206437f03
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows224_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows224 = true := by decide +kernel

private def depth472PackedRows256 : ℕ := 0x3d39820fdc81036e0083e6e040d3602065a01030c8081760040b2e02055601028a80813500409260204520109c8a081044043ca08203d0010747e08783e043b9e82038f010727608763a043a9c82034e0101868080b3004051602024a010104808742104
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows256_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows256 = true := by decide +kernel

private def depth472PackedRows288 : ℕ := 0x430882a144014041e0a840e05418602a082c1402140a8109054004029fc1c14fc0c0a000505234e020966010492808239004114602116281043100844860410420210e08103f0008427e040f3e02105e810faf2085178043e3b82101d810f6ea08507404
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows288_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows288 = true := by decide +kernel

private def depth472PackedRows320 : ℕ := 0x92f82845681420aa0a0f5005072582835181418820a3a4005059e028e4ec14146e0a943605049902a4cc414105a0a922c0548958281ca015204e0a8f2605031182a3888151a420a051e05460d82810641516300a8a1705448b02a20541406280a871305
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows320_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows320 = true := by decide +kernel

private def depth472PackedRows352 : ℕ := 0x109031584018901e0c550e064b868300430192c160c540a0623848314c20192a0e0c0006060f4d82876581439220a458f050dc6029122814350e0a4385050cc10290a001430fa0a417b050bbc02901d8142ce60a3f71050ab7028f9b01428d20a136405
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows352_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows352 = true := by decide +kernel

private def depth472PackedRows384 : ℕ := 0x5a4031e5101814840c3a4106321f03024f01872760c633a063a9c03020d818c4680c613206039803180b8189a5a0c5f2c06031503178a018984e0c5d2606029203170881896420c5b2006020f03168701894360c591a06018c031605818922a0c571406
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows384_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows384 = true := by decide +kernel

private def depth472PackedRows416 : ℕ := 0x22470305a281887100c158406214103149fc1828fc0c417c0636bd03145e41826f00c4076064c3a831b9d018a0e60c1272061fb8031b1b8189eda0c116c061f35031ada01820cc0c6a620607b0031a570181cb40c68560606aa0319d4018189c0c4e4a06
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows416_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows416 = true := by decide +kernel

private def depth472PackedRows448 : ℕ := 0x39c03ab0c81c0c620eab2b07029503aa8a41d52480e042307541103a9c841d4c3a0e031c07528c83a905c1c042a0ea31307510903a84441d40200e9f0f07008703a78341d3a180e9c0b074d8503a68241d32100e000707234d8306258188b280c179006
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows448_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows448 = true := by decide +kernel

private def depth472PackedRows480 : ℕ := 0x88041c438208e1810700a0857048400020208d360e159a0722cc838524c1c89240e138c0721c58384a141c85080e117e0720be83841dc1c80ec0e0f70071fb783839a41c7cd00e0d6207062d8382d501c149a0e0946071d2103820fc1c72760ead3907
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows480_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows480 = true := by decide +kernel

private def depth472PackedRows512 : ℕ := 0x27b504031a0207ccc100b6008052c0402540209c9e100848083ca3840e90c20f082100740083b9f842c4f4209a7810393b08581d041d8e4200c7010753708261a04014c02096581004280825120400c80215e3a10491c08010c041cc5820902810721208
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows512_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows512 = true := by decide +kernel

private def depth472PackedRows544 : ℕ := 0x10d849586025722e125515095c098480448256e2012540f095b070494c30256a1612b40a0900048484a6020892c1011900821c7040422020850c1052820807c004105f820faf810517a08073c04101d82166ea107b7408593984141c8201ae0103f6e08
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows544_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows544 = true := by decide +kernel

private def depth472PackedRows576 : ℕ := 0x5b60499598247cc8120a6309322e848256824c6ae120851093127049852c240e90126045091d220497d08240c7e125e3c091c9d84974e4257c6e120536092e198496cc0257a5c12042d092d15049649c25784a120324092c1084aec7c24ae3c12ba1c09
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows576_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows576 = true := by decide +kernel

private def depth472PackedRows608 : ℕ := 0x10f05210702890321483180a410b05004502902241480100a2387851fc3829801a147e0c0a5f858500028288d341210990935498490e44241f2012698a0921440483a1c24d10212417f0906bf049bde424cef012407609063a849b9cc24ccde123f6d09
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows608_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows608 = true := by decide +kernel

private def depth472PackedRows640 : ℕ := 0x4b2050f9882810b41492580a48ab0513950280ea014904e0a47a6051352c28f2941406460a1d228523910291a84144c410a3ba005014f0287276144b370a461b05010c8291660148a2e0a251685224b02910541403280a4393051248c290c441485200a
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows640_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows640 = true := by decide +kernel

private def depth472PackedRows672 : ℕ := 0x1c9d85810dc2d966a16032c0b651285808842d923e16c81d0b008b05b1c542d8c2216c5100b620705b0c342d841816000b0b234d0530660281d2c1443940a06c60510a2828a50a140c820a20c005145ec2816f01440760a283885029b8287ed8144f670a
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows672_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows672 = true := by decide +kernel

private def depth472PackedRows704 : ℕ := 0x390d8625c683002301896160c388a8615050308e241853100c3807862543831a01a18000c0c67cc8590e5c2d9d28160c8f0b66c70590a302c170816cc830b20c085829e42d82f01640760b04b7058fdac2c10c6163e600b03ac05819342c748c1605420b
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows704_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows704 = true := by decide +kernel

private def depth472PackedRows736 : ℕ := 0x1f2f0618170309ab4184e590c2fac060195030bca0184c4e0c3ca68617530300a90183a470c2e220612d0830ee82185b400c589f06010f03072761876380c251b061d4d430b2681803300c2c1606124a830ae501802240c3990861588030903c18551c0c
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows736_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows736 = true := by decide +kernel

private def depth472PackedRows768 : ℕ := 0x8d06b584c35aa221ad4100d698786b483834001a1a46990c68cc0619a5030172018428e0c67460614a203015081841820c3ebf86145f030def4187c790c04bc06101d830c6e8187b730c373906141c030f4da18086c0c1fb506189a030c2c81807600c
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows768_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows768 = true := by decide +kernel

private def depth472PackedRows800 : ℕ := 0x4c880737c3c38001c1c46990d6f4986b46443485201a0a8f0d6ec306b3a103483061a09820d6e3c86901d83410ea1a3f690d03b406b3d7c347cb81a065b0d66a906815383474901a04410d1c9d8680cd035b6661ada2b0d011386b648c35b03c1ad71b0d
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows800_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows800 = true := by decide +kernel

private def depth472PackedRows832 : ℕ := 0x55ab07015503954a41c79500e25a6870e9243952901c04460e54220729d0838947e1c393b0e531d0700ce038ea681ca5320e249887290b83804541ca3260e5112071208c3942441ca0200e4f8f0700470393c341c9d180e4e0b0711c543936281c9a120e
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows832_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows832 = true := by decide +kernel

private def depth472PackedRows864 : ℕ := 0x730d07950643d00301e7f150f298a07b944c3cfc241ee4110f7188078003c3dc5301c42920e04c60714a2c39a3141ce1880e20c207021f838a2fa1ce07c0e6f3d07101d8395ae41c07700e283787135a4387ed01cac640e03310713d84389cbc1c4c5b0e
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows864_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows864 = true := by decide +kernel

private def depth472PackedRows896 : ℕ := 0x46b1879757c3c0ab41e5c550f46288796d403c08961e3a4a0f45a407969183d148a1e89420f2ca087a20fc3c06781e393b0f439c87960dc3d0c661e57320f749887a14c03c045a1e842a0f741487958a03d06481e55230f739107a08843c023c1e811b0f
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows896_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows896 = true := by decide +kernel

private def depth472PackedRows928 : ℕ := 0x90081c470408e302070141057090800040408d301e09960f214a07a4e4c3dc5241e63910f044387906143d25081ed1830f314107a46043cc2fa1e6f7b0f03bc07901d83d20ea1ee0740f303987a3dc83cdce21e5f6e0f0334878fd9c3d1ccc1e5e640f
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows928_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows928 = true := by decide +kernel

private def depth472PackedRows960 : ℕ := 0x68be081f1e8409af02040761059ba081edc8400ce020506e103d3508131a0407ecc204e631002b00813d784096b0207953100228080e92c409490207847103ba18800d0041627e20393b10581c88124e040ec6e207533100118081ccb040905020722410
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows960_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows960 = true := by decide +kernel

private def depth472PackedRows992 : ℕ := 0x4a8a892d05048002424ee971103c4089061c45c50c22ed8111033b88901d845a2ea220566111fb28881154447498220344111c9d88808cc45d85e22012211758f88ba86c44002222469810214b080224040a51c20e28c1020c3081f608400f0020517e10
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows992_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows992 = true := by decide +kernel

private def depth472PackedRows1024 : ℕ := 0x5eae0913d6c4808b4247956122d2a091294448b29c243a4d125e250900d2048ee8824584212249f892ecf848ae7824393b125d1c09008d848ac6024b92e12241689154a8492e4e24b8261200920925884496e4024541e125b0e0911c6c48a63024b51612
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1024_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1024 = true := by decide +kernel

private def depth472PackedRows1056 : ℕ := 0x789689804984de03a26ef1a1300098991a5c48c32c24ee921229488901e4048c1142441881226c38917e1049c50024517f12033f091bdf048bcf024407612263a89261cc48bae4246e701268b709141b4480ad8244e68122e33090fd904896c6245b6012
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1056_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1056 = true := by decide +kernel

private def depth472PackedRows1088 : ℕ := 0x399b8a1d8d8509064288330143a178a1c8b45104582801281440920a1c48c51004028471e143f8e0a3006850e032287e18145f8b0a00050508d2e26ee8d1320c48981a144dc4f42640761302b909bc99c4c7ec626045f131d270980d304c727626023913
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1088_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1088 = true := by decide +kernel

private def depth472PackedRows1120 : ℕ := 0x46c20a1320850a30028ed7c143e3d8a015e05080ec28e274143db88a12db8509cda28506c143d338a01190507ec428f26014452e0a1296850f2b228895814442a0a00d4050749e28874c143c250a1251850ee8a2886441458a00a008f050727628843814
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1120_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1120 = true := by decide +kernel

private def depth472PackedRows1152 : ℕ := 0x2c268aa952c54ae8c2aa44515011f8a8e4ec5546722a563815511b0aa84cc54aa622aa030154f968abd4ac5402542a9e27154e920a9508c5538422a9b1e15298e0aa686c5532302af41715798b0a80054549b2c2852941403460a1062851dd10287d8514
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1152_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1152 = true := by decide +kernel

private def depth472PackedRows1184 : ℕ := 0x62900b310705986342cc21816000b0b11a58540d262a5e8c1520c58abda2054bb0a2aee831555c08a815f854defa2aaa7b152e3b8a901d854b6e02a6e6f1571370aaa5b05408d22aa8661553b18a96988547ec22a595b15792c8aa995c5406a82a3a5015
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1184_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1184 = true := by decide +kernel

private def depth472PackedRows1216 : ℕ := 0x26478b3de385883182c05841628c08b3b9f85896f22cf67816203b0b139c85808dc2c506b1665b50b389a05894c62c3f60163cae0b00d6059e4a42c3a511624a68b3292858ee8c2c024216649f0b0e4ec5990742c48371600960b31ca8598c442c472116
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1216_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1216 = true := by decide +kernel

private def depth472PackedRows1248 : ℕ := 0x4b160c1c4a860a8503047241829900c1c078612a3830ae1b18680d0c0006061f1202e418d1702c50bbddfc5ddcf22e40761702398bbd9a05dc4c42e3f5f1701ae0b8e9485de4962e0245171c9d8b804b85df6522efa1d177c8c8b8005c5c8d2c2cf89416
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1248_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1248 = true := by decide +kernel

private def depth472PackedRows1280 : ℕ := 0x773a0c2cdcc6130e4307b701837370c2c9b46094d830506a182cb40c1e9906006c030795f181faf0c3897060b0b0304954181d298c15d4060f09a300248183ba38c3c91060e68430b141182b200c120f060727630553818391b0c1d8d4612e6830013018
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1280_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1280 = true := by decide +kernel

private def depth472PackedRows1312 : ℕ := 0x712b0ca19546474a83285501901258cbf92065088c32f23d19419e0c8e4ec65046e3201321940968ca00a065fa4e327f23193f0f0cbf06c6400323246951802c80c1063861f118305c881825c20c1460860b700306f7e183e3e0c011e0609cee30407618
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1312_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1312 = true := by decide +kernel

private def depth472PackedRows1344 : ℕ := 0x3ba40d3651868908234d83c1a1c9d8d3f8e069ae6c3401341a23938d3589869aa4434d4201a698f0d348706800343446951980498c9063c65f110328c8719023e8cbfde86516f03240761945398cbb9bc6512dc3288691901b20cbdd84650ebe323f5d19
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1344_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1344 = true := by decide +kernel

private def depth472PackedRows1376 : ℕ := 0x2a168dad8a86dfc503703251b29920dad4846d683c37021d1b000d8dc0644688320344b8f1a80430d3e21068a3063404821a273e0d101d86894ea34ff6c1a77350d141a46806d034db661a3cb10d0fd706892b634da561a1d2a8d3dd4869c4a034024e1a
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1376_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1376 = true := by decide +kernel

private def depth472PackedRows1408 : ℕ := 0x5ec50d8121c6e0b0a36f8801b37bf8d969f86e00f23640761b2cba8daf1bc6cdcda36036c1b77328d9618c6dfebc36bb5d1b1fad8d95d686c74ac36ba541b01288dc113c6dc4943656481b5ca28dbdd0c6caa7e36393b1b5c1c8d804d86d6e6036f22f1b
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1408_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1408 = true := by decide +kernel

private def depth472PackedRows1440 : ℕ := 0x522e0e0fd687074ae3802541c3c280e1cd347146983877491c51240e1211871428838b1421c50200e1c8fc713e7838393b1c009c0e1d0d8713c683871311c4e980e270b0708e54389b281c4d120e1c08c71324038df1e1c000e0e11a506c8322365b901b
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1440_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1440 = true := by decide +kernel

private def depth472PackedRows1472 : ℕ := 0x12b8ebfd0875c47c3a393b1d009d0ec28947612463af2211d840f8e80074748d283841921c54c80e0123070fb1639018a1c83c40e14610709d02387c7d1c7c3e0e101d8714ce83803701c3db78e419b070a0d03879651c52b20e1258870f4c238ee601c
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1472_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1472 = true := by decide +kernel

private def depth472PackedRows1504 : ℕ := 0x41210f25d047a18803c013c1e1c9d8f258dc79026c3ce6341e2a190f200c0788e5a3c7f2a1e29940f3009c79ca4c3c7e241e4a918f39088797e423ce3201e000f0f1064c7409223b077c1d7c3c0e901d87406e83b0b6d1d832f8ebb96c747eb23a3a581d
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1504_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1504 = true := by decide +kernel

private def depth472PackedRows1536 : ℕ := 0x45450f13a1878a30a3c89841e80c18f1660878df003c887e1e01bc0f101d879f0e83c87721e4c388f161b878dcd83c49691e3cb40f1419c790ccc3c57641e74b10f215807804b43c3a591e422a0f3a14878aca03c484b1e3ba50f20d2078aa8c3ce7441e
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1536_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1536 = true := by decide +kernel

private def depth472PackedRows1568 : ℕ := 0x3924102c50c80028041133c201c9d901c4e081606e407633202398101c0a0815c484000202023498fc363c7c06f83f12781f203b0fc45d07df0e03e025d1f1d2d0fc41647e18943e013e1f1c9d8fc3ce87e1c423e001f1f23498f436487917203c5a8c1e
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1568_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1568 = true := by decide +kernel

private def depth472PackedRows1600 : ℕ := 0x299610b10a885864e42c224210010909f638821b18404e8b208b441014618800700407c7e2080be10101d8822ae840b3722024b8101edb881f0d840796b2059351042da080a0cc400260203d2f10451708074b640735820862a101e14c8090a040774b20
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1600_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1600 = true := by decide +kernel

private def depth472PackedRows1632 : ℕ := 0x879c113a8d8888e66440022222349109663c861b124203842137c090c55fc84b0f24240762165379095db884dcd642f86821013190c31788592ba423a5c218cad90959608590ae42554d2100a110b1cfc86307c42393b218b9d10950dc858c6642c53021
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1632_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1632 = true := by decide +kernel

private def depth472PackedRows1664 : ℕ := 0x4e1b91a6cc88cfe62469a2d233f1511a64a08c004646469222274811456288807104451872286c311449f08892ee4440762280ba91445c088f2dc450c68220133111419489d8bc443a5d22882d11121548a08a444774c228d23110051089d67c44393b22
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1664_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1664 = true := by decide +kernel

private def depth472PackedRows1696 : ℕ := 0x5a14123409c90004848a6912301c611c5a188d0f0a470d832352be91a19dc8c80ec46a47323863911a15c08c04d2471b6323423111a8d7c8c74bc46a25a2350aa91a0d508d40a0471a4f23412691a7d2c8c028c469e4123409f91a74f08c727646803823
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1696_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1696 = true := by decide +kernel

private def depth472PackedRows1728 : ℕ := 0x3db692009b090dcd44850642439b192159809074be48b95c243d2d92121689234b0487856242aaa121c944912e9c48774d245c261200520916288489642245ba0121c4fc90e87a48543c241c9d922d8e0908e6c487632242998121c0b4916a5848952a24
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1728_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1728 = true := by decide +kernel

private def depth472PackedRows1760 : ℕ := 0x779a1300098988d224b0c8625894012c35f49480ec4a026f258a3192c69849474c04b105b2500a512c4cf89472764b1d392500129291a44900720491c8c2428c4121621090df04490d80243e3f92125f89176f848577824203b121e5c49130e049016e24
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1760_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1760 = true := by decide +kernel

private def depth472PackedRows1792 : ℕ := 0x6ba893805389ca8824e393b276b1c9394cd09daa664ed43027699693b48a89c004e4f0c90268fc6931462498930a4d1e842686bd13101d898f2e84c0272268d35134059c98a0c64c3a6126242f9346d7899e2b44c774e2600a6130e4ec99e0744c473926
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1792_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1792 = true := by decide +kernel

private def depth472PackedRows1824 : ℕ := 0xa81420520a0e28c50b145288ea21420100a08e7850393b283f9c142c0d8a18068507032283b18941f8c0a15c5a50bf2c2800141411a409cb11e4f1c842737c19395e089db5024f0d7727203b13809d49e34e64e6e69272b34138e9889caab64ed85a27
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1824_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1824 = true := by decide +kernel

private def depth472PackedRows1856 : ℕ := 0x86b8948e990a636b25304552900a914c810ca472765200292923481412630a0a3145086882889421421600a234f8500278283cbb94101d8a21ae850b371284238141cdb8a0f6d850b267282432140e98ca0a0c451016028882e141c968a0f0b250825828
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1856_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1856 = true := by decide +kernel

private def depth472PackedRows1888 : ℕ := 0x50b3150e994a8aac45450612a50301525d6ca93eb45501592a7aab1500550a93c9c54964d2a4ea41515118a938845513402a239f9526cf0a872765453382a4d1b15254c4a9326054f42e2a6f96953ccb0a80054552189298d4294c7a08a404f652407629
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1888_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1888 = true := by decide +kernel

private def depth472PackedRows1920 : ℕ := 0x91c595c4a20ac05025722802b203b15c35acac74cc57105d2b00ab15c753cac727656002b2b23479546a38a8af1854518b2a52451548a20a8df08551f832a013f15471f0a8f2f45440762a51b915159c0a930de550d6e2a513615451a8a890d2546e682a
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1920_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1920 = true := by decide +kernel

private def depth472PackedRows1952 : ℕ := 0x3e409647a00b23efc58797d2c64be161cde4b244f05840762c643a16121b8b0f6d6590d682c1d33961c98cb0a0c058785c2c00ac161e954b18ea85901522c38a6962c518b18c885847422c62a0160e4ecb188705870372c619a161d8c0b0005858468f2b
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1952_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1952 = true := by decide +kernel

private def depth472PackedRows1984 : ℕ := 0x203b16c71d0b572e65b22702d41b616955a4b474d05a6e672d73b316c3594b504c65ab85f2d00ad16a0544b56ea05ae64e2d2a2596a0120b56c8c5a7f3f2d299e168e4ecb5ca725ab5372d3f1b16b90ccb568645ae3302d00169694630b2470c5802842c
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows1984_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows1984 = true := by decide +kernel

private def depth472PackedRows2016 : ℕ := 0x179791a38b8a31a5d128c2e0145171e600ba46f85d1f792e203b17121ccb874d25d22682e86b1171417cba20bc5c015c2e8ead173ed48ba02965c47452e1c9d973e8e8b9f2645c002e2e234716aea30b4050e5a6f852d91c096a11f8b5d0f65a56782d
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2016_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2016 = true := by decide +kernel

private def depth472PackedRows2048 : ℕ := 0x86ae1848960c0e2a8607a52302a281811d20c1628e6101443029a0181c0f0c0727660953830571b182c0d4c1a06860003030014697c79f8be46ee5e40762f92b897c85bcbc74d45f19652f913017c357cbc02bc5f244f2f8c2517c4d08bc72765f17362f
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2048_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2048 = true := by decide +kernel

private def depth472PackedRows2080 : ℕ := 0x86ac98a7550c644a0629c4d314da318a68fcc472766299383100189891a34c24f186126883037c3181ce10c0f306607c82302b4018121e0c080ec611f743091b918155c0c130dc60726c301d35981eda8c12ed0606e663059321800580c0f0be60505e30
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2080_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2080 = true := by decide +kernel

private def depth472PackedRows2112 : ℕ := 0x91b41900590c8a0ba64815a3286ab1920140c9fa9c64474b3292251948920c8fe8c64c04132809e991f8f0c8727664bf37327e1b19000c8c88d1a63278a3151c298c9a04c544fc62a17731203b18a81c0c646da623a6c318eb29880588c620be629e5b31
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2112_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2112 = true := by decide +kernel

private def depth472PackedRows2144 : ℕ := 0x809b1a000d0d08d186656883337c399c9e18ccaaee664076339339998e9b8cc02cc666e653394b199bad74cca8aa670d533375289994d10ce448066393b33001999a1230ca4f1064798632243e994a1f0ca4cf464837832203b1947dbcc904dc643a6d32
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2144_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2144 = true := by decide +kernel

private def depth472PackedRows2176 : ℕ := 0x96c51a1e624d25910692784343e419a12208d24af068407634393a9a475c0d074de69266c348fb51a1eda4d002d06878623488301a4a578d0a0b8692b5b3486a81a1e93cd08e9c68d64c3495259a2c520d22688687041346a201a34cf0d0727669223834
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2176_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2176 = true := by decide +kernel

private def depth472PackedRows2208 : ℕ := 0x37321b2598cd96ec06d2e5e36282d9b15168d96ca86d30523623a89b46140da1a946c5348365aa11b254fcd968786c393b36811d1b000d8da4f046b2c7d35943d1a901d8d474e06b2f6b3500b51acb994d652b26b0d4d3592229a8e4ecd4006a6a468c34
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2208_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2208 = true := by decide +kernel

private def depth472PackedRows2240 : ℕ := 0xb71bb1da4dd02c66f106137402c1bcb95cdd8caa6ec5503794a79b9fd34de1a8e6ec446373f211bb0d04dd84786e393b37001b9b91a2cd973146c6f883624439b4ca18da4f006c557e36203b1b25dd4da58e46c3a71364c369b005b0da62d46d1f6536
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2240_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2240 = true := by decide +kernel

private def depth472PackedRows2272 : ℕ := 0x943c1c101d8e074e67001703859b79c1eda0e0f0ca712b623859309c47d80e0a0b4709c583823aa1c4b940e0f49871294a3858a49c26920e0e08c710d44384ca01c2b8fce1be7870393b38001c1c11a2cdd07086f277e378ebd9ba09e4dc80ec6e3a7237
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2272_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2272 = true := by decide +kernel

private def depth472PackedRows2304 : ℕ := 0x97211d4a500ea1a7c74393b3a001d1d11a28e4df1272f187392ac29ccce08e64afe73277a39203b1c8e9d0e402e4726e63392a2f9cbc15ce5de9c72534c3997249cc4d18e6528a730d41391c9d9c800e4e54310712d87383e421c28200e0e4fc71277c38
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2304_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2304 = true := by decide +kernel

private def depth472PackedRows2336 : ℕ := 0x9a269dcd130ee689677344a3b9a249dcd120ee688e7734463b9a229dcd110ee68867734423b9a209dcd100ee687e77343e3b9a1e9dcd0f0ec007676468a3a8ec31d4bdf8ea66f87527783a203b1d0e9d4e802e87510623a8fad9d14164e88eae7509463a
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2336_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2336 = true := by decide +kernel

private def depth472PackedRows2368 : ℕ := 0x9a369dcd1b0ee68d677346a3b9a349dcd1a0ee68ce7734663b9a329dcd190ee68c67734623b9a309dcd180ee68be77345e3b9a2e9dcd170ee68b677345a3b9a2c9dcd160ee68ae7734563b9a2a9dcd150ee68a67734523b9a289dcd140ee689e77344e3b
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2368_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2368 = true := by decide +kernel

private def depth472PackedRows2400 : ℕ := 0x9c201e4dcf8f26c7a78003c3c9ac49dcd620ee6b0e7735863b9ac29dcd610ee6b067735823b9ac09dcd600ee6afe77357e3b9abe9dcd5f0ee6af677357a3b9abc9dcd5e0ee6aee7601763b9a3a9dcd1d0ee68e67734723b9a389dcd1c0ee68de77346e3b
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2400_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2400 = true := by decide +kernel

private def depth472PackedRows2432 : ℕ := 0x4bc11e4f1e8f002f0783a773c203b1e4edd4f24ee8793a703c4b371e261b0f256d27878683c3db39e15190f0dcc47880603c23ad1e4e564f0a0b0787f543c95291e14d40f1809c78e54c3c38259e2c528f0f492787e483c4aa31e39110f17e8478d0413c
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2432_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2432 = true := by decide +kernel

private def depth472PackedRows2464 : ℕ := 0x9fad9f4e568fa7cb27c50573e9eab1f4e128fa26907d37443e87211f4d904f8007c7c46893d9e3f1e805e8f474f07a40763d9dba1ec9dc8f662de7b3a6a3d88319ec6158f67a9a7b38453d9ba09ecd8fcf4007a7a46893c73c41e1ca1cf0f90a7882843c
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2464_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2464 = true := by decide +kernel

private def depth472PackedRows2496 : ℕ := 0x5bb81fc9db8fd3ad87e54693f4e319fad988fcdcc27f3d5f3f9d2f1fa6d68fca6a87e9a513f9c279fad534fd32907f37473f5a231fbd114fe6c867ef3423f001f9fc9618fa79047c017c3e1d3c9f505e0f880ec7d40743e9db99f49dc0fa74c87c475d3e
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2496_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2496 = true := by decide +kernel

private def depth472PackedRows2528 : ℕ := 0xc0200e9ed0080ec813b714095b8202cdb9024ed880786b409eb4201ed990220c880476040592f204e56d00a0ac813854403828202c52d026e9480ae48403d23204d9150000808046883f9e431fd0a0cfdeb027e017e3f1d3d1f901d8fd3cea7f3b723f
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2528_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2528 = true := by decide +kernel

private def depth472PackedRows2560 : ℕ := 0x282aa14dd4109869c84954d429b24a13092108008484d7874100c1208e9f10682f48240764140baa0d01c9067ae2833b704193b520a01a105acbe827f5b419c2ca0b555505a8a0827e4e419ba6a0b4d2d066c8e82d246410020a091a2100f90c812d8140
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2560_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2560 = true := by decide +kernel

private def depth472PackedRows2592 : ℕ := 0x222211a1d0c030c873d83431d3f21901d90e76dc872766438832a1ce18d0e60ba873753439b25a1c4d290c00868646874200c22131df90874fa853d7a424b3ca1101d90a76de84546e424c35a149da1098ccc844763423730214e1790a72b884535842
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2592_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2592 = true := by decide +kernel

private def depth472PackedRows2624 : ℕ := 0x29ae22cdd6515f4ae8b364f457ca5a280115168b0c894484441d3fa24b5f91282f8892b7744203b224c5d11280e088786e449db6a23a9b11286d0884766443db2a249d91127ec089395d448c2e224f9691254b289375644382aa214151126c9a88b14c44
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2624_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2624 = true := by decide +kernel

private def depth472PackedRows2656 : ℕ := 0xa1b923201c11938dc8d476c469db5a311da51a8ccc8c9b64463fb12349d811a72bc8d375c46602da32696918fca88c5053469b28a326541197e9a8cdf4b4600232311a191475008b447f457dbda2d09e51480ec8a547345a1b6a2cedb1164ec48a6e5f45
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2656_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2656 = true := by decide +kernel

private def depth472PackedRows2688 : ℕ := 0x592da41c169216ab0913655484aaa2414149215ca290b450486827242c535222698900048481d4123d05f91e86ee8e407647a23aa3d01b91e76d48f375f4793af23c81751e6ca68e0047472343235160d193d048c3a8146a44023511e9193af08c407646
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2688_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2688 = true := by decide +kernel

private def depth472PackedRows2720 : ℕ := 0xa43c24901d9268ee893496d49a235a4ceda1268cce9337654993ad24cd95d240092924685484b42240ea0d228b00912b7e48a1be244b5ed20a8f0904076483c38a42d9c12166da90476c484c35244eda520f6c89137624829b0244e57d20dcbc91275c48
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2720_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2720 = true := by decide +kernel

private def depth472PackedRows2752 : ℕ := 0x9bb5a59fda52e76cc9653644b8c3125b957d2cdcba97365b4b3f2d25c9d592dc8aa96fc514b71a8258012d2e95089541804aa2bea5101d9288ede95406c4a9bb4254ed9d2a7eca9539604a9f2da54d9652a4eb09450514a00252511a1524750893438149
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2752_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2752 = true := by decide +kernel

private def depth472PackedRows2784 : ℕ := 0x89a72680135348d08994a7e4ca3be26515e9325af09840764c3c3a2611dc93290e099376e4ca634264ed953296c8987b634c9cb0a64a98130e0be99365d4c93aa261414131629c98004c4c234225b9a092e950296547d4b98bca5a01e12c80ec96fd754b
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2784_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2784 = true := by decide +kernel

private def depth472PackedRows2816 : ℕ := 0x23baa74ddd139ace49d496e4e4c34a714da13a76c69d39624e9b30a73518138dcb89c955b4e69ad27349513a4ea09c504f4e002727506093694f69ac6774d203b26cddc5358ae09a9b6e4da03526ced913534c69b365f4d61ada6a65613584a89b27524d
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2816_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2816 = true := by decide +kernel

private def depth472PackedRows2848 : ℕ := 0xa2ba28529c940fee0a0b36c509fb528501a1429ccaa07064509cb1a81ed894276c2a07e60509f2e282b969417eb0a14d545000282811a0d3e6eee9e40764fa53aa7d31a53e9ed09f4e634f9db127d35413c009e9e46834e2a4127529e13a8aee9c40764e
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2848_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2848 = true := by decide +kernel

private def depth472PackedRows2880 : ℕ := 0x203b29515c54a94d8a54c6a52a734a9461a14a72c8a54f60529dafa9535714800a4a4468251a84028ad9f9466efaa2407651a537a894db1469ccea2b563519db0289b96d4568b4a34d5851812ba880145450100a1377a5023bc281e1dd4080eca12d7550
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2880_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2880 = true := by decide +kernel

private def depth472PackedRows2912 : ℕ := 0x29b82a515b9529cdaa89a6c543834aa261a15254cea94a66549cb2aa53591512ac4a87b61544cb02a4ed7551e8b8a8d05b54372d2a3cd615000a8a8407653a4b7a9d39ad4e94d2a74b6753a03329d35814e76bca60053532341294de014a62fca4477b52
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2912_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2912 = true := by decide +kernel

private def depth472PackedRows2944 : ℕ := 0x2babd46015880ecad4e71569fb7ab535b15a8ad6ad206a569cb32b501915a94c0ad3e5d569dadab00159588d02aa7f7755203b2ad39bd5698d6ab4d68553f332ad298d5676b8ab4f5855002aaa91a05508efca9507c543c3d2a26de15080eca92d7254
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2944_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2944 = true := by decide +kernel

private def depth472PackedRows2976 : ℕ := 0x8c372cd01896400b2b24680583c3eac545e16080ecb14e7558a6ba2c525c1625adeb0706e58a6362c2cdad6186d0b13967585731ac1ed816294b4b13b5958002c2c11a015ea2f8af507857203b2b94dd15e9ce6af4d705784b4abd29755e76b4ae6e5957
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows2976_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows2976 = true := by decide +kernel

private def depth472PackedRows3008 : ℕ := 0x6a382dd31b56ea2d8b6d3695b4cb42db49896c00b6b6467f5a3fbf2d535f16a9cf2b453785a203b2d301d56aa0e8b551705a5ab72d1f9b16a96d4b495695a9cb42d2619d69c8ccb545655a5a322d2fd8d69c6c0b4005a5aa6bc2cd39dd6480ecb3517459
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows3008_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows3008 = true := by decide +kernel

private def depth472PackedRows3040 : ℕ := 0xa6372f4e5a97aa2c0bd455f5e002f2f119f974a6f8ba40765da939aed25c576a0e0bb51645d8731ae80175769cfab840765c7d3a2e1c1cd7254dcb92d6c5c9cb4ae545a171f2c8b945625ca0302e1ed7d727cbcb8005c5c233fadd39ed6c80ecb69a755b
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows3040_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows3040 = true := by decide +kernel

private def depth472PackedRows3072 : ℕ := 0xaa3c31101d98aa6e8c54972624cb8314e5b189bed2c4006262233eb0901d98698dec3536e61a5b6b080185848cfac0707860203b30461d1812ae0c1506c609cb5b02cda9825ad2c15368604c3330001818080ecbe7e725fa9b12f8017d7c8cfcbc40765e
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows3072_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows3072 = true := by decide +kernel

private def depth472PackedRows3104 : ℕ := 0xa638b38019d9c8cf6cc957766203b334e5b99800cccd207765203b32d51999400caca467c643f3c32101d99254eac94c70645fb7324e5b592a8d8c92d6664003232119f18ea6f4c6b57963203b31b0dd58ea8e4c6b46e63613631d41a18c00c6c73f7962
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows3104_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows3104 = true := by decide +kernel

private def depth472PackedRows3136 : ℕ := 0x203b36341d5b204e8d939716c003636101d9ac00d6d6467a6a203b35531c9aa72e0d4006a6a233d34a65e1a5c8eed24076697a39b4b8dc1a5e6dcd200696969bc34101d9a15cead0d270689cb7b42cda5a000d0d0467b678c3d33d55e19c80eccf497367
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows3136_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows3136 = true := by decide +kernel

private def depth472PackedRows3168 : ℕ := 0x9cbaba001d1d08ceee6407673a63ab9801cdcc8ceee44076729cba39001c9c880ece34975710038b8919e1c080ece14c74709cb9b8001c1c08cf0de40766fa5b9b7801bdbd84f0dc40766e9cb937001b9b88cf2da40766da639b6801b5b48cf2d8b4786c
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows3168_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    32 depth472PackedRows3168 = true := by decide +kernel

private def depth472PackedRows3200 : ℕ := 0x3b3b119d9d400eaea407674
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth472PackedRows3200_checked : packedFullRowsCheck 472 6 depth472RowDictionary
    4 depth472PackedRows3200 = true := by decide +kernel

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

end OMA.S_oeis_a383586
namespace OMA.S_oeis_a383586

def depth472ShortRows0 : List (ℕ × ℕ × List RowIntervalSequence) := [
  (1, 156, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x62, 2⟩]),
  (2, 155, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x296, 2⟩, ⟨2, 2, 0x62, 2⟩]),
  (2, 156, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb, 3⟩]),
  (3, 155, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x286, 2⟩, ⟨2, 2, 0xb, 3⟩]),
  (4, 155, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x2996, 2⟩]),
  (5, 13, [⟨0, 0, 0x6, 2⟩, ⟨1, 214, 0x122241, 1⟩]),
  (5, 29, [⟨0, 0, 0x6, 2⟩, ⟨1, 190, 0x114221, 1⟩]),
  (5, 154, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x2986, 2⟩, ⟨2, 2, 0x3dcb, 3⟩]),
  (6, 154, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x3cb, 3⟩, ⟨2, 2, 0xb, 3⟩]),
  (8, 153, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x3e7, 3⟩, ⟨2, 2, 0x2996, 2⟩]),
  (8, 154, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb, 3⟩]),
  (10, 26, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x242b2, 2⟩, ⟨2, 192, 0x122241, 1⟩]),
  (10, 58, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x6822, 2⟩, ⟨2, 144, 0x114221, 1⟩]),
  (10, 153, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x29896, 2⟩]),
  (11, 26, [⟨0, 0, 0x6, 2⟩, ⟨1, 191, 0x164412, 1⟩]),
  (11, 152, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x68222, 2⟩, ⟨2, 2, 0x2221, 2⟩]),
  (13, 25, [⟨0, 0, 0x6, 2⟩, ⟨1, 192, 0x114421, 1⟩]),
  (13, 152, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x7e332, 3⟩]),
  (14, 90, [⟨0, 8, 0x737822, 3⟩, ⟨9, 94, 0x797222, 3⟩]),
  (14, 151, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x32b611, 3⟩, ⟨2, 2, 0x2886, 2⟩]),
  (15, 88, [⟨0, 17, 0x737822, 3⟩, ⟨18, 96, 0x337962, 3⟩]),
  (15, 151, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x61711, 2⟩, ⟨2, 2, 0xb, 3⟩]),
  (16, 86, [⟨0, 26, 0x737822, 3⟩, ⟨27, 99, 0x337962, 3⟩]),
  (16, 108, [⟨0, 48, 0x337922, 3⟩, ⟨49, 66, 0x379222, 3⟩])
]
set_option maxHeartbeats 0 in
theorem depth472ShortRows0_checked :
    depth472ShortRows0.all (fun (a, b, intervals) => rowIntervalCover 472 a b 6 intervals) = true := by decide +kernel

def depth472ShortRows24 : List (ℕ × ℕ × List RowIntervalSequence) := [
  (16, 151, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x3eee7, 3⟩]),
  (17, 23, [⟨0, 0, 0x6, 2⟩, ⟨1, 193, 0x116441, 1⟩]),
  (17, 84, [⟨0, 35, 0x737822, 3⟩, ⟨36, 101, 0x337962, 3⟩]),
  (17, 100, [⟨0, 51, 0x337922, 3⟩, ⟨52, 77, 0x379222, 3⟩]),
  (17, 150, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x69722, 2⟩, ⟨2, 2, 0xb6b22, 3⟩]),
  (18, 50, [⟨0, 4, 0x777382, 3⟩, ⟨5, 152, 0x797722, 3⟩]),
  (18, 82, [⟨0, 44, 0x737822, 3⟩, ⟨45, 104, 0x337962, 3⟩]),
  (19, 80, [⟨0, 53, 0x737822, 3⟩, ⟨54, 106, 0x337962, 3⟩]),
  (19, 84, [⟨0, 57, 0x337922, 3⟩, ⟨58, 100, 0x379222, 3⟩]),
  (19, 150, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x3211, 3⟩]),
  (20, 49, [⟨0, 11, 0x777382, 3⟩, ⟨12, 152, 0x797722, 3⟩]),
  (20, 78, [⟨0, 62, 0x737822, 3⟩, ⟨63, 109, 0x337962, 3⟩]),
  (20, 149, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x7db21, 3⟩, ⟨2, 2, 0x24211, 2⟩]),
  (21, 68, [⟨0, 63, 0x337922, 3⟩, ⟨64, 123, 0x383262, 3⟩]),
  (21, 76, [⟨0, 71, 0x737822, 3⟩, ⟨72, 111, 0x337962, 3⟩]),
  (21, 149, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb7111, 3⟩, ⟨2, 2, 0xb, 3⟩]),
  (22, 48, [⟨0, 18, 0x777382, 3⟩, ⟨19, 153, 0x797722, 3⟩]),
  (22, 52, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x12282, 1⟩, ⟨2, 147, 0x164412, 1⟩]),
  (22, 85, [⟨0, 85, 0x317972, 3⟩, ⟨86, 97, 0x317962, 3⟩]),
  (22, 149, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x33863, 3⟩]),
  (23, 72, [⟨0, 89, 0x737822, 3⟩, ⟨90, 116, 0x337962, 3⟩]),
  (23, 119, [⟨0, 19, 0x763821, 3⟩, ⟨20, 46, 0x794221, 3⟩]),
  (23, 148, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x69212, 2⟩, ⟨2, 2, 0x34321, 3⟩]),
  (23, 149, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb, 3⟩])
]
set_option maxHeartbeats 0 in
theorem depth472ShortRows24_checked :
    depth472ShortRows24.all (fun (a, b, intervals) => rowIntervalCover 472 a b 6 intervals) = true := by decide +kernel

def depth472ShortRows48 : List (ℕ × ℕ × List RowIntervalSequence) := [
  (24, 47, [⟨0, 25, 0x777382, 3⟩, ⟨26, 153, 0x797722, 3⟩]),
  (24, 82, [⟨0, 82, 0x317972, 3⟩, ⟨83, 101, 0x317962, 3⟩]),
  (24, 148, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x7eb22, 3⟩, ⟨2, 2, 0xb, 3⟩]),
  (25, 148, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x6822, 2⟩]),
  (26, 46, [⟨0, 32, 0x777382, 3⟩, ⟨33, 154, 0x797722, 3⟩]),
  (26, 50, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x682, 2⟩, ⟨2, 148, 0x114421, 1⟩]),
  (26, 79, [⟨0, 79, 0x317972, 3⟩, ⟨80, 104, 0x317962, 3⟩]),
  (26, 88, [⟨0, 50, 0x743822, 3⟩, ⟨51, 91, 0x763822, 3⟩]),
  (26, 114, [⟨0, 42, 0x763821, 3⟩, ⟨43, 52, 0x794221, 3⟩]),
  (26, 147, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x11c2b, 1⟩, ⟨2, 2, 0x33816, 3⟩]),
  (26, 148, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb, 3⟩]),
  (27, 147, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x69231, 2⟩, ⟨2, 2, 0xb, 3⟩]),
  (28, 45, [⟨0, 39, 0x777382, 3⟩, ⟨40, 154, 0x797722, 3⟩]),
  (28, 147, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x6dd71, 2⟩]),
  (29, 146, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb6b21, 3⟩, ⟨2, 2, 0xb2171, 3⟩]),
  (30, 44, [⟨0, 46, 0x777382, 3⟩, ⟨47, 155, 0x797722, 3⟩]),
  (30, 73, [⟨0, 73, 0x317972, 3⟩, ⟨74, 111, 0x317962, 3⟩]),
  (30, 88, [⟨0, 2, 0x77382, 3⟩, ⟨3, 89, 0x79722, 3⟩]),
  (31, 87, [⟨0, 6, 0x77382, 3⟩, ⟨7, 90, 0x79722, 3⟩]),
  (31, 146, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb6812, 3⟩]),
  (32, 43, [⟨0, 53, 0x777382, 3⟩, ⟨54, 155, 0x797722, 3⟩]),
  (32, 70, [⟨0, 70, 0x317972, 3⟩, ⟨71, 115, 0x317962, 3⟩]),
  (32, 86, [⟨0, 10, 0x77382, 3⟩, ⟨11, 91, 0x79722, 3⟩]),
  (32, 145, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x689e3, 2⟩, ⟨2, 2, 0x6611, 2⟩])
]
set_option maxHeartbeats 0 in
theorem depth472ShortRows48_checked :
    depth472ShortRows48.all (fun (a, b, intervals) => rowIntervalCover 472 a b 6 intervals) = true := by decide +kernel

def depth472ShortRows72 : List (ℕ × ℕ × List RowIntervalSequence) := [
  (32, 146, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb, 3⟩]),
  (33, 85, [⟨0, 14, 0x77382, 3⟩, ⟨15, 92, 0x79722, 3⟩]),
  (33, 145, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x111861, 1⟩, ⟨2, 2, 0xb, 3⟩]),
  (34, 42, [⟨0, 60, 0x777382, 3⟩, ⟨61, 156, 0x797722, 3⟩]),
  (34, 46, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xbb331, 3⟩, ⟨2, 150, 0x116441, 1⟩]),
  (34, 67, [⟨0, 67, 0x317972, 3⟩, ⟨68, 118, 0x317962, 3⟩]),
  (34, 84, [⟨0, 18, 0x77382, 3⟩, ⟨19, 93, 0x79722, 3⟩]),
  (34, 100, [⟨0, 34, 0x33792, 3⟩, ⟨35, 69, 0x38362, 3⟩]),
  (34, 145, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb6812, 3⟩]),
  (35, 83, [⟨0, 22, 0x77382, 3⟩, ⟨23, 94, 0x79722, 3⟩]),
  (35, 96, [⟨0, 35, 0x33792, 3⟩, ⟨36, 74, 0x38362, 3⟩]),
  (35, 144, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x7161, 3⟩, ⟨2, 2, 0x66b12, 2⟩]),
  (36, 41, [⟨0, 67, 0x777382, 3⟩, ⟨68, 156, 0x797722, 3⟩]),
  (36, 82, [⟨0, 26, 0x77382, 3⟩, ⟨27, 95, 0x79722, 3⟩]),
  (37, 54, [⟨0, 3, 0x773482, 3⟩, ⟨4, 136, 0x797242, 3⟩]),
  (37, 81, [⟨0, 30, 0x77382, 3⟩, ⟨31, 96, 0x79722, 3⟩]),
  (37, 88, [⟨0, 37, 0x33792, 3⟩, ⟨38, 85, 0x38362, 3⟩]),
  (37, 108, [⟨0, 3, 0x76382, 3⟩, ⟨4, 55, 0x79422, 3⟩]),
  (37, 144, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x7e32, 3⟩]),
  (38, 40, [⟨0, 74, 0x777382, 3⟩, ⟨75, 157, 0x797722, 3⟩]),
  (38, 61, [⟨0, 61, 0x317972, 3⟩, ⟨62, 122, 0x317962, 3⟩, ⟨123, 125, 0x732962, 3⟩]),
  (38, 80, [⟨0, 34, 0x77382, 3⟩, ⟨35, 97, 0x79722, 3⟩]),
  (38, 84, [⟨0, 38, 0x33792, 3⟩, ⟨39, 91, 0x38362, 3⟩]),
  (38, 143, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x267d3, 2⟩, ⟨2, 2, 0x64611, 2⟩])
]
set_option maxHeartbeats 0 in
theorem depth472ShortRows72_checked :
    depth472ShortRows72.all (fun (a, b, intervals) => rowIntervalCover 472 a b 6 intervals) = true := by decide +kernel

def depth472ShortRows96 : List (ℕ × ℕ × List RowIntervalSequence) := [
  (39, 79, [⟨0, 38, 0x77382, 3⟩, ⟨39, 98, 0x73862, 3⟩]),
  (39, 80, [⟨0, 39, 0x33792, 3⟩, ⟨40, 96, 0x38362, 3⟩]),
  (40, 58, [⟨0, 58, 0x317972, 3⟩, ⟨59, 116, 0x317962, 3⟩, ⟨117, 129, 0x732962, 3⟩]),
  (40, 76, [⟨0, 40, 0x33792, 3⟩, ⟨41, 102, 0x38362, 3⟩]),
  (40, 78, [⟨0, 42, 0x77382, 3⟩, ⟨43, 99, 0x73862, 3⟩]),
  (40, 79, [⟨0, 40, 0x773861, 3⟩, ⟨41, 97, 0x797621, 3⟩]),
  (40, 104, [⟨0, 16, 0x76382, 3⟩, ⟨17, 60, 0x79422, 3⟩]),
  (40, 143, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb6812, 3⟩]),
  (41, 72, [⟨0, 41, 0x33792, 3⟩, ⟨42, 107, 0x38362, 3⟩]),
  (41, 77, [⟨0, 46, 0x77382, 3⟩, ⟨47, 100, 0x73862, 3⟩]),
  (41, 142, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x26832, 2⟩, ⟨2, 2, 0x3431, 3⟩]),
  (41, 143, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb, 3⟩]),
  (42, 55, [⟨0, 55, 0x317972, 3⟩, ⟨56, 110, 0x317962, 3⟩, ⟨111, 132, 0x732962, 3⟩]),
  (42, 68, [⟨0, 42, 0x33792, 3⟩, ⟨43, 113, 0x38362, 3⟩]),
  (42, 76, [⟨0, 50, 0x77382, 3⟩, ⟨51, 101, 0x73862, 3⟩]),
  (42, 80, [⟨0, 42, 0x773861, 3⟩, ⟨43, 95, 0x797621, 3⟩]),
  (43, 50, [⟨0, 29, 0x773482, 3⟩, ⟨30, 139, 0x797242, 3⟩]),
  (43, 64, [⟨0, 43, 0x33792, 3⟩, ⟨44, 118, 0x38362, 3⟩]),
  (43, 75, [⟨0, 54, 0x77382, 3⟩, ⟨55, 102, 0x73862, 3⟩]),
  (43, 100, [⟨0, 29, 0x76382, 3⟩, ⟨30, 64, 0x79422, 3⟩]),
  (43, 142, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb6812, 3⟩]),
  (44, 60, [⟨0, 44, 0x33792, 3⟩, ⟨45, 124, 0x38362, 3⟩]),
  (44, 74, [⟨0, 58, 0x77382, 3⟩, ⟨59, 103, 0x73862, 3⟩]),
  (44, 81, [⟨0, 44, 0x773861, 3⟩, ⟨45, 92, 0x797621, 3⟩])
]
set_option maxHeartbeats 0 in
theorem depth472ShortRows96_checked :
    depth472ShortRows96.all (fun (a, b, intervals) => rowIntervalCover 472 a b 6 intervals) = true := by decide +kernel

def depth472ShortRows120 : List (ℕ × ℕ × List RowIntervalSequence) := [
  (44, 141, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x7db2, 3⟩, ⟨2, 2, 0x799631, 3⟩]),
  (44, 142, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb, 3⟩]),
  (45, 56, [⟨0, 45, 0x33792, 3⟩, ⟨46, 129, 0x38362, 3⟩]),
  (45, 73, [⟨0, 62, 0x77382, 3⟩, ⟨63, 104, 0x73862, 3⟩]),
  (45, 141, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x7db2, 3⟩, ⟨2, 2, 0xb, 3⟩]),
  (46, 48, [⟨0, 42, 0x773482, 3⟩, ⟨43, 141, 0x797242, 3⟩]),
  (46, 49, [⟨0, 49, 0x317972, 3⟩, ⟨50, 98, 0x317962, 3⟩, ⟨99, 139, 0x732962, 3⟩]),
  (46, 52, [⟨0, 46, 0x33792, 3⟩, ⟨47, 135, 0x38362, 3⟩]),
  (46, 72, [⟨0, 66, 0x77382, 3⟩, ⟨67, 105, 0x73862, 3⟩]),
  (46, 96, [⟨0, 42, 0x76382, 3⟩, ⟨43, 69, 0x79422, 3⟩]),
  (47, 48, [⟨0, 47, 0x33792, 3⟩, ⟨48, 140, 0x38362, 3⟩]),
  (47, 71, [⟨0, 70, 0x77382, 3⟩, ⟨71, 106, 0x73862, 3⟩]),
  (47, 140, [⟨0, 0, 0x6, 2⟩, ⟨1, 2, 0x383422, 3⟩]),
  (48, 70, [⟨0, 74, 0x77382, 3⟩, ⟨75, 107, 0x73862, 3⟩]),
  (48, 83, [⟨0, 48, 0x773861, 3⟩, ⟨49, 87, 0x797621, 3⟩]),
  (49, 69, [⟨0, 78, 0x77382, 3⟩, ⟨79, 108, 0x73862, 3⟩]),
  (49, 92, [⟨0, 9, 0x74382, 3⟩, ⟨10, 55, 0x76382, 3⟩, ⟨56, 73, 0x79422, 3⟩]),
  (49, 140, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb6812, 3⟩]),
  (50, 68, [⟨0, 82, 0x77382, 3⟩, ⟨83, 109, 0x73862, 3⟩]),
  (50, 84, [⟨0, 50, 0x773861, 3⟩, ⟨51, 85, 0x797621, 3⟩]),
  (50, 139, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb7d3, 3⟩, ⟨2, 2, 0x66d3, 2⟩]),
  (51, 67, [⟨0, 86, 0x77382, 3⟩, ⟨87, 110, 0x73862, 3⟩]),
  (51, 139, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x62282, 2⟩, ⟨2, 2, 0xb, 3⟩]),
  (52, 66, [⟨0, 90, 0x77382, 3⟩, ⟨91, 111, 0x73862, 3⟩])
]
set_option maxHeartbeats 0 in
theorem depth472ShortRows120_checked :
    depth472ShortRows120.all (fun (a, b, intervals) => rowIntervalCover 472 a b 6 intervals) = true := by decide +kernel

def depth472ShortRows144 : List (ℕ × ℕ × List RowIntervalSequence) := [
  (52, 85, [⟨0, 52, 0x773861, 3⟩, ⟨53, 82, 0x797621, 3⟩]),
  (52, 88, [⟨0, 24, 0x74382, 3⟩, ⟨25, 68, 0x76382, 3⟩, ⟨69, 78, 0x79422, 3⟩]),
  (52, 139, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb6812, 3⟩]),
  (53, 65, [⟨0, 94, 0x77382, 3⟩, ⟨95, 112, 0x73862, 3⟩]),
  (53, 105, [⟨0, 1, 0x736681, 3⟩, ⟨2, 52, 0x794421, 3⟩]),
  (53, 138, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xbb2431, 3⟩, ⟨2, 2, 0xbcc31, 3⟩]),
  (53, 139, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb, 3⟩]),
  (54, 64, [⟨0, 98, 0x77382, 3⟩, ⟨99, 113, 0x73862, 3⟩]),
  (54, 86, [⟨0, 54, 0x773861, 3⟩, ⟨55, 80, 0x797621, 3⟩]),
  (55, 63, [⟨0, 102, 0x77382, 3⟩, ⟨103, 114, 0x73862, 3⟩]),
  (55, 84, [⟨0, 39, 0x74382, 3⟩, ⟨40, 81, 0x76382, 3⟩, ⟨82, 82, 0x79422, 3⟩]),
  (55, 91, [⟨0, 19, 0x776381, 3⟩, ⟨20, 72, 0x797421, 3⟩]),
  (55, 138, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x6161, 2⟩]),
  (56, 62, [⟨0, 106, 0x77382, 3⟩, ⟨107, 115, 0x73862, 3⟩]),
  (56, 87, [⟨0, 56, 0x773861, 3⟩, ⟨57, 77, 0x797621, 3⟩]),
  (56, 137, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x34c32, 3⟩, ⟨2, 2, 0x6921, 2⟩]),
  (56, 138, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb, 3⟩]),
  (57, 61, [⟨0, 110, 0x77382, 3⟩, ⟨111, 116, 0x73862, 3⟩]),
  (58, 60, [⟨0, 114, 0x77382, 3⟩, ⟨115, 117, 0x73862, 3⟩]),
  (58, 80, [⟨0, 54, 0x74382, 3⟩, ⟨55, 87, 0x76382, 3⟩]),
  (58, 88, [⟨0, 58, 0x773861, 3⟩, ⟨59, 75, 0x797621, 3⟩]),
  (58, 106, [⟨0, 10, 0x736681, 3⟩, ⟨11, 48, 0x794421, 3⟩]),
  (58, 137, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x77971, 3⟩]),
  (61, 76, [⟨0, 69, 0x74382, 3⟩, ⟨70, 91, 0x76382, 3⟩])
]
set_option maxHeartbeats 0 in
theorem depth472ShortRows144_checked :
    depth472ShortRows144.all (fun (a, b, intervals) => rowIntervalCover 472 a b 6 intervals) = true := by decide +kernel

def depth472ShortRows168 : List (ℕ × ℕ × List RowIntervalSequence) := [
  (61, 136, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x3382, 3⟩]),
  (62, 94, [⟨0, 30, 0x776381, 3⟩, ⟨31, 64, 0x797421, 3⟩]),
  (62, 135, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x77171, 3⟩, ⟨2, 2, 0xbb6961, 3⟩]),
  (62, 136, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb, 3⟩]),
  (63, 107, [⟨0, 19, 0x736681, 3⟩, ⟨20, 44, 0x794421, 3⟩]),
  (63, 133, [⟨0, 3, 0x121741, 1⟩, ⟨4, 4, 0xbe3241, 3⟩, ⟨5, 5, 0xb, 3⟩]),
  (63, 135, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xbb6141, 3⟩, ⟨2, 2, 0xb, 3⟩]),
  (64, 135, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb6812, 3⟩]),
  (65, 134, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x761, 3⟩, ⟨2, 2, 0xbd71, 3⟩]),
  (66, 134, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb217, 3⟩, ⟨2, 2, 0xb, 3⟩]),
  (67, 68, [⟨0, 99, 0x74382, 3⟩, ⟨100, 100, 0xb71, 3⟩]),
  (67, 100, [⟨0, 0, 0x6, 2⟩, ⟨1, 52, 0x383242, 3⟩]),
  (68, 133, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb316, 3⟩, ⟨2, 2, 0x31, 3⟩]),
  (69, 97, [⟨0, 41, 0x776381, 3⟩, ⟨42, 56, 0x797421, 3⟩]),
  (69, 133, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xbd3, 3⟩, ⟨2, 2, 0xb, 3⟩]),
  (70, 126, [⟨0, 10, 0x16431, 1⟩, ⟨11, 11, 0xbe761, 3⟩, ⟨12, 12, 0xb, 3⟩]),
  (70, 133, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb9342, 3⟩]),
  (71, 132, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x69282, 2⟩, ⟨2, 2, 0x3c341, 3⟩]),
  (71, 133, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb, 3⟩]),
  (72, 116, [⟨0, 24, 0x286d31, 2⟩, ⟨25, 25, 0x3dbe3, 3⟩, ⟨26, 26, 0xb, 3⟩]),
  (74, 131, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xbe341, 3⟩, ⟨2, 2, 0x69761, 2⟩]),
  (75, 131, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x2242, 2⟩, ⟨2, 2, 0xb, 3⟩]),
  (76, 131, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb9342, 3⟩]),
  (77, 131, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb, 3⟩])
]
set_option maxHeartbeats 0 in
theorem depth472ShortRows168_checked :
    depth472ShortRows168.all (fun (a, b, intervals) => rowIntervalCover 472 a b 6 intervals) = true := by decide +kernel

def depth472ShortRows192 : List (ℕ × ℕ × List RowIntervalSequence) := [
  (79, 130, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb9342, 3⟩]),
  (80, 129, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x22c61, 2⟩, ⟨2, 2, 0x79792, 3⟩]),
  (80, 130, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb, 3⟩]),
  (81, 129, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x11871, 1⟩, ⟨2, 2, 0xb, 3⟩]),
  (82, 129, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb9342, 3⟩]),
  (83, 128, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xbc761, 3⟩, ⟨2, 2, 0x2b6c71, 2⟩]),
  (83, 129, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb, 3⟩]),
  (84, 128, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb3eb2, 3⟩, ⟨2, 2, 0xb, 3⟩]),
  (85, 128, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x661, 2⟩]),
  (86, 127, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x341, 3⟩, ⟨2, 2, 0x22b, 2⟩]),
  (87, 127, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x23c61, 2⟩, ⟨2, 2, 0xb, 3⟩]),
  (88, 127, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb9342, 3⟩]),
  (89, 126, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x224761, 2⟩, ⟨2, 2, 0x66d6b1, 2⟩]),
  (89, 127, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb, 3⟩]),
  (91, 126, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb9342, 3⟩]),
  (92, 126, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb, 3⟩]),
  (93, 125, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x28671, 2⟩, ⟨2, 2, 0xb, 3⟩]),
  (94, 125, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x2471, 2⟩]),
  (95, 124, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x13c2, 1⟩, ⟨2, 2, 0x6882, 2⟩]),
  (95, 125, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb, 3⟩]),
  (96, 124, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x7ee3, 3⟩, ⟨2, 2, 0xb, 3⟩]),
  (97, 124, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb9342, 3⟩]),
  (98, 123, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x2b9661, 2⟩, ⟨2, 2, 0x6461, 2⟩]),
  (98, 124, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb, 3⟩])
]
set_option maxHeartbeats 0 in
theorem depth472ShortRows192_checked :
    depth472ShortRows192.all (fun (a, b, intervals) => rowIntervalCover 472 a b 6 intervals) = true := by decide +kernel

def depth472ShortRows216 : List (ℕ × ℕ × List RowIntervalSequence) := [
  (99, 123, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x1882, 1⟩, ⟨2, 2, 0xb, 3⟩]),
  (100, 123, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb9342, 3⟩]),
  (101, 122, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x7761, 3⟩, ⟨2, 2, 0xbd771, 3⟩]),
  (101, 123, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb, 3⟩]),
  (102, 122, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xbee72, 3⟩, ⟨2, 2, 0xb, 3⟩]),
  (104, 121, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb96471, 3⟩, ⟨2, 2, 0x24461, 2⟩]),
  (104, 122, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb, 3⟩]),
  (105, 121, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x14992, 1⟩, ⟨2, 2, 0xb, 3⟩]),
  (106, 121, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x24471, 2⟩]),
  (107, 120, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x11482, 1⟩, ⟨2, 2, 0x34441, 3⟩]),
  (107, 121, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb, 3⟩]),
  (109, 120, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x64661, 2⟩]),
  (110, 119, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x7db1, 3⟩, ⟨2, 2, 0xbb863, 3⟩]),
  (111, 119, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xbe72, 3⟩, ⟨2, 2, 0xb, 3⟩]),
  (112, 119, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0x7ddb1, 3⟩]),
  (113, 119, [⟨0, 0, 0x6, 2⟩, ⟨1, 1, 0xb, 3⟩])
]
set_option maxHeartbeats 0 in
theorem depth472ShortRows216_checked :
    depth472ShortRows216.all (fun (a, b, intervals) => rowIntervalCover 472 a b 6 intervals) = true := by decide +kernel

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


def inferredRowCoverVerified (S a b fuel : ℕ) (paths : List (ℕ × Fin 4)) : Bool :=
  let certs := paths.filterMap fun (packed, emptyVessel) =>
    inferCheckedRowInterval S a b fuel packed emptyVessel
  let width := boundaryRowWidth S a b
  decide (intervalCoverMask width (certs.map fun cert => (cert.low, cert.high)) =
    BitVec.allOnes width)

theorem inferredRowCoverVerified_sound (S a b fuel : ℕ) (paths : List (ℕ × Fin 4))
    (row : (a, b) ∈ boundaryRows S) (index : Fin (boundaryRowWidth S a b))
    (checked : inferredRowCoverVerified S a b fuel paths = true) :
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

theorem depthSixRow_one_156 (index : Fin (boundaryRowWidth 472 1 156)) :
    canEmptyWithin 6 ![1, 156, 156 + index.val, 472 - 1 - 156 - (156 + index.val)] := by
  exact inferredRowCoverVerified_sound 472 1 156 6 [(0x6, 2), (0x62, 2)]
    (by decide) index (by decide)

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem depthSix594_checked : canEmptyCheckFast 6 ![99, 137, 143, 215] = false := by decide +kernel

theorem depthSix594_direct : ¬ diameterAtMost 594 6 := by
  intro upper
  have reached := upper ![99, 137, 143, 215] (by decide)
  have accepts := (canEmptyCheckFast_spec _ _).mpr reached
  rw [depthSix594_checked] at accepts
  contradiction

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthSevenLower : ¬ diameterAtMost 1180 6 := by
  intro upper
  have reached := upper ![278, 282, 301, 319] (by decide)
  have rejected : canEmptyCheckFast 6 ![278, 282, 301, 319] = false := by decide +kernel
  have accepted := (canEmptyCheckFast_spec _ _).mpr reached
  rw [rejected] at accepted
  contradiction

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

def sevenWitnessCheck (n : ℕ) (a b c : ℕ) : Bool :=
  decide (a + b + c ≤ n) && !canEmptyCheckFast 7 ![a, b, c, n - a - b - c]

theorem sevenWitnessCheck_sound {n a b c : ℕ} (h : sevenWitnessCheck n a b c = true) :
    ¬ diameterAtMost n 7 := by
  intro upper
  have check : decide (a + b + c ≤ n) = true ∧
      (!canEmptyCheckFast 7 ![a, b, c, n - a - b - c]) = true := by
    simpa only [sevenWitnessCheck, Bool.and_eq_true] using h
  have bound : a + b + c ≤ n := of_decide_eq_true check.1
  let state : State := ![a, b, c, n - a - b - c]
  have sum : total state = n := by
    simp [state, total, Fin.sum_univ_four]
    omega
  have rejected : Bool.not (canEmptyCheckFast 7 state) = true := check.2
  simp [(canEmptyCheckFast_spec 7 state).mpr (upper state sum)] at rejected

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthSeven1181 : ¬ diameterAtMost 1181 7 :=
  sevenWitnessCheck_sound (n := 1181) (a := 164) (b := 167) (c := 228) (by decide +kernel)

end OMA.S_oeis_a383586
