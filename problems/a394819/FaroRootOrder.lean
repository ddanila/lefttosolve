import FaroRootSelection
import FaroJoinOrdinals
import FaroPackedTableProof

namespace A394819

open OMA.S_oeis_a394819

private theorem lex_append_of_eq_length {left nextLeft : List ℕ}
    (ordered : List.Lex (· < ·) left nextLeft) (sameLength : left.length = nextLeft.length)
    (right nextRight : List ℕ) :
    List.Lex (· < ·) (left ++ right) (nextLeft ++ nextRight) := by
  induction ordered with
  | nil => simp at sameLength
  | rel step => exact .rel step
  | cons _ ih => exact .cons (ih (Nat.succ.inj sameLength))

private theorem lex_map_add {right nextRight : List ℕ}
    (ordered : List.Lex (· < ·) right nextRight) (offset : ℕ) :
    List.Lex (· < ·) (right.map (· + offset)) (nextRight.map (· + offset)) := by
  induction ordered with
  | nil => exact .nil
  | rel step => exact .rel (Nat.add_lt_add_right step offset)
  | cons _ ih => exact .cons ih

/-- At a fixed split, concatenation compares the left words before the right words. -/
theorem canonicalRootOutput_concat_lex {i : ℕ} {left nextLeft right nextRight : List ℕ}
    (sameLength : left.length = nextLeft.length)
    (ordered : List.Lex (· < ·) left nextLeft ∨
      left = nextLeft ∧ List.Lex (· < ·) right nextRight) :
    List.Lex (· < ·) (canonicalRootOutput i false left right)
      (canonicalRootOutput i false nextLeft nextRight) := by
  rcases ordered with hl | ⟨rfl, hr⟩
  · exact lex_append_of_eq_length hl sameLength _ _
  · exact List.Lex.append_left _ (lex_map_add hr i) _

private theorem reversePackedWord (word : List ℕ) (digits : ∀ x ∈ word, x < 16)
    (acc : ℕ) :
    packedLexKey.reverse word.length (packWord word) acc =
      acc * 16^word.length + packWord word.reverse := by
  induction word generalizing acc with
  | nil => simp [packedLexKey.reverse, packWord]
  | cons a tail ih =>
    have ha := digits a (by simp)
    have ht : ∀ x ∈ tail, x < 16 := fun x hx => digits x (by simp [hx])
    have shift : (packWord (a :: tail) >>> 4) = packWord tail := by
      rw [Nat.shiftRight_eq_div_pow]
      change (a + 16 * packWord tail) / 16 = packWord tail
      omega
    have low : packWord (a :: tail) % 16 = a := by
      change (a + 16 * packWord tail) % 16 = a
      omega
    rw [List.length_cons, packedLexKey.reverse, shift, low, ih ht,
      List.reverse_cons, packWord_append, List.length_reverse, pow_succ]
    simp only [packWord, Nat.mul_zero, Nat.add_zero]
    ring

private theorem packReverse_lt_of_lex {left right : List ℕ}
    (ordered : List.Lex (· < ·) left right) (sameLength : left.length = right.length)
    (digits : ∀ x ∈ left, x < 16) :
    packWord left.reverse < packWord right.reverse := by
  induction ordered with
  | nil => simp at sameLength
  | @rel a left b right h =>
    have lengths : left.length = right.length := Nat.succ.inj sameLength
    have bound := packWord_bound (word := left.reverse)
      (fun x hx => digits x (List.mem_cons_of_mem _ (List.mem_reverse.mp hx)))
    rw [List.length_reverse] at bound
    have next : (a + 1) * 16^left.length ≤ b * 16^left.length :=
      Nat.mul_le_mul_right _ h
    simp only [List.reverse_cons, packWord_append, List.length_reverse,
      packWord, Nat.mul_zero, Nat.add_zero] at *
    rw [← lengths]
    rw [Nat.add_mul, Nat.one_mul] at next
    rw [Nat.mul_comm (16^left.length) a, Nat.mul_comm (16^left.length) b]
    omega
  | @cons a left right _ ih =>
    have lengths : left.length = right.length := Nat.succ.inj sameLength
    have smaller := ih lengths (fun x hx => digits x (by simp [hx]))
    simp only [List.reverse_cons, packWord_append, List.length_reverse,
      packWord, Nat.mul_zero, Nat.add_zero] at *
    rw [← lengths]
    exact Nat.add_lt_add_right smaller _

/-- Reversing fixed-width base-16 digits turns lexicographic order into numeric order. -/
theorem packedLexKey_lt_of_lex {left right : List ℕ}
    (ordered : List.Lex (· < ·) left right) (sameLength : left.length = right.length)
    (leftDigits : ∀ x ∈ left, x < 16) (rightDigits : ∀ x ∈ right, x < 16) :
    packedLexKey left.length (packWord left) < packedLexKey right.length (packWord right) := by
  simpa only [packedLexKey, reversePackedWord _ leftDigits, reversePackedWord _ rightDigits,
    Nat.zero_mul, Nat.zero_add] using packReverse_lt_of_lex ordered sameLength leftDigits

/-- A checked comparison of equally long packed words also gives
lexicographic order of the decoded words. -/
theorem lex_of_packedLexKey_lt {left right : List ℕ}
    (sameLength : left.length = right.length)
    (leftDigits : ∀ x ∈ left, x < 16) (rightDigits : ∀ x ∈ right, x < 16)
    (ordered : packedLexKey left.length (packWord left) <
      packedLexKey right.length (packWord right)) :
    List.Lex (· < ·) left right := by
  by_contra notOrdered
  have notReverse : ¬ List.Lex (· < ·) right left := fun h =>
    (Nat.not_lt_of_ge ordered.le) (packedLexKey_lt_of_lex h sameLength.symm rightDigits leftDigits)
  obtain rfl := Std.Trichotomous.trichotomous left right notOrdered notReverse
  exact (Nat.lt_irrefl _) ordered

/-- Keeping one operand's labels preserves their order of first appearance,
including a comparison with a label that has yet to appear. -/
theorem idxOf_lt_of_filter_idxOf_lt (keep : ℕ → Bool) {a b : ℕ}
    (keepB : keep b = true) (seen : List ℕ)
    (ordered : (seen.filter keep).idxOf a < (seen.filter keep).idxOf b) :
    seen.idxOf a < seen.idxOf b := by
  induction seen with
  | nil => simp at ordered
  | cons head tail ih =>
    have different : a ≠ b := by
      intro same
      subst b
      exact (Nat.lt_irrefl _) ordered
    by_cases ha : head = a
    · subst head
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ different]
      exact Nat.zero_lt_succ _
    by_cases hb : head = b
    · subst head
      simp [keepB] at ordered
    rw [List.idxOf_cons_ne _ ha, List.idxOf_cons_ne _ hb]
    apply Nat.succ_lt_succ
    apply ih
    cases kept : keep head with
    | false => simpa [List.filter_cons, kept] using ordered
    | true =>
      simpa [List.filter_cons, kept, List.idxOf_cons_ne _ ha, List.idxOf_cons_ne _ hb] using ordered

/-- The first difference can be checked using only its operand's part
of the shared interleaved prefix. -/
theorem canonicalSequential_lex_at_filtered_difference (keep : ℕ → Bool)
    (pre suffix nextSuffix : List ℕ) {a b : ℕ} (keepB : keep b = true)
    (ordered : (pre.filter keep).eraseDups.idxOf a < (pre.filter keep).eraseDups.idxOf b) :
    List.Lex (· < ·) (canonicalSequential (pre ++ a :: suffix))
      (canonicalSequential (pre ++ b :: nextSuffix)) := by
  apply canonicalSequential_lex_at_difference
  apply idxOf_lt_of_filter_idxOf_lt keep keepB
  simpa only [eraseDups_filter_labels] using ordered

/-- Equal operand tags and a fixed complementary operand lift a common
prefix with two next labels to the two full interleavings. -/
theorem interleaving_first_difference (keep : ℕ → Bool)
    {left right operandPre tail nextTail : List ℕ} {a b : ℕ}
    (tags : left.map keep = right.map keep)
    (fixed : left.filter (fun x => !keep x) = right.filter (fun x => !keep x))
    (projectLeft : left.filter keep = operandPre ++ a :: tail)
    (projectRight : right.filter keep = operandPre ++ b :: nextTail) :
    ∃ pre rest nextRest, left = pre ++ a :: rest ∧ right = pre ++ b :: nextRest ∧
      pre.filter keep = operandPre ∧ keep b = true := by
  induction left generalizing right operandPre with
  | nil =>
    have lengthEq := congrArg List.length projectLeft
    simp at lengthEq
  | cons x xs ih =>
    cases right with
    | nil => simp at tags
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at tags
      obtain ⟨sameTag, sameTags⟩ := tags
      cases hx : keep x with
      | false =>
        have hy : keep y = false := sameTag.symm.trans hx
        simp only [List.filter_cons, hx, hy, Bool.not_false, if_true, List.cons.injEq] at fixed
        obtain ⟨rfl, sameFixed⟩ := fixed
        simp only [List.filter_cons, hx, Bool.false_eq_true, if_false] at projectLeft projectRight
        obtain ⟨pre, rest, nextRest, hl, hr, hp, hb⟩ :=
          ih sameTags sameFixed projectLeft projectRight
        exact ⟨x :: pre, rest, nextRest, congrArg (x :: ·) hl, congrArg (x :: ·) hr,
          by simp [hx, hp], hb⟩
      | true =>
        have hy : keep y = true := sameTag.symm.trans hx
        simp only [List.filter_cons, hx, hy, Bool.not_true, Bool.false_eq_true, if_false] at fixed
        simp only [List.filter_cons, hx, hy, if_true] at projectLeft projectRight
        cases operandPre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at projectLeft projectRight
          obtain ⟨rfl, _⟩ := projectLeft
          obtain ⟨rfl, _⟩ := projectRight
          exact ⟨[], xs, ys, rfl, rfl, rfl, hy⟩
        | cons z zs =>
          simp only [List.cons_append, List.cons.injEq] at projectLeft projectRight
          obtain ⟨rfl, pl⟩ := projectLeft
          obtain ⟨rfl, pr⟩ := projectRight
          obtain ⟨pre, rest, nextRest, hl, hr, hp, hb⟩ := ih sameTags fixed pl pr
          exact ⟨y :: pre, rest, nextRest, congrArg (y :: ·) hl, congrArg (y :: ·) hr,
            by simp [hy, hp], hb⟩

/-- Normalized interleavings can be ordered by the first differing
label of one operand when the other operand is fixed. -/
theorem canonicalSequential_interleaving_lex (keep : ℕ → Bool)
    {left right operandPre tail nextTail : List ℕ} {a b : ℕ}
    (tags : left.map keep = right.map keep)
    (fixed : left.filter (fun x => !keep x) = right.filter (fun x => !keep x))
    (projectLeft : left.filter keep = operandPre ++ a :: tail)
    (projectRight : right.filter keep = operandPre ++ b :: nextTail)
    (ordered : operandPre.eraseDups.idxOf a < operandPre.eraseDups.idxOf b) :
    List.Lex (· < ·) (canonicalSequential left) (canonicalSequential right) := by
  obtain ⟨pre, rest, nextRest, rfl, rfl, projectedPre, keepB⟩ :=
    interleaving_first_difference keep tags fixed projectLeft projectRight
  apply canonicalSequential_lex_at_filtered_difference keep pre rest nextRest keepB
  simpa only [projectedPre] using ordered

/-- The shuffle positions depend on the lengths and operand tags only. -/
theorem faro_map_tags_eq (keep : ℕ → Bool) (left right nextLeft nextRight : List ℕ)
    (leftTags : left.map keep = nextLeft.map keep)
    (rightTags : right.map keep = nextRight.map keep) :
    (faro left right).map keep = (faro nextLeft nextRight).map keep := by
  let encode (tag : Bool) : ℕ := if tag then 1 else 0
  have mapped (word : List ℕ) :
      ((word.map (encode ∘ keep)).map (· == 1)) = word.map keep := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro a _
    cases h : keep a <;> simp [encode, h]
  rw [← mapped (faro left right), ← mapped (faro nextLeft nextRight),
    map_faro (encode ∘ keep) left right, map_faro (encode ∘ keep) nextLeft nextRight]
  simp only [← List.map_map, leftTags, rightTags]

/-- Filtering a Faro shuffle by a tag that separates the inputs
recovers both operands in order. -/
theorem faro_filter_operands (keep : ℕ → Bool) (left right : List ℕ)
    (leftPos : 0 < left.length) (rightPos : 0 < right.length)
    (divides : left.length ∣ right.length ∨ right.length ∣ left.length)
    (leftKeep : ∀ a ∈ left, keep a = true)
    (rightDrop : ∀ a ∈ right, keep a = false) :
    (faro left right).filter keep = left ∧
      (faro left right).filter (fun a => !keep a) = right := by
  constructor
  · rw [(faro_filter left right leftPos rightPos divides keep).1
      (List.filter_eq_nil_iff.mpr (fun a ha => by simp [rightDrop a ha]))]
    exact List.filter_eq_self.mpr leftKeep
  · let drop (a : ℕ) := !keep a
    have leftDrop : left.filter drop = [] := List.filter_eq_nil_iff.mpr
      (fun a ha => by simp [drop, leftKeep a ha])
    rw [(faro_filter left right leftPos rightPos divides drop).2 leftDrop]
    exact List.filter_eq_self.mpr (fun a ha => by simp [drop, rightDrop a ha])

private theorem lex_first_difference {left right : List ℕ}
    (ordered : List.Lex (· < ·) left right) (sameLength : left.length = right.length) :
    ∃ pre a b rest nextRest, left = pre ++ a :: rest ∧
      right = pre ++ b :: nextRest ∧ a < b := by
  induction ordered with
  | nil => simp at sameLength
  | @rel a left b right h => exact ⟨[], a, b, left, right, rfl, rfl, h⟩
  | @cons a left right _ ih =>
    obtain ⟨pre, x, y, rest, nextRest, hl, hr, h⟩ := ih (Nat.succ.inj sameLength)
    exact ⟨a :: pre, x, y, rest, nextRest, congrArg (a :: ·) hl, congrArg (a :: ·) hr, h⟩

/-- With the right operand fixed, Faro and normalization preserve
strict lexicographic order on equal-length canonical left operands. -/
theorem canonical_faro_left_lex (keep : ℕ → Bool) {left nextLeft right : List ℕ}
    (leftPos : 0 < left.length) (rightPos : 0 < right.length)
    (divides : left.length ∣ right.length ∨ right.length ∣ left.length)
    (sameLength : left.length = nextLeft.length)
    (leftKeep : ∀ a ∈ left, keep a = true)
    (nextLeftKeep : ∀ a ∈ nextLeft, keep a = true)
    (rightDrop : ∀ a ∈ right, keep a = false)
    (leftCanonical : canonical left = left) (nextCanonical : canonical nextLeft = nextLeft)
    (ordered : List.Lex (· < ·) left nextLeft) :
    List.Lex (· < ·) (canonical (faro left right)) (canonical (faro nextLeft right)) := by
  have leftTags : left.map keep = nextLeft.map keep := by
    rw [List.map_eq_replicate_iff.mpr leftKeep, List.map_eq_replicate_iff.mpr nextLeftKeep, sameLength]
  have tags := faro_map_tags_eq keep left right nextLeft right leftTags rfl
  obtain ⟨projectLeft, fixedLeft⟩ :=
    faro_filter_operands keep left right leftPos rightPos divides leftKeep rightDrop
  obtain ⟨projectNext, fixedNext⟩ :=
    faro_filter_operands keep nextLeft right (sameLength ▸ leftPos) rightPos
      (sameLength ▸ divides) nextLeftKeep rightDrop
  obtain ⟨pre, a, b, rest, nextRest, hl, hn, smaller⟩ := lex_first_difference ordered sameLength
  have ra := canonical_next_eq_prefix_idxOf pre rest a (hl ▸ leftCanonical)
  have rb := canonical_next_eq_prefix_idxOf pre nextRest b (hn ▸ nextCanonical)
  simp only [← canonicalSequential_eq]
  exact canonicalSequential_interleaving_lex keep tags (fixedLeft.trans fixedNext.symm)
    (projectLeft.trans hl) (projectNext.trans hn) (by simpa only [ra, rb] using smaller)

/-- With the left operand fixed, Faro and normalization preserve
the order of canonical right operands after shifting their labels. -/
theorem canonical_faro_right_shift_lex {i : ℕ} {left right nextRight : List ℕ}
    (leftPos : 0 < left.length) (rightPos : 0 < right.length)
    (divides : left.length ∣ right.length ∨ right.length ∣ left.length)
    (sameLength : right.length = nextRight.length)
    (leftBound : ∀ a ∈ left, a < i)
    (rightCanonical : canonical right = right) (nextCanonical : canonical nextRight = nextRight)
    (ordered : List.Lex (· < ·) right nextRight) :
    List.Lex (· < ·) (canonical (faro left (right.map (· + i))))
      (canonical (faro left (nextRight.map (· + i)))) := by
  let shift (a : ℕ) := a + i
  let leftTag (a : ℕ) := decide (a < i)
  have leftKeep (a) (ha : a ∈ left) : leftTag a = true :=
    decide_eq_true (leftBound a ha)
  have shiftedDrop (word : List ℕ) (a) (ha : a ∈ word.map shift) : leftTag a = false := by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact decide_eq_false (show ¬ b + i < i by omega)
  have shiftedLengths : (right.map shift).length = (nextRight.map shift).length := by
    simpa using sameLength
  have shiftedTags (word : List ℕ) :
      (word.map shift).map (fun a => !leftTag a) =
        List.replicate (word.map shift).length true := by
    exact List.map_eq_replicate_iff.mpr (fun a ha => by simp [shiftedDrop word a ha])
  have tags : (faro left (right.map shift)).map (fun a => !leftTag a) =
      (faro left (nextRight.map shift)).map (fun a => !leftTag a) := by
    apply faro_map_tags_eq _ _ _ _ _ rfl
    rw [shiftedTags right, shiftedTags nextRight, shiftedLengths]
  obtain ⟨fixed, project⟩ := faro_filter_operands leftTag left (right.map shift)
    leftPos (by simpa using rightPos) (by simpa using divides) leftKeep (shiftedDrop right)
  obtain ⟨fixedNext, projectNext⟩ := faro_filter_operands leftTag left (nextRight.map shift)
    leftPos (by simpa [← sameLength] using rightPos)
    (by simpa [← sameLength] using divides) leftKeep (shiftedDrop nextRight)
  obtain ⟨pre, a, b, rest, nextRest, hr, hn, smaller⟩ := lex_first_difference ordered sameLength
  have ra := canonical_next_eq_prefix_idxOf pre rest a (hr ▸ rightCanonical)
  have rb := canonical_next_eq_prefix_idxOf pre nextRest b (hn ▸ nextCanonical)
  have shiftInj : Function.Injective shift := fun _ _ h => Nat.add_right_cancel h
  simp only [← canonicalSequential_eq]
  apply canonicalSequential_interleaving_lex (fun x => !leftTag x) tags
    (by simpa using fixed.trans fixedNext.symm)
    (by simpa only [hr, List.map_append, List.map_cons] using project)
    (by simpa only [hn, List.map_append, List.map_cons] using projectNext)
  simpa only [eraseDups_idxOf_map shift shiftInj, ra, rb] using smaller

/-- A root comparison can use child order at a common split. A shuffle
requires one unchanged operand, while concatenation compares left first. -/
theorem canonicalRootOutput_lex_of_children {width i j : ℕ}
    (hw : 0 < width) (hi : 0 < i) (hj : 0 < j)
    (shuffle : Bool) (allowed : shuffle = true → i ∣ j ∨ j ∣ i)
    {left nextLeft right nextRight : List ℕ}
    (hl : left ∈ canonicalFullWords i width) (hnl : nextLeft ∈ canonicalFullWords i width)
    (hr : right ∈ canonicalFullWords j width) (hnr : nextRight ∈ canonicalFullWords j width)
    (ordered : (List.Lex (· < ·) left nextLeft ∧ (shuffle = false ∨ right = nextRight)) ∨
      (left = nextLeft ∧ List.Lex (· < ·) right nextRight)) :
    List.Lex (· < ·) (canonicalRootOutput i shuffle left right)
      (canonicalRootOutput i shuffle nextLeft nextRight) := by
  have leftLength := fullLabelWords_length hw hl.1
  have nextLeftLength := fullLabelWords_length hw hnl.1
  have rightLength := fullLabelWords_length hw hr.1
  have nextRightLength := fullLabelWords_length hw hnr.1
  cases shuffle
  · exact canonicalRootOutput_concat_lex (leftLength.trans nextLeftLength.symm)
      (ordered.imp And.left id)
  · have divides : left.length ∣ right.length ∨ right.length ∣ left.length := by
      rw [leftLength, rightLength, Nat.mul_dvd_mul_iff_right hw, Nat.mul_dvd_mul_iff_right hw]
      exact allowed rfl
    have leftPos := leftLength ▸ (Nat.mul_pos hi hw : 0 < i * width)
    have rightPos := rightLength ▸ (Nat.mul_pos hj hw : 0 < j * width)
    have leftBound : ∀ a ∈ left, a < i := fun a ha => generated_label_lt hw hl.1.1 ha
    simp only [canonicalRootOutput, if_true, canonicalSequential_eq, faroSequential_eq]
    rcases ordered with ⟨lex, h | rfl⟩ | ⟨rfl, lex⟩
    · contradiction
    · let keep (a : ℕ) := decide (a < i)
      have shiftedDrop (a) (ha : a ∈ right.map (· + i)) : keep a = false := by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
        exact decide_eq_false (show ¬ b + i < i by omega)
      exact canonical_faro_left_lex keep leftPos (by simpa using rightPos)
        (by simpa using divides) (leftLength.trans nextLeftLength.symm)
        (fun a ha => decide_eq_true (leftBound a ha))
        (fun a ha => decide_eq_true (generated_label_lt hw hnl.1.1 ha))
        shiftedDrop hl.2 hnl.2 lex
    · exact canonical_faro_right_shift_lex leftPos rightPos divides
        (rightLength.trans nextRightLength.symm) leftBound hr.2 hnr.2 lex

/-- Decode the packed join entry for the same root operation used by
the word-level ordering shortcut. -/
theorem packedJoin_root_entry_eq {width i j : ℕ}
    (hw : 0 < width) (hi : 0 < i) (hj : 0 < j) (blocksBound : i + j ≤ 16)
    (shuffle : Bool) (allowed : shuffle = true → i ∣ j ∨ j ∣ i)
    {left right : List ℕ}
    (hl : left ∈ canonicalFullWords i width) (hr : right ∈ canonicalFullWords j width) :
    (packedJoin width i j (packWord left) (packWord right))[if shuffle then 1 else 0]! =
      packWord (canonicalRootOutput i shuffle left right) := by
  have leftDigits (a) (ha : a ∈ left) : a < 16 := by
    have h := generated_label_lt hw hl.1.1 ha
    omega
  have shiftedDigits (a) (ha : a ∈ right) : a + i < 16 := by
    have h := generated_label_lt hw hr.1.1 ha
    omega
  rw [packedJoin_eq width i j hw hi hj left right (fullLabelWords_length hw hl.1)
    (fullLabelWords_length hw hr.1) leftDigits shiftedDigits]
  cases shuffle
  · by_cases hd : i ∣ j ∨ j ∣ i <;> simp [joinPatterns, canonicalRootOutput, hd]
  · simp [joinPatterns, canonicalRootOutput, allowed rfl, canonicalSequential_eq, faroSequential_eq]

private theorem canonicalRootOutput_mem {width i j : ℕ} (hw : 0 < width)
    (shuffle : Bool) (allowed : shuffle = true → i ∣ j ∨ j ∣ i)
    {left right : List ℕ} (hl : left ∈ canonicalFullWords i width)
    (hr : right ∈ canonicalFullWords j width) :
    canonicalRootOutput i shuffle left right ∈ canonicalFullWords (i + j) width := by
  apply joinPatterns_canonicalFullWords hw hl hr
  cases shuffle
  · by_cases hd : i ∣ j ∨ j ∣ i <;> simp [canonicalRootOutput, joinPatterns, hd]
  · simp [canonicalRootOutput, joinPatterns, allowed rfl, canonicalSequential_eq, faroSequential_eq]

/-- The child-order shortcut certifies the comparison used for packed root keys. -/
theorem packedJoin_root_lt_of_children {width i j : ℕ}
    (hw : 0 < width) (hi : 0 < i) (hj : 0 < j) (blocksBound : i + j ≤ 16)
    (shuffle : Bool) (allowed : shuffle = true → i ∣ j ∨ j ∣ i)
    {left nextLeft right nextRight : List ℕ}
    (hl : left ∈ canonicalFullWords i width) (hnl : nextLeft ∈ canonicalFullWords i width)
    (hr : right ∈ canonicalFullWords j width) (hnr : nextRight ∈ canonicalFullWords j width)
    (ordered : (List.Lex (· < ·) left nextLeft ∧ (shuffle = false ∨ right = nextRight)) ∨
      (left = nextLeft ∧ List.Lex (· < ·) right nextRight)) :
    packedLexKey ((i + j) * width)
        (packedJoin width i j (packWord left) (packWord right))[if shuffle then 1 else 0]! <
      packedLexKey ((i + j) * width)
        (packedJoin width i j (packWord nextLeft) (packWord nextRight))[if shuffle then 1 else 0]! := by
  rw [packedJoin_root_entry_eq hw hi hj blocksBound shuffle allowed hl hr,
    packedJoin_root_entry_eq hw hi hj blocksBound shuffle allowed hnl hnr]
  have before := canonicalRootOutput_mem hw shuffle allowed hl hr
  have after := canonicalRootOutput_mem hw shuffle allowed hnl hnr
  have beforeLength := fullLabelWords_length hw before.1
  have afterLength := fullLabelWords_length hw after.1
  have beforeDigits (x) (hx : x ∈ canonicalRootOutput i shuffle left right) : x < 16 :=
    (generated_label_lt hw before.1.1 hx).trans_le blocksBound
  have afterDigits (x) (hx : x ∈ canonicalRootOutput i shuffle nextLeft nextRight) : x < 16 :=
    (generated_label_lt hw after.1.1 hx).trans_le blocksBound
  have lex := canonicalRootOutput_lex_of_children hw hi hj shuffle allowed hl hnl hr hnr ordered
  simpa only [beforeLength, afterLength] using
    packedLexKey_lt_of_lex lex (beforeLength.trans afterLength.symm) beforeDigits afterDigits

/-- Recognize two addresses whose ordering follows from ordered child rows. -/
def PackedJoinAddress.orderShortcut (rowSize : ℕ → ℕ)
    (first next : PackedJoinAddress) : Bool :=
  decide (first.leftSize = next.leftSize ∧ first.rightSize = next.rightSize ∧
    first.operation = next.operation ∧
    (first.operation = 0 ∨ first.operation = 1 ∧
      (first.leftSize ∣ first.rightSize ∨ first.rightSize ∣ first.leftSize)) ∧
    first.leftIndex < rowSize first.leftSize ∧ first.rightIndex < rowSize first.rightSize ∧
    next.leftIndex < rowSize next.leftSize ∧ next.rightIndex < rowSize next.rightSize ∧
    ((first.leftIndex < next.leftIndex ∧
        (first.operation = 0 ∨ first.rightIndex = next.rightIndex)) ∨
      (first.leftIndex = next.leftIndex ∧ first.rightIndex < next.rightIndex)))

/-- The address check certifies a packed comparison without computing either root key. -/
theorem packedJoinAtOrdinal_orderShortcut_sound {width blocks : ℕ}
    (hw : 0 < width) (blocksBound : blocks ≤ 16) (rowSize : ℕ → ℕ)
    (keyAt : ℕ → ℕ → ℕ) (wordAt : ℕ → ℕ → List ℕ)
    (childValid : ∀ size index, 0 < size → size < blocks → index < rowSize size →
      wordAt size index ∈ canonicalFullWords size width ∧
        keyAt size index = packWord (wordAt size index))
    (childOrder : ∀ size first next, 0 < size → size < blocks →
      first < next → next < rowSize size →
      List.Lex (· < ·) (wordAt size first) (wordAt size next))
    {a b : ℕ} {first next : PackedJoinAddress}
    (firstAddress : packedJoinAddress blocks rowSize a = some first)
    (nextAddress : packedJoinAddress blocks rowSize b = some next)
    (checked : first.orderShortcut rowSize next = true) :
    packedLexKey (blocks * width) (packedJoinAtOrdinalWith width blocks rowSize keyAt a) <
      packedLexKey (blocks * width) (packedJoinAtOrdinalWith width blocks rowSize keyAt b) := by
  obtain ⟨leftPos, rightPos, total⟩ := packedJoinAddress_sizes blocks rowSize a first firstAddress
  rw [packedJoinAtOrdinalWith_eq_address, packedJoinAtOrdinalWith_eq_address,
    firstAddress, nextAddress, Option.map_some, Option.map_some, Option.getD_some, Option.getD_some]
  cases first with
  | mk i j left right op =>
    cases next with
    | mk nextI nextJ nextLeft nextRight nextOp =>
      simp only [PackedJoinAddress.orderShortcut, decide_eq_true_eq] at checked
      obtain ⟨rfl, rfl, rfl, operation, li, ri, nli, nri, compared⟩ := checked
      change 0 < i at leftPos
      change 0 < j at rightPos
      change i + j = blocks at total
      have iSmall : i < blocks := by omega
      have jSmall : j < blocks := by omega
      have bound : i + j ≤ 16 := total ▸ blocksBound
      obtain ⟨hl, kl⟩ := childValid i left leftPos iSmall li
      obtain ⟨hr, kr⟩ := childValid j right rightPos jSmall ri
      obtain ⟨hnl, knl⟩ := childValid i nextLeft leftPos iSmall nli
      obtain ⟨hnr, knr⟩ := childValid j nextRight rightPos jSmall nri
      simp only [PackedJoinAddress.eval, kl, kr, knl, knr]
      rw [← total]
      rcases operation with rfl | ⟨rfl, divides⟩
      · apply packedJoin_root_lt_of_children hw leftPos rightPos bound false (by simp) hl hnl hr hnr
        rcases compared with ⟨h, _⟩ | ⟨rfl, h⟩
        · exact Or.inl ⟨childOrder i left nextLeft leftPos iSmall h nli, Or.inl rfl⟩
        · exact Or.inr ⟨rfl, childOrder j right nextRight rightPos jSmall h nri⟩
      · apply packedJoin_root_lt_of_children hw leftPos rightPos bound true (fun _ => divides) hl hnl hr hnr
        rcases compared with ⟨h, impossible | rfl⟩ | ⟨rfl, h⟩
        · contradiction
        · exact Or.inl ⟨childOrder i left nextLeft leftPos iSmall h nli, Or.inr rfl⟩
        · exact Or.inr ⟨rfl, childOrder j right nextRight rightPos jSmall h nri⟩

private def ordinalOrderShortcut (blocks : ℕ) (rowSize : ℕ → ℕ) (a b : ℕ) : Bool :=
  match packedJoinAddress blocks rowSize a, packedJoinAddress blocks rowSize b with
  | some first, some next => first.orderShortcut rowSize next
  | _, _ => false

/-- Evaluate packed keys only when the addresses do not certify their order. -/
def checkOrdinalOrder (width blocks : ℕ) (rowSize : ℕ → ℕ)
    (keyAt : ℕ → ℕ → ℕ) (a b : ℕ) : Bool :=
  ordinalOrderShortcut blocks rowSize a b || decide (
    packedLexKey (blocks * width) (packedJoinAtOrdinalWith width blocks rowSize keyAt a) <
    packedLexKey (blocks * width) (packedJoinAtOrdinalWith width blocks rowSize keyAt b))

theorem checkOrdinalOrder_sound {width blocks : ℕ} (hw : 0 < width) (blocksBound : blocks ≤ 16)
    (rowSize : ℕ → ℕ) (keyAt : ℕ → ℕ → ℕ) (wordAt : ℕ → ℕ → List ℕ)
    (childValid : ∀ size index, 0 < size → size < blocks → index < rowSize size →
      wordAt size index ∈ canonicalFullWords size width ∧
        keyAt size index = packWord (wordAt size index))
    (childOrder : ∀ size first next, 0 < size → size < blocks →
      first < next → next < rowSize size →
      List.Lex (· < ·) (wordAt size first) (wordAt size next))
    {a b : ℕ} (checked : checkOrdinalOrder width blocks rowSize keyAt a b = true) :
    packedLexKey (blocks * width) (packedJoinAtOrdinalWith width blocks rowSize keyAt a) <
      packedLexKey (blocks * width) (packedJoinAtOrdinalWith width blocks rowSize keyAt b) := by
  simp only [checkOrdinalOrder, Bool.or_eq_true] at checked
  rcases checked with shortcut | direct
  · unfold ordinalOrderShortcut at shortcut
    split at shortcut
    · exact packedJoinAtOrdinal_orderShortcut_sound hw blocksBound rowSize keyAt wordAt
        childValid childOrder (by assumption) (by assumption) shortcut
    · contradiction
  · exact of_decide_eq_true direct

theorem checkOrdinalOrder_chain_sound {width blocks : ℕ}
    {rowSize : ℕ → ℕ} {keyAt : ℕ → ℕ → ℕ} {ordinals : List ℕ}
    (sound : ∀ a b, checkOrdinalOrder width blocks rowSize keyAt a b = true →
      packedLexKey (blocks * width) (packedJoinAtOrdinalWith width blocks rowSize keyAt a) <
        packedLexKey (blocks * width) (packedJoinAtOrdinalWith width blocks rowSize keyAt b))
    (checked : ordinals.IsChain (fun a b => checkOrdinalOrder width blocks rowSize keyAt a b = true)) :
    (ordinals.map (fun a =>
      packedLexKey (blocks * width) (packedJoinAtOrdinalWith width blocks rowSize keyAt a))).IsChain
      (· < ·) :=
  List.isChain_map_of_isChain _ sound checked

/-- A genuine child key decodes to its canonical child word. -/
theorem unpack_packedJoinTable_key {width blocks key : ℕ} (hw : 0 < width)
    (hn : 0 < blocks) (bound : blocks ≤ 16)
    (member : key ∈ (packedJoinTable width blocks)[blocks]!) :
    unpackWord (blocks * width) key ∈ canonicalFullWords blocks width ∧
      key = packWord (unpackWord (blocks * width) key) := by
  obtain ⟨word, valid, rfl⟩ := (mem_packedJoinTable hw blocks hn bound key).mp member
  rw [← fullLabelWords_length hw valid.1,
    unpack_pack (fun a ha => (generated_label_lt hw valid.1.1 ha).trans_le bound)]
  exact ⟨valid, rfl⟩

/-- Membership and packed comparisons suffice to instantiate the
word-level child hypotheses of the ordering checker. -/
theorem checkOrdinalOrder_sound_of_packed_rows {width blocks : ℕ}
    (hw : 0 < width) (blocksBound : blocks ≤ 16)
    (rowSize : ℕ → ℕ) (keyAt : ℕ → ℕ → ℕ)
    (childMember : ∀ size index, 0 < size → size < blocks → index < rowSize size →
      keyAt size index ∈ (packedJoinTable width size)[size]!)
    (childOrder : ∀ size first next, 0 < size → size < blocks →
      first < next → next < rowSize size →
      packedLexKey (size * width) (keyAt size first) <
        packedLexKey (size * width) (keyAt size next))
    {a b : ℕ} (checked : checkOrdinalOrder width blocks rowSize keyAt a b = true) :
    packedLexKey (blocks * width) (packedJoinAtOrdinalWith width blocks rowSize keyAt a) <
      packedLexKey (blocks * width) (packedJoinAtOrdinalWith width blocks rowSize keyAt b) := by
  let wordAt (size index : ℕ) := unpackWord (size * width) (keyAt size index)
  have valid (size index : ℕ) (positive : 0 < size) (smaller : size < blocks)
      (inside : index < rowSize size) :
      wordAt size index ∈ canonicalFullWords size width ∧
        keyAt size index = packWord (wordAt size index) :=
    unpack_packedJoinTable_key hw positive (by omega) (childMember size index positive smaller inside)
  apply checkOrdinalOrder_sound hw blocksBound rowSize keyAt wordAt valid _ checked
  intro size first next positive smaller ordered inside
  obtain ⟨firstValid, firstEq⟩ := valid size first positive smaller (ordered.trans inside)
  obtain ⟨nextValid, nextEq⟩ := valid size next positive smaller inside
  have firstLength := fullLabelWords_length hw firstValid.1
  have nextLength := fullLabelWords_length hw nextValid.1
  apply lex_of_packedLexKey_lt (firstLength.trans nextLength.symm)
  · exact fun x hx => (generated_label_lt hw firstValid.1.1 hx).trans_le (by omega)
  · exact fun x hx => (generated_label_lt hw nextValid.1.1 hx).trans_le (by omega)
  · rw [firstLength, nextLength, ← firstEq, ← nextEq]
    exact childOrder size first next positive smaller ordered inside

/-- Instantiate an ordinal comparison from certified encoded child rows. -/
theorem checkOrdinalOrder_sound_of_encoded_rows {width blocks : ℕ}
    (hw : 0 < width) (blocksBound : blocks ≤ 16) (fields : Array (ℕ × ℕ × ℕ))
    (keyAt : ℕ → ℕ → ℕ)
    (matching : ∀ size index, 0 < size → size < blocks →
      keyAt size index = ordinalEncodedKeyAt width fields size size index)
    (sound : ∀ size, 0 < size → size < blocks →
      ((ordinalEncodedRows width fields)[size]!).toList ⊆ (packedJoinTable width size)[size]!)
    (orderedRows : ∀ size, 0 < size → size < blocks →
      ((ordinalEncodedRow width fields size).map (packedLexKey (size * width))).IsChain (· < ·))
    {a b : ℕ}
    (checked : checkOrdinalOrder width blocks (ordinalEncodedRowSize fields) keyAt a b = true) :
    packedLexKey (blocks * width)
        (packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields) keyAt a) <
      packedLexKey (blocks * width)
        (packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields) keyAt b) := by
  apply checkOrdinalOrder_sound_of_packed_rows hw blocksBound
    (ordinalEncodedRowSize fields) keyAt _ _ checked
  · intro size index pos smaller inside
    rw [matching size index pos smaller]
    apply sound size pos smaller
    rw [ordinalEncodedRows_entry, List.toList_toArray]
    exact List.mem_map_of_mem (List.mem_range.mpr inside)
  · intro size first next pos smaller ordered inside
    rw [matching size first pos smaller, matching size next pos smaller]
    have pairwise := List.isChain_iff_pairwise.mp (orderedRows size pos smaller)
    have firstBound : first < ((ordinalEncodedRow width fields size).map
        (packedLexKey (size * width))).length := by
      simpa [ordinalEncodedRow] using ordered.trans inside
    have nextBound : next < ((ordinalEncodedRow width fields size).map
        (packedLexKey (size * width))).length := by
      simpa [ordinalEncodedRow] using inside
    have order := List.pairwise_iff_getElem.mp pairwise first next firstBound nextBound ordered
    simpa only [ordinalEncodedRow, List.getElem_map, List.getElem_range] using order

/-- Check each encoded row with structural comparisons justified by
the checks on its smaller rows. The evaluator can use a proven cache. -/
theorem ordinalEncodedRows_ordered {width limit : ℕ}
    (hw : 0 < width) (limitBound : limit ≤ 16) (fields : Array (ℕ × ℕ × ℕ))
    (evalKey : ℕ → ℕ → ℕ → ℕ)
    (matching : ∀ blocks size index, 0 < size → size < blocks →
      evalKey blocks size index = ordinalEncodedKeyAt width fields size size index)
    (base : ordinalEncodedRowSize fields 1 = 1)
    (sound : ∀ size, 0 < size → size ≤ limit →
      ((ordinalEncodedRows width fields)[size]!).toList ⊆ (packedJoinTable width size)[size]!)
    (checks : ∀ blocks, 1 < blocks → blocks ≤ limit →
      (decodeOrdinalFields (fields[blocks]!).2.1 (fields[blocks]!).1 (fields[blocks]!).2.2).IsChain
        (fun a b => checkOrdinalOrder width blocks (ordinalEncodedRowSize fields)
          (evalKey blocks) a b = true)) :
    ∀ blocks, 0 < blocks → blocks ≤ limit →
      ((ordinalEncodedRow width fields blocks).map (packedLexKey (blocks * width))).IsChain (· < ·) := by
  intro blocks
  induction blocks using Nat.strong_induction_on with
  | h blocks ih =>
    intro positive bounded
    by_cases small : blocks = 1
    · subst blocks
      simp [ordinalEncodedRow, base]
    have nonbase : 1 < blocks := by omega
    have evaluateEq :
        packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields) (evalKey blocks) =
          packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields)
            (ordinalEncodedKeyAt width fields (blocks-1)) := by
      funext ordinal
      apply packedJoinAtOrdinalWith_key_congr
      intro size pos smaller index
      rw [matching blocks size index pos smaller]
      exact ordinalEncodedKeyAt_fuel_irrelevant width fields size size (blocks-1)
        (by omega) (by omega) index
    let row := fields[blocks]!
    rw [ordinalEncodedRow_eq width fields blocks nonbase row.1 row.2.1 row.2.2 rfl,
      ← evaluateEq, List.map_map]
    apply checkOrdinalOrder_chain_sound _ (checks blocks nonbase bounded)
    intro a b checked
    exact checkOrdinalOrder_sound_of_encoded_rows hw (bounded.trans limitBound) fields (evalKey blocks)
      (matching blocks) (fun size pos smaller => sound size pos (by omega))
      (fun size pos smaller => ih size smaller pos (by omega)) checked

/-- Check adjacent fields in a batch without decoding the rest of the row. -/
def checkEncodedOrdinalOrderBatch (width blocks : ℕ) (fields : Array (ℕ × ℕ × ℕ))
    (keyAt : ℕ → ℕ → ℕ) (offset batchSize : ℕ) : Bool :=
  let row := fields[blocks]!
  let readField (index : ℕ) := (row.2.2 >>> (index * row.2.1)) % (2^row.2.1)
  (List.range (min batchSize (row.1 - 1 - offset))).all fun i =>
    checkOrdinalOrder width blocks (ordinalEncodedRowSize fields) keyAt
      (readField (offset + i)) (readField (offset + i + 1))

theorem encodedOrdinalOrder_of_batches (width blocks : ℕ) (fields : Array (ℕ × ℕ × ℕ))
    (keyAt : ℕ → ℕ → ℕ) (batchSize : ℕ) (positive : 0 < batchSize)
    (checks : ∀ batch, batch * batchSize + 1 < (fields[blocks]!).1 →
      checkEncodedOrdinalOrderBatch width blocks fields keyAt (batch * batchSize) batchSize = true) :
    (decodeOrdinalFields (fields[blocks]!).2.1 (fields[blocks]!).1 (fields[blocks]!).2.2).IsChain
      (fun a b => checkOrdinalOrder width blocks (ordinalEncodedRowSize fields) keyAt a b = true) := by
  let count := (fields[blocks]!).1
  let bits := (fields[blocks]!).2.1
  let payload := (fields[blocks]!).2.2
  let ordinals := decodeOrdinalFields bits count payload
  have lengthEq : ordinals.length = count := length_decodeOrdinalFields bits count payload
  have read (index : ℕ) (inside : index < ordinals.length) :
      ordinals[index] = (payload >>> (index * bits)) % (2^bits) := by
    have result := getElem!_map_decodeOrdinalFields id bits count payload index (lengthEq ▸ inside)
    rw [List.map_id] at result
    change ordinals[index]! = _ at result
    simpa only [id_eq, getElem!_pos ordinals index inside] using result
  apply List.isChain_iff_getElem.mpr
  intro index inside
  change index + 1 < ordinals.length at inside
  have split : index / batchSize * batchSize + index % batchSize = index := by
    rw [Nat.mul_comm (index / batchSize), Nat.div_add_mod]
  have lower : index / batchSize * batchSize + 1 < count := by omega
  have localIndex : index % batchSize <
      min batchSize (count - 1 - index / batchSize * batchSize) := by
    apply Nat.lt_min.mpr
    exact ⟨Nat.mod_lt _ positive, by omega⟩
  have checked := checks (index / batchSize) lower
  change (List.range (min batchSize (count - 1 - index / batchSize * batchSize))).all _ = true at checked
  have pair := List.all_eq_true.mp checked (index % batchSize) (List.mem_range.mpr localIndex)
  change checkOrdinalOrder width blocks (ordinalEncodedRowSize fields) keyAt
    ((payload >>> ((index / batchSize * batchSize + index % batchSize) * bits)) % (2^bits))
    ((payload >>> ((index / batchSize * batchSize + index % batchSize + 1) * bits)) % (2^bits)) = true at pair
  rw [split] at pair
  have prior : index < ordinals.length := by omega
  change checkOrdinalOrder width blocks (ordinalEncodedRowSize fields) keyAt
    (getElem ordinals index prior) (getElem ordinals (index + 1) inside) = true
  rwa [read index prior, read (index + 1) inside]

end A394819
