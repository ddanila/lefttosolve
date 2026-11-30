import FaroRootSelection
import FaroJoinOrdinals

namespace A394819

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

end A394819
