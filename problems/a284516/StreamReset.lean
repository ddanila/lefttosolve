import CertificateReset
import PackedPrefix

namespace StreamReset

open DiagramPreimage DiagramPreimage.Replay LocalDigits PackedPrefix

private theorem zeroFields_ofFn (n : ℕ) :
    zeroFields n = Fields.ofFn n (fun i => ⟨if i.val = 0 then 1 else 0, by
      unfold digitWidth
      split <;> omega⟩) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun tail : Fields digitWidth n => ((⟨if n = 0 then 1 else 0, by
      unfold digitWidth
      split <;> omega⟩ : Fin (digitWidth n)), tail)) ih

/-- Ten trailing zeros force the reset context, independently of
the earlier prefix. -/
theorem context_eq_zero (digits : ℕ → ℕ) (n : ℕ) (room : 10 ≤ n)
    (zeros : ∀ i < 10, digits (n - (i + 1)) = 0) :
    context digits n = zeroFields 10 := by
  rw [zeroFields_ofFn]
  unfold context
  congr 1
  funext i
  apply Fin.ext
  by_cases zero : i.val = 0
  · have last : digits (n - 1) = 0 := zeros 0 (by decide)
    have one := recentAge_append_chosen digits (n - 1) 0 last
    rw [show n - 1 + 1 = n by omega] at one
    have paired : HasLeftPartner digits n 0 (recentAge digits n 0) := by
      rw [one]
      refine ⟨by omega, ?_⟩
      rw [show n - 1 - (0 + 1) = n - (1 + 1) by omega]
      exact zeros 1 (by decide)
    have clear := (pending_false_iff digits n 0 (by omega)).mpr paired
    simp [field, packDigit, zero, one, clear]
  · have absent : recentAge digits n i.val = 0 := by
      rcases recentAge_spec digits n i.val with ⟨absent, _⟩ | ⟨copy, _⟩
      · exact absent
      · obtain ⟨positive, bounded, _, same⟩ := copy
        have within : recentAge digits n i.val - 1 < 10 := by
          have := i.isLt
          omega
        have atZero := zeros _ within
        rw [show recentAge digits n i.val - 1 + 1 = recentAge digits n i.val by omega] at atZero
        exact (zero (same.symm.trans atZero)).elim
    simp [field, packDigit, zero, absent, pending_absent digits n i.val absent]

private theorem stream_walk_from_reset
    (digits : ℕ → ℕ) (legal : LeastCopy digits) (start : ℕ) (room : 10 ≤ start)
    (zeros : ∀ i < 10, digits (start - (i + 1)) = 0) :
    context digits (start + 0) = zeroFields 10 ∧
      ∀ i, CertificateReset.Step (context digits (start + i)) (context digits (start + (i + 1))) := by
  have checks := (leastCopy_iff_checksAt digits).mp legal
  exact ⟨by simpa using context_eq_zero digits start room zeros,
    fun i => ⟨⟨digits (start + i), (checks _).1⟩,
      move_eq_next digits (start + i) (fun j _ => checks j) (checks _)⟩⟩

theorem reset_word_of_stream (resetWords : CertificateReset.ResetWords)
    (digits : ℕ → ℕ) (legal : LeastCopy digits) (start : ℕ) (room : 10 ≤ start)
    (zeros : ∀ i < 10, digits (start - (i + 1)) = 0) (offset : ℕ) :
    ∃ word, word.length ≤ 25 ∧
      CertificateReset.follow word (context digits (start + offset)) = some (zeroFields 10) := by
  obtain ⟨initial, steps⟩ := stream_walk_from_reset digits legal start room zeros
  exact resetWords (fun i => context digits (start + i)) initial steps offset

def prependZeros (digits : ℕ → ℕ) (count index : ℕ) : ℕ :=
  if index < count then 0 else digits (index - count)

theorem prependZeros_legal (digits : ℕ → ℕ) (count : ℕ) (enough : 2 ≤ count)
    (legal : LeastCopy digits) :
    LeastCopy (prependZeros digits count) := by
  intro i
  by_cases before : i < count
  · have atZero : prependZeros digits count i = 0 := if_pos before
    rw [atZero]
    refine ⟨by decide, ⟨?_, ?_⟩⟩
    · let j := if i = 0 then 1 else i - 1
      have inside : j < count := by dsimp [j]; split <;> omega
      have distinct : j ≠ i := by dsimp [j]; split <;> omega
      refine ⟨j, distinct, if_pos inside, ?_⟩
      unfold Nat.dist
      dsimp [j]
      split <;> omega
    · rintro distance ⟨j, distinct, _, rfl⟩
      unfold Nat.dist
      omega
  · let old := i - count
    have oldIndex : i = count + old := by dsimp [old]; omega
    have digit : prependZeros digits count i = digits old := if_neg before
    rw [digit]
    refine ⟨(legal old).1, ⟨?_, ?_⟩⟩
    · obtain ⟨j, distinct, equal, exactDist⟩ := (legal old).2.1
      have index : ¬ count + j < count := by omega
      have value : prependZeros digits count (count + j) = digits j := by
        simp [prependZeros, index]
      refine ⟨count + j, by omega, value.trans equal, ?_⟩
      rw [oldIndex]
      simp only [Nat.dist, Nat.add_sub_add_left]
      exact exactDist
    · rintro distance ⟨j, distinct, equal, rfl⟩
      by_cases inside : j < count
      · have zero : digits old = 0 := equal.symm.trans (if_pos inside)
        rw [zero]
        unfold Nat.dist
        omega
      · have value : prependZeros digits count j = digits (j - count) := if_neg inside
        have different : j - count ≠ old := by omega
        have bound := (legal old).2.2
          ⟨j - count, different, value.symm.trans equal, rfl⟩
        simp only [Nat.dist] at bound ⊢
        omega

/-- Dropping an initial zero block preserves legality when the
first retained digit is nonzero. -/
theorem dropZeros_legal (digits : ℕ → ℕ) (count : ℕ)
    (legal : LeastCopy digits) (padding : ∀ i < count, digits i = 0)
    (first : digits count ≠ 0) : LeastCopy (fun i => digits (count + i)) := by
  intro i
  have original := legal (count + i)
  refine ⟨original.1, ⟨?_, ?_⟩⟩
  · obtain ⟨j, different, same, distance⟩ := original.2.1
    have retained : count ≤ j := by
      by_contra outside
      have zero := (padding j (by omega)).symm.trans same
      have index : i ≠ 0 := by
        intro atStart
        subst i
        exact first (by simpa using zero.symm)
      unfold Nat.dist at distance
      omega
    refine ⟨j - count, by omega, ?_, ?_⟩
    · change digits (count + (j - count)) = _
      rwa [show count + (j - count) = j by omega]
    · change Nat.dist i (j - count) = digits (count + i) + 1
      unfold Nat.dist at distance ⊢
      omega
  · rintro distance ⟨j, different, same, rfl⟩
    have bound := original.2.2 ⟨count + j, by omega, same, rfl⟩
    simpa [Nat.dist, Nat.add_sub_add_left] using bound

/-- Prepending ten zeros puts the original start at a reset boundary. -/
theorem reset_word_of_padded_stream (resetWords : CertificateReset.ResetWords)
    (digits : ℕ → ℕ) (legal : LeastCopy digits) (n : ℕ) :
    ∃ word, word.length ≤ 25 ∧
      CertificateReset.follow word (context (prependZeros digits 10) (10 + n)) =
        some (zeroFields 10) := by
  apply reset_word_of_stream resetWords _ (prependZeros_legal digits 10 (by decide) legal)
    10 (by decide) _ n
  intro i inside
  exact if_pos (by omega)

theorem reset_reachable_of_padded_stream (reach : CertificateReset.ResetReachability)
    (digits : ℕ → ℕ) (legal : LeastCopy digits) (n : ℕ) :
    ∃ word, CertificateReset.follow word (context (prependZeros digits 10) (10 + n)) =
      some (zeroFields 10) := by
  obtain ⟨initial, steps⟩ := stream_walk_from_reset (prependZeros digits 10)
    (prependZeros_legal digits 10 (by decide) legal) 10 (by decide) (fun i inside => if_pos (by omega))
  exact reach (fun i => context (prependZeros digits 10) (10 + i)) initial steps n

/-- The decimal word occupying the given interval of a stream. -/
def segment (digits : ℕ → ℕ) (decimal : ∀ i, digits i < 10) :
    (start length : ℕ) → List (Fin 10)
  | _, 0 => []
  | start, length + 1 => ⟨digits start, decimal start⟩ :: segment digits decimal (start + 1) length

theorem segment_length (digits : ℕ → ℕ) (decimal : ∀ i, digits i < 10) (start length : ℕ) :
    (segment digits decimal start length).length = length := by
  induction length generalizing start with
  | zero => rfl
  | succ length ih => simp [segment, ih]

/-- The packed automaton accepts a finite segment exactly when the
whole extended prefix passes the local checks. -/
theorem follow_segment (digits : ℕ → ℕ) (decimal : ∀ i, digits i < 10)
    (start length : ℕ) (prefixLegal : ∀ j < start, ChecksAt digits j) :
    (CertificateReset.follow (segment digits decimal start length) (context digits start)).isSome =
        true ↔ ∀ j < start + length, ChecksAt digits j := by
  induction length generalizing start with
  | zero => simpa [segment, CertificateReset.follow] using prefixLegal
  | succ length ih =>
    by_cases nextLegal : ChecksAt digits start
    · have extended : ∀ j < start + 1, ChecksAt digits j := by
        intro j lt
        by_cases same : j = start
        · simpa [same] using nextLegal
        · exact prefixLegal j (by omega)
      have next := move_eq_next digits start prefixLegal nextLegal
      have index : start + 1 + length = start + (length + 1) := by omega
      rw [segment, CertificateReset.follow, next, ← index]
      exact ih (start + 1) extended
    · have noMove : move (digitFieldMap ⟨digits start, decimal start⟩) (context digits start) = none := by
        have rejects := (move_isSome_iff digits start (decimal start) prefixLegal).not.mpr nextLegal
        cases step : move (digitFieldMap ⟨digits start, decimal start⟩) (context digits start) with
        | none => rfl
        | some dest => exact (rejects (by simp [step])).elim
      constructor
      · simp [segment, CertificateReset.follow, noMove]
      · intro accepts
        exact (nextLegal (accepts start (by omega))).elim

theorem follow_segment_eq (digits : ℕ → ℕ) (decimal : ∀ i, digits i < 10)
    (start length : ℕ) (legal : ∀ j < start + length, ChecksAt digits j) :
    CertificateReset.follow (segment digits decimal start length) (context digits start) =
      some (context digits (start + length)) := by
  induction length generalizing start with
  | zero => rfl
  | succ length ih =>
    have next := move_eq_next digits start (fun j lt => legal j (by omega)) (legal start (by omega))
    have index : start + 1 + length = start + (length + 1) := by omega
    rw [segment, CertificateReset.follow, next, ← index]
    exact ih (start + 1) (fun j lt => legal j (by omega))

theorem segment_get (digits : ℕ → ℕ) (decimal : ∀ i, digits i < 10)
    (start length i : ℕ) (inside : i < (segment digits decimal start length).length) :
    ((segment digits decimal start length)[i]).val = digits (start + i) := by
  induction length generalizing start i with
  | zero => simp [segment] at inside
  | succ length ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have within : i < (segment digits decimal (start + 1) length).length := by
        simpa [segment] using inside
      have index : start + 1 + i = start + (i + 1) := by omega
      exact (ih (start + 1) i within).trans (congrArg digits index)

/-- Replace the tail of a stream with a finite word and then zeros. -/
def writeWord (digits : ℕ → ℕ) (start : ℕ) (word : List (Fin 10)) (i : ℕ) : ℕ :=
  if i < start then digits i else (word[i - start]?.getD 0).val

theorem writeWord_decimal (digits : ℕ → ℕ) (start : ℕ) (word : List (Fin 10))
    (prefixLegal : ∀ j < start, ChecksAt digits j) (i : ℕ) :
    writeWord digits start word i < 10 := by
  unfold writeWord
  split
  · exact (prefixLegal i ‹i < start›).1
  · exact (word[i - start]?.getD 0).isLt

theorem segment_writeWord (digits : ℕ → ℕ) (start : ℕ) (word : List (Fin 10))
    (decimal : ∀ i, writeWord digits start word i < 10) :
    segment (writeWord digits start word) decimal start word.length = word := by
  apply List.ext_getElem (segment_length _ _ _ _)
  intro i leftBound rightBound
  apply Fin.ext
  rw [segment_get _ _ _ _ _ leftBound]
  have after : ¬start + i < start := by omega
  simp [writeWord, after, List.getElem?_eq_getElem rightBound]

/-- Every accepted packed word extends the prefix legally and realizes
the packed output context at its terminal boundary. -/
theorem writeWord_checked (digits : ℕ → ℕ) (start : ℕ) (word : List (Fin 10))
    (target : Context) (prefixLegal : ∀ j < start, ChecksAt digits j)
    (accept : CertificateReset.follow word (context digits start) = some target) :
    (∀ i < start + word.length, ChecksAt (writeWord digits start word) i) ∧
      context (writeWord digits start word) (start + word.length) = target := by
  let extended := writeWord digits start word
  have decimal := writeWord_decimal digits start word prefixLegal
  have agree (i : ℕ) (before : i < start) : extended i = digits i := if_pos before
  have checked : ∀ i < start, ChecksAt extended i := by
    intro i hi
    apply (checksAt_congr digits extended i (fun j hj => (prefixLegal j (by omega)).1)
      (fun j _ => decimal j) (fun j hj _ => (agree j (by omega)).symm)).mp
    exact prefixLegal i hi
  have startEq := context_congr extended digits start agree
  have segmentEq := segment_writeWord digits start word decimal
  have execution : CertificateReset.follow (segment extended decimal start word.length)
      (context extended start) = some target := by
    rw [segmentEq, startEq]
    exact accept
  have legal := (follow_segment extended decimal start word.length checked).mp (by simp [execution])
  refine ⟨legal, Option.some.inj ?_⟩
  exact (follow_segment_eq extended decimal start word.length legal).symm.trans execution

theorem move_zero_reset :
    move (digitFieldMap (0 : Fin 10)) (zeroFields 10) = some (zeroFields 10) := rfl

/-- A word that reaches reset extends the checked prefix to an infinite
legal stream by following it with zeros. -/
theorem writeWord_legal_of_reset (digits : ℕ → ℕ) (start : ℕ) (word : List (Fin 10))
    (prefixLegal : ∀ j < start, ChecksAt digits j)
    (accept : CertificateReset.follow word (context digits start) = some (zeroFields 10)) :
    LeastCopy (writeWord digits start word) := by
  let extended := writeWord digits start word
  let boundary := start + word.length
  have reached := writeWord_checked digits start word _ prefixLegal accept
  have tailZero (i : ℕ) (after : boundary ≤ i) : extended i = 0 := by
    have pastWord : word.length ≤ i - start := by omega
    have pastStart : ¬ i < start := by omega
    simp [extended, writeWord, pastStart, List.getElem?_eq_none_iff.mpr pastWord]
  have legalThrough (extra : ℕ) :
      (∀ j < boundary + extra, ChecksAt extended j) ∧
        context extended (boundary + extra) = zeroFields 10 := by
    induction extra with
    | zero => exact reached
    | succ extra ih =>
      let n := boundary + extra
      have zero := tailZero n (by omega)
      have decimal : extended n < 10 := by omega
      have chosen : (⟨extended n, decimal⟩ : Fin 10) = 0 := Fin.ext zero
      have step : move (digitFieldMap ⟨extended n, decimal⟩) (context extended n) =
          some (zeroFields 10) := by
        rw [chosen, ih.2]
        exact move_zero_reset
      have checked := (move_isSome_iff extended n decimal ih.1).mp (by simp [step])
      constructor
      · intro j before
        by_cases same : j = n
        · exact same.symm ▸ checked
        · exact ih.1 j (by dsimp [n] at same; omega)
      · exact Option.some.inj ((move_eq_next extended n ih.1 checked).symm.trans step)
  apply (leastCopy_iff_checksAt extended).mpr
  intro i
  exact (legalThrough (i + 1)).1 i (by omega)

theorem follow_append (first second : List (Fin 10)) (source : Context) :
    CertificateReset.follow (first ++ second) source =
      (CertificateReset.follow first source).bind (CertificateReset.follow second) :=
  CertificateReset.follow_append first second source

/-- A segment of an infinite legal stream after a reset boundary
can be followed by a reset word of length at most twenty-five. -/
theorem segment_can_reset (resetWords : CertificateReset.ResetWords)
    (digits : ℕ → ℕ) (legal : LeastCopy digits)
    (start : ℕ) (room : 10 ≤ start) (zeros : ∀ i < 10, digits (start - (i + 1)) = 0)
    (offset length : ℕ) :
    ∃ tail, tail.length ≤ 25 ∧
      CertificateReset.follow (segment digits (fun i => (legal i).1) (start + offset) length ++ tail)
        (context digits (start + offset)) = some (zeroFields 10) := by
  obtain ⟨tail, bound, reset⟩ :=
    reset_word_of_stream resetWords digits legal start room zeros (offset + length)
  have checks := (leastCopy_iff_checksAt digits).mp legal
  have segmentRun := follow_segment_eq digits (fun i => (legal i).1) (start + offset) length
    (fun j _ => checks j)
  refine ⟨tail, bound, ?_⟩
  rw [follow_append, segmentRun]
  change CertificateReset.follow tail (context digits ((start + offset) + length)) = _
  rw [Nat.add_assoc]
  exact reset

/-- A checked prefix with the same packed context admits the segment
from the witness and an infinite legal continuation. -/
theorem transplant_segment (resetWords : CertificateReset.ResetWords)
    (witness : ℕ → ℕ) (legal : LeastCopy witness)
    (start : ℕ) (room : 10 ≤ start) (zeros : ∀ i < 10, witness (start - (i + 1)) = 0)
    (offset length : ℕ) (digits : ℕ → ℕ) (boundary : ℕ)
    (checked : ∀ i < boundary, ChecksAt digits i)
    (same : context digits boundary = context witness (start + offset)) :
    ∃ extended : ℕ → ℕ, LeastCopy extended ∧ (∀ i < boundary, extended i = digits i) ∧
      ∀ i < length, extended (boundary + i) = witness (start + offset + i) := by
  let word := segment witness (fun i => (legal i).1) (start + offset) length
  obtain ⟨tail, _, reset⟩ := segment_can_reset resetWords witness legal start room zeros offset length
  have resetFromPrefix : CertificateReset.follow (word ++ tail) (context digits boundary) =
      some (zeroFields 10) := same.symm ▸ reset
  refine ⟨writeWord digits boundary (word ++ tail),
    writeWord_legal_of_reset digits boundary (word ++ tail) checked resetFromPrefix,
    fun i hi => if_pos hi, ?_⟩
  intro i hi
  have inWord : i < word.length := by simpa [word, segment_length] using hi
  have inAppended : i < (word ++ tail).length := by simp; omega
  have after : ¬boundary + i < boundary := by omega
  rw [writeWord, if_neg after, Nat.add_sub_cancel_left, List.getElem?_eq_getElem inAppended]
  simp only [Option.getD_some, List.getElem_append_left inWord]
  exact segment_get witness (fun i => (legal i).1) (start + offset) length i inWord

/-- A nonzero-leading word that returns the automaton to reset. -/
theorem reset_loop :
    CertificateReset.follow ([2, 0, 0, 2, 0, 0, 0] : List (Fin 10)) (zeroFields 10) =
      some (zeroFields 10) := rfl

/-- Every context of a padded legal witness can be reached from reset
by reading the part of the witness before that boundary. -/
theorem padded_segment_from_reset (digits : ℕ → ℕ) (legal : LeastCopy digits) (n : ℕ) :
    ∃ word : List (Fin 10), word.length = n ∧
      CertificateReset.follow word (zeroFields 10) =
        some (context (prependZeros digits 10) (10 + n)) ∧
      ∀ i (inside : i < word.length), word[i].val = digits i := by
  let padded := prependZeros digits 10
  have paddedLegal := prependZeros_legal digits 10 (by decide) legal
  have checks := (leastCopy_iff_checksAt padded).mp paddedLegal
  let decimal (i : ℕ) : padded i < 10 := (checks i).1
  let word := segment padded decimal 10 n
  have reset : context padded 10 = zeroFields 10 :=
    context_eq_zero padded 10 (by decide) (fun i inside => if_pos (by omega))
  refine ⟨word, segment_length _ _ _ _, ?_, ?_⟩
  · rw [← reset]
    exact follow_segment_eq padded decimal 10 n (fun j _ => checks j)
  · intro i inside
    have read := segment_get padded decimal 10 n i inside
    have after : ¬ 10 + i < 10 := by omega
    simpa [padded, prependZeros, after] using read

theorem reach_padded_context (resetWords : CertificateReset.ResetWords)
    (source : ℕ → ℕ) (sourceLegal : LeastCopy source) (i : ℕ)
    (witness : ℕ → ℕ) (witnessLegal : LeastCopy witness) (j : ℕ) :
    ∃ word : List (Fin 10), word.length ≤ 25 + j ∧
      CertificateReset.follow word (context (prependZeros source 10) (10 + i)) =
        some (context (prependZeros witness 10) (10 + j)) := by
  obtain ⟨reset, short, reachesReset⟩ := reset_word_of_padded_stream resetWords source sourceLegal i
  obtain ⟨route, length, reachesWitness, _⟩ := padded_segment_from_reset witness witnessLegal j
  refine ⟨reset ++ route, by simp only [List.length_append, length]; omega, ?_⟩
  rw [follow_append, reachesReset]
  exact reachesWitness

/-- Two occurrences of the same context give a loop, and a nonzero
digit at the first occurrence makes it a legal decimal leading digit. -/
theorem loop_of_equal_context (digits : ℕ → ℕ) (legal : LeastCopy digits)
    (start finish : ℕ) (later : start < finish) (leading : digits start ≠ 0)
    (same : context digits finish = context digits start) :
    ∃ word : List (Fin 10), word.head?.isSome = true ∧
      (word.head?.getD 0).val ≠ 0 ∧
      CertificateReset.follow word (context digits start) = some (context digits start) := by
  let decimal (i : ℕ) := (legal i).1
  let word := segment digits decimal start (finish - start)
  have length : 0 < finish - start := by omega
  have splitLength : finish - start = (finish - (start + 1)) + 1 := by omega
  have checks := (leastCopy_iff_checksAt digits).mp legal
  refine ⟨word, ?_, ?_, ?_⟩
  · simp [word, splitLength, segment]
  · simpa [word, splitLength, segment] using leading
  · have result := follow_segment_eq digits decimal start (finish - start) (fun i _ => checks i)
    rw [show start + (finish - start) = finish by omega, same] at result
    exact result

/-- A long word accepted at two checked prefixes ends in the same context. -/
theorem long_word_destination (word : List (Fin 10)) (long : 20 ≤ word.length)
    (left right : ℕ → ℕ) (n m : ℕ)
    (checkedLeft : ∀ i < n, ChecksAt left i) (checkedRight : ∀ i < m, ChecksAt right i)
    (destLeft destRight : Context)
    (acceptedLeft : CertificateReset.follow word (context left n) = some destLeft)
    (acceptedRight : CertificateReset.follow word (context right m) = some destRight) :
    destLeft = destRight := by
  rw [← (writeWord_checked left n word destLeft checkedLeft acceptedLeft).2,
    ← (writeWord_checked right m word destRight checkedRight acceptedRight).2]
  apply context_last_twenty _ _ _ _ (by omega) (by omega)
  intro age positive bounded
  have leftIndex : n + word.length - age = n + (word.length - age) := by omega
  have rightIndex : m + word.length - age = m + (word.length - age) := by omega
  simp [writeWord, leftIndex, rightIndex]

/-- Keep the prefix and repeat the reset loop from the given boundary. -/
def repeatAfter (digits : ℕ → ℕ) (boundary i : ℕ) : ℕ :=
  if i < boundary then digits i else
    if (i - boundary) % 7 = 0 ∨ (i - boundary) % 7 = 3 then 2 else 0

theorem repeatAfter_frequent (digits : ℕ → ℕ) (boundary : ℕ) :
    ∀ bound, ∃ i ≥ bound, repeatAfter digits boundary i ≠ 0 := by
  intro bound
  refine ⟨boundary + 7 * bound, by omega, ?_⟩
  have after : ¬ boundary + 7 * bound < boundary := by omega
  simp [repeatAfter, after]

theorem repeatAfter_legal (digits : ℕ → ℕ) (boundary : ℕ)
    (checked : ∀ i < boundary, ChecksAt digits i) (reset : context digits boundary = zeroFields 10) :
    LeastCopy (repeatAfter digits boundary) := by
  let extended := repeatAfter digits boundary
  have agree (i : ℕ) (hi : i < boundary) : extended i = digits i := if_pos hi
  have decimal (i : ℕ) : extended i < 10 := by
    unfold extended repeatAfter
    split
    · exact (checked i ‹i < boundary›).1
    · split <;> decide
  have block (k : ℕ) :
      segment extended decimal (boundary + 7 * k) 7 = [2, 0, 0, 2, 0, 0, 0] := by
    apply List.ext_getElem (by simp [segment_length])
    intro i inside inLoop
    apply Fin.ext
    rw [segment_get _ _ _ _ _ inside]
    have index : i < 7 := inLoop
    have after : ¬ boundary + 7 * k + i < boundary := by omega
    have modEq : (boundary + 7 * k + i - boundary) % 7 = i := by omega
    unfold extended repeatAfter
    rw [if_neg after, modEq]
    interval_cases i <;> rfl
  have atBlock (k : ℕ) :
      (∀ i < boundary + 7 * k, ChecksAt extended i) ∧
        context extended (boundary + 7 * k) = zeroFields 10 := by
    induction k with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero]
      refine ⟨fun i hi => ?_, (context_congr extended digits boundary agree).trans reset⟩
      exact (checksAt_congr digits extended i (fun j hj => (checked j (by omega)).1)
        (fun j _ => decimal j) (fun j hj _ => (agree j (by omega)).symm)).mp (checked i hi)
    | succ k ih =>
      let start := boundary + 7 * k
      have read : CertificateReset.follow (segment extended decimal start 7) (context extended start) =
          some (zeroFields 10) := by
        rw [block k, ih.2]
        exact reset_loop
      have legal := (follow_segment extended decimal start 7 ih.1).mp (by simp [read])
      have index : start + 7 = boundary + 7 * (k + 1) := by dsimp [start]; omega
      refine ⟨index ▸ legal, ?_⟩
      rw [← index]
      exact Option.some.inj ((follow_segment_eq extended decimal start 7 legal).symm.trans read)
  apply (leastCopy_iff_checksAt extended).mpr
  intro i
  exact (atBlock (i + 1)).1 i (by omega)

/-- A word followed by a nonzero-leading route to reset can be used
as a whole term in a legal continuation. -/
theorem whole_word_of_reset_route (digits : ℕ → ℕ) (boundary : ℕ)
    (word : List (Fin 10)) (next : Fin 10) (tail : List (Fin 10)) (dest : Context)
    (checked : ∀ i < boundary, ChecksAt digits i) (nonzero : next.val ≠ 0)
    (reads : CertificateReset.follow word (context digits boundary) = some dest)
    (resets : CertificateReset.follow (next :: tail) dest = some (zeroFields 10)) :
    ∃ extended : ℕ → ℕ, LeastCopy extended ∧ (∀ i < boundary, extended i = digits i) ∧
      (∀ i (inside : i < word.length), extended (boundary + i) = word[i].val) ∧
      extended (boundary + word.length) ≠ 0 ∧
      (∀ bound, ∃ i ≥ bound, extended i ≠ 0) := by
  let combined := word ++ next :: tail
  have reaches : CertificateReset.follow combined (context digits boundary) = some (zeroFields 10) := by
    unfold combined
    rw [follow_append, reads]
    exact resets
  have value (i : ℕ) (inside : i < combined.length) :
      writeWord digits boundary combined (boundary + i) = combined[i].val := by
    have after : ¬ boundary + i < boundary := by omega
    simp [writeWord, after, List.getElem?_eq_getElem inside]
  let written := writeWord digits boundary combined
  let endAt := boundary + combined.length
  have writtenChecks := writeWord_checked digits boundary combined _ checked reaches
  have beforeEnd (i : ℕ) (inside : i < endAt) : repeatAfter written endAt i = written i := if_pos inside
  refine ⟨repeatAfter written endAt, repeatAfter_legal written endAt writtenChecks.1 writtenChecks.2,
    fun i before => (beforeEnd i (by dsimp [endAt]; omega)).trans (if_pos before),
    ?_, ?_, repeatAfter_frequent written endAt⟩
  · intro i inside
    have inCombined : i < combined.length := by simp [combined]; omega
    rw [beforeEnd _ (by dsimp [endAt]; omega)]
    change writeWord digits boundary combined (boundary + i) = _
    rw [value i inCombined]
    simp [combined, List.getElem_append_left inside]
  · have inCombined : word.length < combined.length := by simp [combined]
    rw [beforeEnd _ (by dsimp [endAt]; omega)]
    change writeWord digits boundary combined (boundary + word.length) ≠ 0
    rw [value word.length inCombined]
    simpa [combined, List.getElem_append_right] using nonzero

/-- After reading a word that ends at reset, the explicit reset loop
supplies a nonzero starting digit for the next term. -/
theorem whole_word_of_reset (digits : ℕ → ℕ) (boundary : ℕ) (word : List (Fin 10))
    (checked : ∀ i < boundary, ChecksAt digits i)
    (reads : CertificateReset.follow word (context digits boundary) = some (zeroFields 10)) :
    ∃ extended : ℕ → ℕ, LeastCopy extended ∧ (∀ i < boundary, extended i = digits i) ∧
      (∀ i (inside : i < word.length), extended (boundary + i) = word[i].val) ∧
      extended (boundary + word.length) ≠ 0 ∧
      (∀ bound, ∃ i ≥ bound, extended i ≠ 0) :=
  whole_word_of_reset_route digits boundary word 2 [0, 0, 2, 0, 0, 0] _
    checked (by decide) reads reset_loop

/-- A witness boundary with a nonzero next digit supplies an
admissible continuation for any accepted word reaching that boundary. -/
theorem whole_word_at_witness (resetWords : CertificateReset.ResetWords)
    (witness : ℕ → ℕ) (legal : LeastCopy witness) (offset : ℕ)
    (nonzero : witness offset ≠ 0)
    (digits : ℕ → ℕ) (boundary : ℕ) (word : List (Fin 10))
    (checked : ∀ i < boundary, ChecksAt digits i)
    (reads : CertificateReset.follow word (context digits boundary) =
      some (context (prependZeros witness 10) (10 + offset))) :
    ∃ extended : ℕ → ℕ, LeastCopy extended ∧ (∀ i < boundary, extended i = digits i) ∧
      (∀ i (inside : i < word.length), extended (boundary + i) = word[i].val) ∧
      extended (boundary + word.length) ≠ 0 ∧
      (∀ bound, ∃ i ≥ bound, extended i ≠ 0) := by
  let padded := prependZeros witness 10
  have paddedLegal := prependZeros_legal witness 10 (by decide) legal
  have zeros (i : ℕ) (hi : i < 10) : padded (10 - (i + 1)) = 0 := if_pos (by omega)
  obtain ⟨tail, _, resets⟩ :=
    segment_can_reset resetWords padded paddedLegal 10 (by decide) zeros offset 1
  let next : Fin 10 := ⟨padded (10 + offset), (paddedLegal _).1⟩
  have atNext : next.val = witness offset := by
    have after : ¬ 10 + offset < 10 := by omega
    simp [next, padded, prependZeros, after]
  exact whole_word_of_reset_route digits boundary word next tail _ checked
    (atNext.symm ▸ nonzero) reads resets

end StreamReset
