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

theorem reset_word_of_stream (bytes : ByteArray) (accepted : check bytes = true)
    (digits : ℕ → ℕ) (legal : LeastCopy digits) (start : ℕ) (room : 10 ≤ start)
    (zeros : ∀ i < 10, digits (start - (i + 1)) = 0) (offset : ℕ) :
    ∃ word, word.length ≤ 25 ∧
      CertificateReset.follow word (context digits (start + offset)) = some (zeroFields 10) := by
  have checks := (leastCopy_iff_checksAt digits).mp legal
  exact CertificateReset.reset_word_of_check bytes accepted (fun i => context digits (start + i))
    (by simpa using context_eq_zero digits start room zeros)
    (fun i => ⟨⟨digits (start + i), (checks _).1⟩,
      move_eq_next digits (start + i) (fun j _ => checks j) (checks _)⟩) offset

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

/-- Prepending ten zeros puts the original start at a reset boundary. -/
theorem reset_word_of_padded_stream (bytes : ByteArray) (accepted : check bytes = true)
    (digits : ℕ → ℕ) (legal : LeastCopy digits) (n : ℕ) :
    ∃ word, word.length ≤ 25 ∧
      CertificateReset.follow word (context (prependZeros digits 10) (10 + n)) =
        some (zeroFields 10) := by
  apply reset_word_of_stream bytes accepted _ (prependZeros_legal digits 10 (by decide) legal)
    10 (by decide) _ n
  intro i inside
  exact if_pos (by omega)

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

end StreamReset
