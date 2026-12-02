import StreamReset
import DecimalPumping

namespace PackedPumping

open DiagramPreimage DiagramPreimage.Replay

def step (source : Context) (digit : ℕ) : Option Context :=
  if decimal : digit < 10 then move (digitFieldMap ⟨digit, decimal⟩) source
  else none

theorem run_map (word : List (Fin 10)) (source : Context) :
    DecimalPumping.run step source (word.map Fin.val) =
      CertificateReset.follow word source := by
  induction word generalizing source with
  | nil => rfl
  | cons digit rest ih =>
    simp only [List.map_cons, DecimalPumping.run, CertificateReset.follow]
    have atDigit : step source digit.val = move (digitFieldMap digit) source :=
      dif_pos digit.isLt
    rw [atDigit]
    cases move (digitFieldMap digit) source with
    | none => rfl
    | some next => exact ih next

private theorem mapped_digits_bound (word : List (Fin 10)) :
    ∀ x ∈ word.map Fin.val, x < 10 := by
  intro x member
  obtain ⟨digit, _, rfl⟩ := List.mem_map.mp member
  exact digit.isLt

/-- Pumping a nonzero-leading packed loop gives infinitely many
distinct decimal values reaching a chosen destination. -/
theorem infinitelyMany_terms (source destination : Context)
    (first : Fin 10) (loopTail tail : List (Fin 10)) (leading : first.val ≠ 0)
    (returns : CertificateReset.follow (first :: loopTail) source = some source)
    (reaches : CertificateReset.follow tail source = some destination) (minLength : ℕ) :
    { value | minLength ≤ (Nat.digits 10 value).length ∧
      DecimalPumping.run step source (Nat.digits 10 value).reverse = some destination }.Infinite := by
  exact DecimalPumping.infinitelyMany_long_terms step source destination first.val
    (loopTail.map Fin.val) (tail.map Fin.val) leading (mapped_digits_bound (first :: loopTail))
    (mapped_digits_bound tail) ((run_map (first :: loopTail) source).trans returns)
    ((run_map tail source).trans reaches) minLength

theorem infinitelyMany_from_reset (destination : Context) (tail : List (Fin 10))
    (reaches : CertificateReset.follow tail (zeroFields 10) = some destination) (minLength : ℕ) :
    { value | minLength ≤ (Nat.digits 10 value).length ∧
      DecimalPumping.run step (zeroFields 10) (Nat.digits 10 value).reverse = some destination }.Infinite :=
  infinitelyMany_terms (zeroFields 10) destination 2 [0, 0, 2, 0, 0, 0] tail
    (by decide) StreamReset.reset_loop reaches minLength

theorem infinitelyMany_to_witness (digits : ℕ → ℕ) (legal : LocalDigits.LeastCopy digits)
    (boundary minLength : ℕ) :
    { value | minLength ≤ (Nat.digits 10 value).length ∧
      DecimalPumping.run step (zeroFields 10) (Nat.digits 10 value).reverse =
        some (PackedPrefix.context (StreamReset.prependZeros digits 10) (10 + boundary)) }.Infinite := by
  obtain ⟨tail, _, reaches, _⟩ := StreamReset.padded_segment_from_reset digits legal boundary
  exact infinitelyMany_from_reset _ tail reaches minLength

theorem infinitelyMany_to_reset (bytes : ByteArray) (accepted : check bytes = true)
    (digits : ℕ → ℕ) (legal : LocalDigits.LeastCopy digits)
    (firstBoundary laterBoundary minLength : ℕ)
    (later : firstBoundary < laterBoundary) (leading : digits firstBoundary ≠ 0)
    (same : PackedPrefix.context (StreamReset.prependZeros digits 10) (10 + laterBoundary) =
      PackedPrefix.context (StreamReset.prependZeros digits 10) (10 + firstBoundary)) :
    { value | minLength ≤ (Nat.digits 10 value).length ∧
      DecimalPumping.run step (PackedPrefix.context (StreamReset.prependZeros digits 10) (10 + firstBoundary))
        (Nat.digits 10 value).reverse = some (zeroFields 10) }.Infinite := by
  let padded := StreamReset.prependZeros digits 10
  have paddedLegal := StreamReset.prependZeros_legal digits 10 (by decide) legal
  have starts : padded (10 + firstBoundary) ≠ 0 := by
    have after : ¬ 10 + firstBoundary < 10 := by omega
    simpa [padded, StreamReset.prependZeros, after] using leading
  obtain ⟨loop, nonempty, first, returns⟩ :=
    StreamReset.loop_of_equal_context padded paddedLegal (10 + firstBoundary) (10 + laterBoundary)
      (by omega) starts same
  obtain ⟨tail, _, reaches⟩ :=
    StreamReset.reset_word_of_padded_stream bytes accepted digits legal firstBoundary
  cases loop with
  | nil => simp at nonempty
  | cons digit rest =>
    exact infinitelyMany_terms _ _ digit rest tail (by simpa using first) returns reaches minLength

end PackedPumping
