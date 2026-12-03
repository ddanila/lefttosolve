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

theorem infinitelyMany_to_reachable_reset (reach : CertificateReset.ResetReachability)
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
  obtain ⟨tail, reaches⟩ :=
    StreamReset.reset_reachable_of_padded_stream reach digits legal firstBoundary
  cases loop with
  | nil => simp at nonempty
  | cons digit rest =>
    exact infinitelyMany_terms _ _ digit rest tail (by simpa using first) returns reaches minLength

theorem infinitelyMany_to_reset (resetWords : CertificateReset.ResetWords)
    (digits : ℕ → ℕ) (legal : LocalDigits.LeastCopy digits)
    (firstBoundary laterBoundary minLength : ℕ)
    (later : firstBoundary < laterBoundary) (leading : digits firstBoundary ≠ 0)
    (same : PackedPrefix.context (StreamReset.prependZeros digits 10) (10 + laterBoundary) =
      PackedPrefix.context (StreamReset.prependZeros digits 10) (10 + firstBoundary)) :
    { value | minLength ≤ (Nat.digits 10 value).length ∧
      DecimalPumping.run step (PackedPrefix.context (StreamReset.prependZeros digits 10) (10 + firstBoundary))
        (Nat.digits 10 value).reverse = some (zeroFields 10) }.Infinite :=
  infinitelyMany_to_reachable_reset resetWords.reachability digits legal
    firstBoundary laterBoundary minLength later leading same

/-- A successful numeric run reads only decimal digits and therefore
has a corresponding word over the packed automaton's alphabet. -/
theorem word_of_run (digits : List ℕ) (source target : Context)
    (accepted : DecimalPumping.run step source digits = some target) :
    ∃ word : List (Fin 10), word.map Fin.val = digits ∧
      CertificateReset.follow word source = some target := by
  induction digits generalizing source with
  | nil => exact ⟨[], rfl, accepted⟩
  | cons digit rest ih =>
    by_cases decimal : digit < 10
    · have moveResult : step source digit = move (digitFieldMap ⟨digit, decimal⟩) source :=
        dif_pos decimal
      rw [DecimalPumping.run, moveResult] at accepted
      cases edge : move (digitFieldMap ⟨digit, decimal⟩) source with
      | none => simp [edge] at accepted
      | some next =>
        rw [edge] at accepted
        obtain ⟨word, values, reaches⟩ := ih next accepted
        exact ⟨⟨digit, decimal⟩ :: word, by simp [values], by
          simp [CertificateReset.follow, edge, reaches]⟩
    · have rejects : step source digit = none := dif_neg decimal
      rw [DecimalPumping.run, rejects] at accepted
      contradiction

theorem long_run_destination (digits : List ℕ) (long : 20 ≤ digits.length)
    (left right : ℕ → ℕ) (n m : ℕ)
    (checkedLeft : ∀ i < n, LocalDigits.ChecksAt left i)
    (checkedRight : ∀ i < m, LocalDigits.ChecksAt right i)
    (destLeft destRight : Context)
    (leftRun : DecimalPumping.run step (PackedPrefix.context left n) digits = some destLeft)
    (rightRun : DecimalPumping.run step (PackedPrefix.context right m) digits = some destRight) :
    destLeft = destRight := by
  obtain ⟨word, values, acceptedLeft⟩ := word_of_run digits _ _ leftRun
  have acceptedRight := (run_map word (PackedPrefix.context right m)).symm.trans
    (values.symm ▸ rightRun)
  have length := congrArg List.length values
  simp only [List.length_map] at length
  exact StreamReset.long_word_destination word (length.symm ▸ long)
    left right n m checkedLeft checkedRight destLeft destRight acceptedLeft acceptedRight

theorem fields_finite (width : ℕ → ℕ) (n : ℕ) : Finite (Fields width n) := by
  induction n with
  | zero => change Finite PUnit; infer_instance
  | succ n ih =>
    let _ := ih
    change Finite (Fin (width n) × Fields width n)
    infer_instance

/-- If a long decimal value reaches its intended context from one
checked prefix, its occurrence in the sequence has that destination. -/
theorem endsAt_of_long_term (digits : ℕ → ℕ) (checked : ∀ i, LocalDigits.ChecksAt digits i)
    (boundary terms : ℕ → ℕ)
    (actual : ∀ i, DecimalPumping.run step (PackedPrefix.context digits (boundary i))
      (Nat.digits 10 (terms i)).reverse = some (PackedPrefix.context digits (boundary (i + 1))))
    (witness : ℕ → ℕ) (start value : ℕ) (destination : Context)
    (witnessChecked : ∀ i < start, LocalDigits.ChecksAt witness i)
    (long : 20 ≤ (Nat.digits 10 value).length)
    (candidate : DecimalPumping.run step (PackedPrefix.context witness start)
      (Nat.digits 10 value).reverse = some destination)
    (i : ℕ) (occurs : terms i = value) :
    PackedPrefix.context digits (boundary (i + 1)) = destination := by
  have observed := actual i
  rw [occurs] at observed
  exact long_run_destination _ (by simpa using long) digits witness (boundary i) start
    (fun j _ => checked j) witnessChecked _ _ observed candidate

end PackedPumping
