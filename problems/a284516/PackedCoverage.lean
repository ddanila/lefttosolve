import AdmissibleTail
import PackedPumping
import GreedyRecurrence

namespace PackedCoverage

open AdmissibleTail StreamReset DiagramPreimage DiagramPreimage.Replay

def IsEarliest (terms : ℕ → ℕ) : Prop :=
  Admissible terms ∧ ∀ other, Admissible other → ∀ n,
    (∀ i < n, terms i = other i) → terms n ≤ other n

def Admits (source : Context) (value : ℕ) : Prop :=
  0 < value ∧ value ≠ 1 ∧ ∃ (dest : Context) (next : Fin 10) (tail : List (Fin 10)),
    next.val ≠ 0 ∧ DecimalPumping.run PackedPumping.step source (decimal value) = some dest ∧
      CertificateReset.follow (next :: tail) dest = some (zeroFields 10)

theorem run_wordAt (digits : ℕ → ℕ) (legal : LocalDigits.LeastCopy digits)
    (start : ℕ) (word : List ℕ) (written : WordAt digits start word) :
    DecimalPumping.run PackedPumping.step (PackedPrefix.context digits start) word =
      some (PackedPrefix.context digits (start + word.length)) := by
  let bounded (i : ℕ) := (legal i).1
  let input := segment digits bounded start word.length
  have values : input.map Fin.val = word := by
    apply List.ext_getElem (by simp [input, segment_length])
    intro i hi hj
    rw [List.getElem_map]
    exact (segment_get digits bounded start word.length i (by simpa using hi)).trans
      (written ⟨i, hj⟩)
  rw [← values, PackedPumping.run_map]
  have length : (input.map Fin.val).length = word.length := congrArg List.length values
  rw [length]
  exact follow_segment_eq digits bounded start word.length
    (fun i _ => (LocalDigits.leastCopy_iff_checksAt digits).mp legal i)

theorem padded_wordAt (digits : ℕ → ℕ) (start : ℕ) (word : List ℕ)
    (written : WordAt digits start word) : WordAt (prependZeros digits 10) (10 + start) word := by
  intro i
  have after : ¬ (10 + start) + i.val < 10 := by omega
  have position : (10 + start) + i.val - 10 = start + i.val := by omega
  simpa [prependZeros, after, position] using written i

theorem actual_run (terms digits : ℕ → ℕ) (legal : LocalDigits.LeastCopy digits)
    (written : ∀ i, WordAt digits (boundary terms i) (decimal (terms i))) (i : ℕ) :
    DecimalPumping.run PackedPumping.step
      (PackedPrefix.context (prependZeros digits 10) (10 + boundary terms i)) (decimal (terms i)) =
      some (PackedPrefix.context (prependZeros digits 10) (10 + boundary terms (i + 1))) := by
  rw [boundary_succ, ← Nat.add_assoc]
  exact run_wordAt _ (prependZeros_legal digits 10 (by decide) legal) _ _
    (padded_wordAt digits _ _ (written i))

theorem greedy_after_initial (terms digits : ℕ → ℕ) (earliest : IsEarliest terms)
    (legal : LocalDigits.LeastCopy digits)
    (written : ∀ i, WordAt digits (boundary terms i) (decimal (terms i))) :
    GreedyRecurrence.Greedy (fun i => terms (i + 1))
      (fun i => PackedPrefix.context (prependZeros digits 10) (10 + boundary terms (i + 1))) Admits := by
  intro i candidate fresh eligible
  obtain ⟨positive, notInitial, dest, next, tail, nonzero, run, resets⟩ := eligible
  obtain ⟨word, repr, reads⟩ := PackedPumping.word_of_run _ _ _ run
  have unused (j : ℕ) (before : j < i + 1) : terms j ≠ candidate := by
    cases j with
    | zero => rw [earliest.1.1]; exact Ne.symm notInitial
    | succ j => exact fresh j (by omega)
  obtain ⟨other, admissible, agrees, atNext⟩ :=
    complete_packed_candidate terms earliest.1 (i + 1) candidate (by omega) positive unused
      digits legal written word repr next tail dest nonzero reads resets
  rw [← atNext]
  exact earliest.2 other admissible (i + 1) (fun j hj => (agrees j hj).symm)

theorem many_of_long_runs (terms digits : ℕ → ℕ) (legal : LocalDigits.LeastCopy digits)
    (written : ∀ i, WordAt digits (boundary terms i) (decimal (terms i)))
    (witness : ℕ → ℕ) (start : ℕ) (checked : ∀ i < start, LocalDigits.ChecksAt witness i)
    (dest : Context) (next : Fin 10) (tail : List (Fin 10)) (nonzero : next.val ≠ 0)
    (resets : CertificateReset.follow (next :: tail) dest = some (zeroFields 10))
    (many : { value | 20 ≤ (decimal value).length ∧
      DecimalPumping.run PackedPumping.step (PackedPrefix.context witness start)
        (decimal value) = some dest }.Infinite) :
    GreedyRecurrence.ManyTerms (fun i => terms (i + 1))
      (fun i => PackedPrefix.context (prependZeros digits 10) (10 + boundary terms (i + 1)))
      Admits (PackedPrefix.context witness start) dest := by
  apply many.mono
  rintro value ⟨long, run⟩
  have positive : 0 < value := by
    refine Nat.pos_of_ne_zero (fun eq => ?_)
    subst value
    simp [decimal] at long
  have notInitial : value ≠ 1 := by
    intro eq
    subst value
    exact (by decide : ¬20 ≤ (decimal 1).length) long
  refine ⟨⟨positive, notInitial, dest, next, tail, nonzero, run, resets⟩, ?_⟩
  intro i occurs
  let padded := prependZeros digits 10
  have padChecks := (LocalDigits.leastCopy_iff_checksAt padded).mp
    (prependZeros_legal digits 10 (by decide) legal)
  exact PackedPumping.endsAt_of_long_term padded padChecks (fun j => 10 + boundary terms j)
    terms (actual_run terms digits legal written) witness start value dest checked
    (by simpa [decimal] using long) run (i + 1) occurs

end PackedCoverage
