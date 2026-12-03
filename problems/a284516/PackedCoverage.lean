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

def PossibleTerm (value : ℕ) : Prop :=
  0 < value ∧ ∃ digits k, LocalDigits.LeastCopy digits ∧ WordAt digits k (decimal value) ∧
    0 < digits (k + (decimal value).length)

theorem wordAt_leading (digits : ℕ → ℕ) (start value : ℕ) (positive : 0 < value)
    (written : WordAt digits start (decimal value)) : digits start ≠ 0 := by
  have nonempty : Nat.digits 10 value ≠ [] :=
    Nat.digits_ne_nil_iff_ne_zero.mpr positive.ne'
  have len : 0 < (decimal value).length := by
    simpa [decimal] using List.length_pos_iff.mpr nonempty
  have first := written ⟨0, len⟩
  change digits (start + 0) = (decimal value)[0] at first
  rw [Nat.add_zero, List.getElem_zero] at first
  unfold decimal at first
  rw [List.head_eq_getLast_reverse] at first
  have leading : digits start = (Nat.digits 10 value).getLast nonempty := by simpa using first
  exact leading ▸ Nat.getLast_digit_ne_zero 10 positive.ne'

theorem route_after_reachable_witness (reach : CertificateReset.ResetReachability)
    (digits : ℕ → ℕ) (legal : LocalDigits.LeastCopy digits) (offset : ℕ)
    (leading : digits offset ≠ 0) :
    ∃ (next : Fin 10) (tail : List (Fin 10)), next.val ≠ 0 ∧
      CertificateReset.follow (next :: tail)
        (PackedPrefix.context (prependZeros digits 10) (10 + offset)) = some (zeroFields 10) := by
  let padded := prependZeros digits 10
  have checks := (LocalDigits.leastCopy_iff_checksAt padded).mp
    (prependZeros_legal digits 10 (by decide) legal)
  let next : Fin 10 := ⟨padded (10 + offset), (checks _).1⟩
  have atNext : next.val = digits offset := by
    have after : ¬ 10 + offset < 10 := by omega
    simp [next, padded, prependZeros, after]
  obtain ⟨tail, resets⟩ := reset_reachable_of_padded_stream reach digits legal (offset + 1)
  have step : move (digitFieldMap next) (PackedPrefix.context padded (10 + offset)) =
      some (PackedPrefix.context padded (10 + (offset + 1))) := by
    rw [← Nat.add_assoc]
    exact PackedPrefix.move_eq_next padded (10 + offset) (fun j _ => checks j) (checks _)
  refine ⟨next, tail, atNext.symm ▸ leading, ?_⟩
  change CertificateReset.follow (next :: tail) (PackedPrefix.context padded (10 + offset)) = _
  rw [CertificateReset.follow, step]
  exact resets

theorem route_after_witness (resetWords : CertificateReset.ResetWords)
    (digits : ℕ → ℕ) (legal : LocalDigits.LeastCopy digits) (offset : ℕ)
    (leading : digits offset ≠ 0) :
    ∃ (next : Fin 10) (tail : List (Fin 10)), next.val ≠ 0 ∧
      CertificateReset.follow (next :: tail)
        (PackedPrefix.context (prependZeros digits 10) (10 + offset)) = some (zeroFields 10) :=
  route_after_reachable_witness resetWords.reachability digits legal offset leading

theorem coverage_of_reset_reachability (reach : CertificateReset.ResetReachability)
    (terms : ℕ → ℕ) (earliest : IsEarliest terms) :
    ∀ value, PossibleTerm value → value ∈ Set.range terms := by
  obtain ⟨digits, legal, written⟩ := earliest.1.2.2.2
  let padded := prependZeros digits 10
  have checks := (LocalDigits.leastCopy_iff_checksAt padded).mp
    (prependZeros_legal digits 10 (by decide) legal)
  let contexts (i : ℕ) := PackedPrefix.context padded (10 + boundary terms (i + 1))
  have greedy := greedy_after_initial terms digits earliest legal written
  have injective : Function.Injective (fun i => terms (i + 1)) :=
    fun _ _ eq => Nat.succ.inj (earliest.1.2.2.1 eq)
  let _ := PackedPumping.fields_finite digitWidth 10
  have resets (source : Context) (recurs : GreedyRecurrence.Recurrent contexts source) :
      GreedyRecurrence.ManyTerms (fun i => terms (i + 1)) contexts Admits source (zeroFields 10) := by
    obtain ⟨i, hi⟩ := recurs.nonempty
    obtain ⟨j, hj, later⟩ := recurs.exists_gt i
    change contexts i = source at hi
    change contexts j = source at hj
    have starts := wordAt_leading digits _ _ (earliest.1.2.1 (i + 1)) (written (i + 1))
    have increasing : StrictMono (boundary terms) := strictMono_nat_of_lt_succ fun k => by
      have positive := earliest.1.2.1 k
      have len : 0 < (Nat.digits 10 (terms k)).length :=
        List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr positive.ne')
      rw [boundary_succ]
      simp only [decimal, List.length_reverse]
      omega
    have many := PackedPumping.infinitelyMany_to_reachable_reset reach digits legal
      (boundary terms (i + 1)) (boundary terms (j + 1)) 20
      (increasing (by omega)) starts (hj.trans hi.symm)
    rw [← hi]
    exact many_of_long_runs terms digits legal written padded (10 + boundary terms (i + 1))
      (fun k _ => checks k) _ 2 [0, 0, 2, 0, 0, 0] (by decide) reset_loop (by simpa [decimal] using many)
  have access (value : ℕ) (possible : PossibleTerm value ∧ value ≠ 1) :
      ∃ source, Admits source value ∧
        GreedyRecurrence.ManyTerms (fun i => terms (i + 1)) contexts Admits (zeroFields 10) source := by
    obtain ⟨⟨positive, witness, offset, legalWitness, word, following⟩, notInitial⟩ := possible
    let route := prependZeros witness 10
    let source := PackedPrefix.context route (10 + offset)
    let dest := PackedPrefix.context route (10 + (offset + (decimal value).length))
    have run : DecimalPumping.run PackedPumping.step source (decimal value) = some dest := by
      unfold source dest
      rw [← Nat.add_assoc]
      exact run_wordAt route (prependZeros_legal witness 10 (by decide) legalWitness) _ _
        (padded_wordAt witness offset _ word)
    obtain ⟨next, tail, nonzero, comesBack⟩ :=
      route_after_reachable_witness reach witness legalWitness _ following.ne'
    obtain ⟨first, rest, firstNonzero, sourceReset⟩ :=
      route_after_reachable_witness reach witness legalWitness offset
        (wordAt_leading witness offset value positive word)
    refine ⟨source, ⟨positive, notInitial, dest, next, tail, nonzero, run, comesBack⟩, ?_⟩
    let zeroStream : ℕ → ℕ := fun _ => 0
    have zeroContext := context_eq_zero zeroStream 10 (by decide) (fun _ _ => rfl)
    rw [← zeroContext]
    apply many_of_long_runs terms digits legal written zeroStream 10
      (fun k _ => ⟨by decide, fun j earlier _ => by change 1 ≤ k - j; omega, fun _ _ _ => Or.inl rfl⟩)
      source first rest firstNonzero sourceReset
    rw [zeroContext]
    simpa [decimal, source, route] using PackedPumping.infinitelyMany_to_witness witness legalWitness offset 20
  intro value possible
  by_cases initial : value = 1
  · exact ⟨0, earliest.1.1.trans initial.symm⟩
  · obtain ⟨i, occurs⟩ := GreedyRecurrence.coverage_of_reset (fun i => terms (i + 1)) contexts
      Admits injective greedy (zeroFields 10) (fun x => PossibleTerm x ∧ x ≠ 1)
      resets access value ⟨possible, initial⟩
    exact ⟨i + 1, occurs⟩

theorem coverage_of_reset_words (resetWords : CertificateReset.ResetWords)
    (terms : ℕ → ℕ) (earliest : IsEarliest terms) :
    ∀ value, PossibleTerm value → value ∈ Set.range terms :=
  coverage_of_reset_reachability resetWords.reachability terms earliest

theorem earliest_exists : ∃ terms, IsEarliest terms := by
  classical
  let Family := { a : ℕ → ℕ // Admissible a }
  let choices (n : ℕ) (prior : Family) (value : ℕ) :=
    ∃ other : Family, (∀ i < n, other.val i = prior.val i) ∧ other.val n = value
  have inhabited (n : ℕ) (prior : Family) : ∃ value, choices n prior value :=
    ⟨prior.val n, prior, fun _ _ => rfl, rfl⟩
  let next (n : ℕ) (prior : Family) : Family :=
    Classical.choose (Nat.find_spec (inhabited n prior))
  have nextSpec (n : ℕ) (prior : Family) :
      (∀ i < n, (next n prior).val i = prior.val i) ∧
        (next n prior).val n = Nat.find (inhabited n prior) :=
    Classical.choose_spec (Nat.find_spec (inhabited n prior))
  let seed : Family := ⟨Classical.choose admissible_exists, Classical.choose_spec admissible_exists⟩
  let stage : ℕ → Family := fun n => Nat.rec seed next n
  let terms (i : ℕ) := (stage (i + 1)).val i
  have stable (n : ℕ) : ∀ i < n, terms i = (stage n).val i := by
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      by_cases last : i = n
      · subst i; rfl
      · have early : i < n := by omega
        exact (ih i early).trans ((nextSpec n (stage n)).1 i early).symm
  have admissible := admissible_of_prefixes terms (fun n => ⟨(stage n).val, (stage n).property, stable n⟩)
  refine ⟨terms, admissible, ?_⟩
  intro other legal n agrees
  have allowed : choices n (stage n) (other n) :=
    ⟨⟨other, legal⟩, fun i hi => (agrees i hi).symm.trans (stable n i hi), rfl⟩
  exact ((nextSpec n (stage n)).2).trans_le (Nat.find_min' (inhabited n (stage n)) allowed)

theorem coverage_of_check (bytes : ByteArray) (accepted : check bytes = true)
    (terms : ℕ → ℕ) (earliest : IsEarliest terms) :
    ∀ value, PossibleTerm value → value ∈ Set.range terms :=
  coverage_of_reset_words (CertificateReset.reset_word_of_check bytes accepted) terms earliest

theorem corrected_main_of_check (bytes : ByteArray) (accepted : check bytes = true) :
    ∃ terms, IsEarliest terms ∧ ∀ value, PossibleTerm value → value ∈ Set.range terms := by
  obtain ⟨terms, earliest⟩ := earliest_exists
  exact ⟨terms, earliest, coverage_of_check bytes accepted terms earliest⟩

theorem corrected_main_of_reset_reachability (reach : CertificateReset.ResetReachability) :
    ∃ terms, IsEarliest terms ∧ ∀ value, PossibleTerm value → value ∈ Set.range terms := by
  obtain ⟨terms, earliest⟩ := earliest_exists
  exact ⟨terms, earliest, coverage_of_reset_reachability reach terms earliest⟩

theorem corrected_main_of_reset_words (reset : CertificateReset.ResetWords) :
    ∃ terms, IsEarliest terms ∧ ∀ value, PossibleTerm value → value ∈ Set.range terms := by
  obtain ⟨terms, earliest⟩ := earliest_exists
  exact ⟨terms, earliest, coverage_of_reset_words reset terms earliest⟩

theorem corrected_main_of_tables (tables : Tables) (root : ℕ)
    (accepted : checkTables tables root = true) :
    ∃ terms, IsEarliest terms ∧ ∀ value, PossibleTerm value → value ∈ Set.range terms :=
  corrected_main_of_reset_words (CertificateReset.reset_words_of_tables tables root accepted)

theorem corrected_main_of_restricted_tables (tables : Tables) (root : ℕ)
    (accepted : checkTablesRestricted tables root = true) :
    ∃ terms, IsEarliest terms ∧ ∀ value, PossibleTerm value → value ∈ Set.range terms :=
  corrected_main_of_reset_words
    (CertificateReset.reset_words_of_verified {state | tables.eval root state = true}
      (checkTablesRestricted_sound tables root accepted))

end PackedCoverage
