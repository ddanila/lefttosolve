import TermTail

namespace AdmissibleTail

open StreamReset

def decimal (value : ℕ) : List ℕ := (Nat.digits 10 value).reverse

def boundary (terms : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, (decimal (terms j)).length

def WordAt (digits : ℕ → ℕ) (start : ℕ) (word : List ℕ) : Prop :=
  ∀ i : Fin word.length, digits (start + i.val) = word[i]

def Admissible (terms : ℕ → ℕ) : Prop :=
  terms 0 = 1 ∧ (∀ n, 0 < terms n) ∧ Function.Injective terms ∧
    ∃ digits, LocalDigits.LeastCopy digits ∧ ∀ n, WordAt digits (boundary terms n) (decimal (terms n))

theorem boundary_succ (terms : ℕ → ℕ) (n : ℕ) :
    boundary terms (n + 1) = boundary terms n + (decimal (terms n)).length :=
  Finset.sum_range_succ _ _

theorem boundary_congr (left right : ℕ → ℕ) (n : ℕ) (agree : ∀ i < n, left i = right i) :
    boundary left n = boundary right n := by
  apply Finset.sum_congr rfl
  intro i member
  rw [agree i (Finset.mem_range.mp member)]

theorem wordAt_of_segment (digits : ℕ → ℕ) (decimalDigits : ∀ i, digits i < 10)
    (start length : ℕ) (word : List ℕ)
    (repr : word = (segment digits decimalDigits start length).map Fin.val) :
    WordAt digits start word := by
  subst word
  intro i
  have inside : i.val < (segment digits decimalDigits start length).length := by simpa using i.isLt
  change digits (start + i.val) = ((segment digits decimalDigits start length).map Fin.val)[i.val]
  rw [List.getElem_map]
  exact (segment_get digits decimalDigits start length i.val inside).symm

/-- Complete a finite term prefix whose ending digit boundary has a
nonzero next digit in an infinite legal stream. -/
theorem complete (terms : ℕ → ℕ) (n : ℕ) (nonempty : 0 < n)
    (first : terms 0 = 1) (positive : ∀ i < n, 0 < terms i)
    (distinct : ∀ i < n, ∀ j < n, terms i = terms j → i = j)
    (digits : ℕ → ℕ) (legal : LocalDigits.LeastCopy digits)
    (written : ∀ i < n, WordAt digits (boundary terms i) (decimal (terms i)))
    (next : digits (boundary terms n) ≠ 0)
    (frequent : ∀ bound, ∃ i ≥ bound, digits i ≠ 0) :
    ∃ extension, Admissible extension ∧ ∀ i < n, extension i = terms i := by
  let longest := (Finset.range n).sup (fun i => (Nat.digits 10 (terms i)).length)
  let bounded (i : ℕ) := (legal i).1
  obtain ⟨cuts, tail, firstCut, cutsGrow, tailDistinct, tailPositive, word⟩ :=
    TermTail.split digits bounded (boundary terms n) longest next frequent
  let extension (i : ℕ) := if i < n then terms i else tail (i - n)
  have before (i : ℕ) (hi : i < n) : extension i = terms i := if_pos hi
  have after (i : ℕ) (hi : n ≤ i) : extension i = tail (i - n) := if_neg (Nat.not_lt.mpr hi)
  have short (i : ℕ) (hi : i < n) : (Nat.digits 10 (terms i)).length ≤ longest :=
    Finset.le_sup (f := fun i => (Nat.digits 10 (terms i)).length) (Finset.mem_range.mpr hi)
  have beginTail (i : ℕ) : boundary extension (n + i) = cuts i := by
    induction i with
    | zero => exact (boundary_congr extension terms n before).trans firstCut.symm
    | succ i ih =>
      rw [show n + (i + 1) = (n + i) + 1 by omega, boundary_succ, ih, after _ (by omega),
        Nat.add_sub_cancel_left]
      have length := congrArg List.length (word i)
      simp only [List.length_reverse, List.length_map, segment_length] at length
      unfold decimal
      rw [List.length_reverse, length]
      have grows : cuts i < cuts (i + 1) := cutsGrow (Nat.lt_succ_self i)
      omega
  have injective : Function.Injective extension := by
    intro i j same
    by_cases hi : i < n <;> by_cases hj : j < n
    · exact distinct i hi j hj ((before i hi).symm.trans (same.trans (before j hj)))
    · have eq := (before i hi).symm.trans (same.trans (after j (by omega)))
      have tooLong := (tailPositive (j - n)).2
      rw [← eq] at tooLong
      exact False.elim (Nat.not_lt_of_ge (short i hi) tooLong)
    · have eq := (before j hj).symm.trans (same.symm.trans (after i (by omega)))
      have tooLong := (tailPositive (i - n)).2
      rw [← eq] at tooLong
      exact False.elim (Nat.not_lt_of_ge (short j hj) tooLong)
    · have equal := tailDistinct ((after i (by omega)).symm.trans (same.trans (after j (by omega))))
      omega
  refine ⟨extension, ⟨(before 0 nonempty).trans first, ?_, injective, digits, legal, ?_⟩, before⟩
  · intro i
    by_cases hi : i < n
    · rw [before i hi]
      exact positive i hi
    · rw [after i (by omega)]
      exact (tailPositive _).1
  · intro i
    by_cases hi : i < n
    · rw [before i hi, boundary_congr extension terms i (fun j hj => before j (by omega))]
      exact written i hi
    · have reindex : i = n + (i - n) := by omega
      obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, reindex⟩
      rw [beginTail, after _ (by omega), Nat.add_sub_cancel_left]
      exact wordAt_of_segment digits bounded _ _ _ (word j)

/-- Replace a term after the initial one and retain a legal full
sequence whenever the replacement has a compatible digit witness. -/
theorem complete_candidate (terms : ℕ → ℕ) (admissible : Admissible terms)
    (n candidate : ℕ) (afterFirst : 0 < n) (positive : 0 < candidate)
    (fresh : ∀ i < n, terms i ≠ candidate)
    (digits : ℕ → ℕ) (legal : LocalDigits.LeastCopy digits)
    (written : ∀ i < n, WordAt digits (boundary terms i) (decimal (terms i)))
    (candidateAt : WordAt digits (boundary terms n) (decimal candidate))
    (next : digits (boundary terms n + (decimal candidate).length) ≠ 0)
    (frequent : ∀ bound, ∃ i ≥ bound, digits i ≠ 0) :
    ∃ extension, Admissible extension ∧ (∀ i < n, extension i = terms i) ∧
      extension n = candidate := by
  let replaced (i : ℕ) := if i < n then terms i else candidate
  have keep (i : ℕ) (hi : i < n) : replaced i = terms i := if_pos hi
  have atN : replaced n = candidate := if_neg (Nat.lt_irrefl n)
  have sameBoundary (i : ℕ) (hi : i ≤ n) : boundary replaced i = boundary terms i :=
    boundary_congr replaced terms i (fun j hj => keep j (Nat.lt_of_lt_of_le hj hi))
  have nextBoundary : boundary replaced (n + 1) = boundary terms n + (decimal candidate).length := by
    rw [boundary_succ, sameBoundary n le_rfl, atN]
  have result := complete replaced (n + 1) (by omega) ((keep 0 afterFirst).trans admissible.1)
    ?_ ?_ digits legal ?_ (nextBoundary.symm ▸ next) frequent
  · obtain ⟨extension, legalExtension, agrees⟩ := result
    exact ⟨extension, legalExtension, fun i hi => (agrees i (by omega)).trans (keep i hi),
      (agrees n (by omega)).trans atN⟩
  · intro i hi
    by_cases earlier : i < n
    · exact (keep i earlier).symm ▸ admissible.2.1 i
    · have eq : i = n := by omega
      exact eq.symm ▸ (atN.symm ▸ positive)
  · intro i hi j hj same
    by_cases ib : i < n <;> by_cases jb : j < n
    · exact admissible.2.2.1 ((keep i ib).symm.trans (same.trans (keep j jb)))
    · have eq : j = n := by omega
      subst j
      exact (fresh i ib ((keep i ib).symm.trans (same.trans atN))).elim
    · have eq : i = n := by omega
      subst i
      exact (fresh j jb ((keep j jb).symm.trans (same.symm.trans atN))).elim
    · omega
  · intro i hi
    rw [sameBoundary i (by omega)]
    by_cases earlier : i < n
    · rw [keep i earlier]
      exact written i earlier
    · have eq : i = n := by omega
      subst i
      rwa [atN]

theorem boundary_mono (terms : ℕ → ℕ) : Monotone (boundary terms) :=
  monotone_nat_of_le_succ (fun i => by rw [boundary_succ]; omega)

theorem boundary_positive (terms : ℕ → ℕ) (first : terms 0 = 1) {n : ℕ} (hn : 0 < n) :
    0 < boundary terms n := by
  have one : boundary terms 1 = 1 := by simp [boundary, decimal, first]
  have bound := boundary_mono terms (show 1 ≤ n by omega)
  omega

/-- A padded digit witness with the original prefix, candidate digits,
and a nonzero continuation gives an admissible replacement. -/
theorem complete_padded_candidate (terms : ℕ → ℕ) (admissible : Admissible terms)
    (n candidate : ℕ) (afterFirst : 0 < n) (positive : 0 < candidate)
    (fresh : ∀ i < n, terms i ≠ candidate)
    (original : ℕ → ℕ) (originalWords : ∀ i, WordAt original (boundary terms i) (decimal (terms i)))
    (extended : ℕ → ℕ) (legal : LocalDigits.LeastCopy extended)
    (kept : ∀ i < 10 + boundary terms n, extended i = prependZeros original 10 i)
    (candidateAt : WordAt extended (10 + boundary terms n) (decimal candidate))
    (next : extended (10 + boundary terms n + (decimal candidate).length) ≠ 0)
    (frequent : ∀ bound, ∃ i ≥ bound, extended i ≠ 0) :
    ∃ extension, Admissible extension ∧ (∀ i < n, extension i = terms i) ∧
      extension n = candidate := by
  let digits (i : ℕ) := extended (10 + i)
  have originalFirst : original 0 = 1 := by
    have starts := originalWords 0
    rw [admissible.1] at starts
    exact starts ⟨0, by decide⟩
  have agrees (i : ℕ) (hi : i < boundary terms n) : digits i = original i := by
    have keep := kept (10 + i) (by omega)
    have after : ¬ 10 + i < 10 := by omega
    simpa [digits, prependZeros, after] using keep
  have keptZeros (i : ℕ) (hi : i < 10) : extended i = 0 :=
    (kept i (by omega)).trans (if_pos hi)
  have first : extended 10 ≠ 0 := by
    have equal := agrees 0 (boundary_positive terms admissible.1 afterFirst)
    change extended 10 = original 0 at equal
    omega
  apply complete_candidate terms admissible n candidate afterFirst positive fresh digits
    (dropZeros_legal extended 10 legal keptZeros first)
  · intro j before index
    have endBefore := boundary_mono terms (show j + 1 ≤ n by omega)
    rw [boundary_succ] at endBefore
    exact (agrees _ (by have := index.isLt; omega)).trans (originalWords j index)
  · intro index
    have written := candidateAt index
    simpa only [digits, Nat.add_assoc] using written
  · simpa only [digits, Nat.add_assoc] using next
  · intro bound
    obtain ⟨i, later, nz⟩ := frequent (10 + bound)
    exact ⟨i - 10, by omega, by simpa [digits, show 10 + (i - 10) = i by omega] using nz⟩

theorem complete_packed_candidate (terms : ℕ → ℕ) (admissible : Admissible terms)
    (n candidate : ℕ) (afterFirst : 0 < n) (positive : 0 < candidate)
    (fresh : ∀ i < n, terms i ≠ candidate)
    (original : ℕ → ℕ) (legal : LocalDigits.LeastCopy original)
    (originalWords : ∀ i, WordAt original (boundary terms i) (decimal (terms i)))
    (word : List (Fin 10)) (representation : word.map Fin.val = decimal candidate)
    (next : Fin 10) (tail : List (Fin 10)) (destination : DiagramPreimage.Replay.Context)
    (nonzero : next.val ≠ 0)
    (reads : CertificateReset.follow word (PackedPrefix.context (prependZeros original 10)
      (10 + boundary terms n)) = some destination)
    (resets : CertificateReset.follow (next :: tail) destination = some (DiagramPreimage.zeroFields 10)) :
    ∃ extension, Admissible extension ∧ (∀ i < n, extension i = terms i) ∧
      extension n = candidate := by
  let padded := prependZeros original 10
  have checks := (LocalDigits.leastCopy_iff_checksAt padded).mp
    (prependZeros_legal original 10 (by decide) legal)
  obtain ⟨extended, extendedLegal, kept, wordAt, following, frequent⟩ :=
    whole_word_of_reset_route padded (10 + boundary terms n) word next tail destination
      (fun i _ => checks i) nonzero reads resets
  apply complete_padded_candidate terms admissible n candidate afterFirst positive fresh
    original originalWords extended extendedLegal kept _ _ frequent
  · rw [← representation]
    intro i
    have inside : i.val < word.length := by simpa using i.isLt
    change extended (10 + boundary terms n + i.val) = (word.map Fin.val)[i.val]
    rw [List.getElem_map]
    exact wordAt i.val inside
  · have length : word.length = (decimal candidate).length := by
      simpa using congrArg List.length representation
    simpa only [length] using following

/-- The word beginning with 1 gives an explicit checked seed,
after which the reset loop supplies infinitely many cut positions. -/
theorem admissible_exists : ∃ terms, Admissible terms := by
  let zeros : ℕ → ℕ := fun _ => 0
  let seed : List (Fin 10) := [1, 2, 1, 3, 2, 0, 0, 3, 0, 0, 0, 0]
  have zeroContext := context_eq_zero zeros 10 (by decide) (fun _ _ => rfl)
  have prefixChecks : ∀ i < 10, LocalDigits.ChecksAt zeros i := by
    intro i _
    exact ⟨by decide, fun j earlier _ => by change 1 ≤ i - j; omega, fun _ _ _ => Or.inl rfl⟩
  have reaches : CertificateReset.follow seed (PackedPrefix.context zeros 10) =
      some (DiagramPreimage.zeroFields 10) := by
    rw [zeroContext]
    rfl
  let written := writeWord zeros 10 seed
  let extended := repeatAfter written (10 + seed.length)
  have checked := writeWord_checked zeros 10 seed _ prefixChecks reaches
  have legal := repeatAfter_legal written (10 + seed.length) checked.1 checked.2
  have padded (i : ℕ) (hi : i < 10) : extended i = 0 := by
    have inSeed : i < 10 + seed.length := by omega
    exact (if_pos inSeed : extended i = written i).trans (if_pos hi)
  have first : extended 10 ≠ 0 := by decide
  let digits (i : ℕ) := extended (10 + i)
  have originalLegal := dropZeros_legal extended 10 legal padded first
  have frequent (bound : ℕ) : ∃ i ≥ bound, digits i ≠ 0 := by
    obtain ⟨i, later, nz⟩ := repeatAfter_frequent written (10 + seed.length) (10 + bound)
    exact ⟨i - 10, by omega, by simpa [digits, show 10 + (i - 10) = i by omega] using nz⟩
  have firstWord : ∀ j < 1, WordAt digits (boundary (fun _ => 1) j) (decimal 1) := by
    intro j before
    have atFirst : j = 0 := by omega
    subst j
    intro i
    have length : i.val < 1 := i.isLt
    have index : i.val = 0 := by omega
    have exactIndex : i = ⟨0, by decide⟩ := Fin.ext index
    subst i
    rfl
  obtain ⟨terms, admit, _⟩ := complete (fun _ => 1) 1 (by decide) rfl
    (fun _ _ => by decide) (fun i hi j hj _ => by omega) digits originalLegal
    firstWord (by decide) frequent
  exact ⟨terms, admit⟩

theorem boundary_strict (terms : ℕ → ℕ) (positive : ∀ i, 0 < terms i) :
    StrictMono (boundary terms) := strictMono_nat_of_lt_succ fun i => by
  rw [boundary_succ]
  have len : 0 < (Nat.digits 10 (terms i)).length :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (positive i).ne')
  simpa [decimal] using len

/-- Admissibility is determined by finite term prefixes. -/
theorem admissible_of_prefixes (terms : ℕ → ℕ)
    (extendible : ∀ n, ∃ other, Admissible other ∧ ∀ i < n, terms i = other i) :
    Admissible terms := by
  classical
  have positive (i : ℕ) : 0 < terms i := by
    obtain ⟨other, admit, agree⟩ := extendible (i + 1)
    rw [agree i (by omega)]
    exact admit.2.1 i
  have first : terms 0 = 1 := by
    obtain ⟨other, admit, agree⟩ := extendible 1
    exact (agree 0 (by decide)).trans admit.1
  have injective : Function.Injective terms := by
    intro i j eq
    obtain ⟨other, admit, agree⟩ := extendible (max i j + 1)
    exact admit.2.2.1 ((agree i (by omega)).symm.trans (eq.trans (agree j (by omega))))
  have increasing := boundary_strict terms positive
  have grows (i : ℕ) : i ≤ boundary terms i := by
    induction i with
    | zero => omega
    | succ i ih =>
      have lt : boundary terms i < boundary terms (i + 1) := increasing (Nat.lt_succ_self i)
      omega
  have existsTerm (position : ℕ) : ∃ n, position < boundary terms (n + 1) :=
    ⟨position, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (grows _)⟩
  let termIndex (position : ℕ) := Nat.find (existsTerm position)
  let digits (position : ℕ) :=
    ((decimal (terms (termIndex position)))[position - boundary terms (termIndex position)]?).getD 0
  have located (position : ℕ) : boundary terms (termIndex position) ≤ position ∧
      position < boundary terms (termIndex position + 1) := by
    refine ⟨?_, Nat.find_spec (existsTerm position)⟩
    cases index : termIndex position with
    | zero => simp [boundary]
    | succ k =>
      have minimal : ¬ position < boundary terms (k + 1) := by
        apply Nat.find_min (existsTerm position)
        change k < termIndex position
        omega
      exact Nat.le_of_not_gt minimal
  have written (n : ℕ) : WordAt digits (boundary terms n) (decimal (terms n)) := by
    intro i
    let pos := boundary terms n + i.val
    have low : boundary terms n ≤ pos := by omega
    have high : pos < boundary terms (n + 1) := by
      rw [boundary_succ]
      have := i.isLt
      dsimp [pos]
      omega
    have equal : termIndex pos = n := by
      have atPos := located pos
      rcases lt_trichotomy (termIndex pos) n with lt | eq | gt
      · have tooLow := increasing.monotone (show termIndex pos + 1 ≤ n by omega)
        omega
      · exact eq
      · have tooHigh := increasing.monotone (show n + 1 ≤ termIndex pos by omega)
        omega
    change digits pos = _
    have offset : pos - boundary terms n = i.val := by dsimp [pos]; omega
    simp [digits, equal, offset]
  have agreesBefore (other witness : ℕ → ℕ) (n : ℕ)
      (agree : ∀ j < n, terms j = other j)
      (witnessWords : ∀ j, WordAt witness (boundary other j) (decimal (other j))) :
      ∀ p < boundary terms n, digits p = witness p := by
    intro p before
    let j := termIndex p
    have atPos : boundary terms j ≤ p ∧ p < boundary terms (j + 1) := located p
    have inPrefix : j < n := by
      by_contra later
      have bound := increasing.monotone (Nat.le_of_not_gt later)
      omega
    have same := agree j inPrefix
    have sameBoundary := boundary_congr terms other j (fun k hk => agree k (by omega))
    have index : p - boundary terms j < (decimal (terms j)).length := by
      have finish := atPos.2
      rw [boundary_succ] at finish
      omega
    have read := written j ⟨p - boundary terms j, index⟩
    have otherIndex : p - boundary terms j < (decimal (other j)).length := by simpa [same] using index
    have otherRead := witnessWords j ⟨p - boundary terms j, otherIndex⟩
    change digits (boundary terms j + (p - boundary terms j)) =
      (decimal (terms j))[p - boundary terms j] at read
    change witness (boundary other j + (p - boundary terms j)) =
      (decimal (other j))[p - boundary terms j] at otherRead
    rw [show boundary terms j + (p - boundary terms j) = p by omega] at read
    rw [← sameBoundary, show boundary terms j + (p - boundary terms j) = p by omega] at otherRead
    exact read.trans (by simpa [same] using otherRead.symm)
  have legal : LocalDigits.LeastCopy digits := by
    apply (LocalDigits.leastCopy_iff_checksAt digits).mpr
    intro i
    obtain ⟨other, admit, agree⟩ := extendible (i + 1)
    obtain ⟨witness, witnessLegal, witnessWords⟩ := admit.2.2.2
    have before : i < boundary terms (i + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (grows _)
    have agreeDigits (j : ℕ) (hi : j ≤ i) :=
      agreesBefore other witness (i + 1) agree witnessWords j (Nat.lt_of_le_of_lt hi before)
    apply (LocalDigits.checksAt_congr witness digits i (fun j _ => (witnessLegal j).1)
      (fun j hj => (agreeDigits j hj.le).symm ▸ (witnessLegal j).1)
      (fun j hj _ => (agreeDigits j hj).symm)).mp
    exact (LocalDigits.leastCopy_iff_checksAt witness).mp witnessLegal i
  exact ⟨first, positive, injective, digits, legal, written⟩

end AdmissibleTail
