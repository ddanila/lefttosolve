import Lean

/-! A kernel-checked literal model of the binary run-length sequence.
The published word displays omit leading zeros. The internal words retain them. -/

namespace BinaryRunLengths

def gap (a b : Bool) : Nat := if a = b then 0 else 1

def changesFrom (a : Bool) : List Bool → Nat
  | [] => 0
  | b :: bs => gap a b + changesFrom b bs

def paritiesFrom (a parity : Bool) : List Bool → List Bool
  | [] => [parity]
  | b :: bs =>
    if a = b then paritiesFrom b (!parity) bs
    else parity :: paritiesFrom b true bs

def emit (bit : Bool) : List Bool → List Bool
  | [] => []
  | parity :: ps => parity :: bit :: emit (!bit) ps

def step : List Bool → List Bool
  | [] => []
  | bit :: bits => emit bit (paritiesFrom bit true bits)

def word : Nat → List Bool
  | 0 => [true]
  | n + 1 => step (word n)

/-- The exact length formula, using the dyadic epoch containing the index. -/
def closedLength (n : Nat) : Nat :=
  if n < 12 then
    [1, 2, 2, 4, 6, 6, 6, 8, 10, 10, 10, 10][n]?.getD 0
  else
    let h := 2 ^ Nat.log2 ((n + 4) / 16)
    let offset := n - (16 * h - 4)
    let block := offset / 4
    let phase := offset % 4
    12 * h - 2 + if block < 3 * h then 4 * block + 2 * min phase 2 else 12 * h

def leadingGap : List Bool → Nat
  | a :: b :: _ => gap a b
  | _ => 0

theorem paritiesFrom_length (a parity : Bool) (bs : List Bool) :
    (paritiesFrom a parity bs).length = changesFrom a bs + 1 := by
  induction bs generalizing a parity with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : a = b
    · simp [paritiesFrom, changesFrom, gap, h, ih]
    · simp [paritiesFrom, changesFrom, gap, h, ih]
      omega

theorem emit_length (bit : Bool) (ps : List Bool) :
    (emit bit ps).length = 2 * ps.length := by
  induction ps generalizing bit with
  | nil => rfl
  | cons parity ps ih =>
    simp [emit, ih]
    omega

theorem two_gaps (bit parity : Bool) :
    gap bit parity + gap parity (!bit) = 1 := by
  cases bit <;> cases parity <;> decide

theorem changesFrom_emit_other (bit : Bool) (ps : List Bool) :
    changesFrom bit (emit (!bit) ps) = ps.length := by
  induction ps generalizing bit with
  | nil => rfl
  | cons parity ps ih =>
    simp only [emit, changesFrom, ih, List.length_cons]
    rw [← Nat.add_assoc, two_gaps]
    omega

theorem step_emit_length (bit : Bool) (ps : List Bool) :
    (step (emit bit ps)).length = (emit bit ps).length + 2 * leadingGap (emit bit ps) := by
  cases ps with
  | nil => rfl
  | cons parity ps =>
    simp only [emit, step, paritiesFrom_length, changesFrom, changesFrom_emit_other,
      leadingGap, List.length_cons, emit_length]
    omega

theorem word_growth (n : Nat) :
    (word (n + 2)).length = (word (n + 1)).length + 2 * leadingGap (word (n + 1)) := by
  change (step (step (word n))).length = (step (word n)).length + 2 * leadingGap (step (word n))
  cases word n with
  | nil => rfl
  | cons bit bs => exact step_emit_length bit (paritiesFrom bit true bs)

/-- A site's value is the complement of the corresponding run parity. -/
def emitSites (bit : Bool) (sites : List Bool) : List Bool :=
  emit bit (sites.map (!·))

def phaseAfter (bit : Bool) : Nat → Bool
  | 0 => bit
  | n + 1 => phaseAfter (!bit) n

def xorSites (ghost current : Bool) : List Bool → List Bool
  | [] => [current ^^ ghost]
  | next :: rest => (current ^^ next) :: xorSites ghost next rest

theorem xorSites_length (ghost current : Bool) (rest : List Bool) :
    (xorSites ghost current rest).length = rest.length + 1 := by
  induction rest generalizing current with
  | nil => rfl
  | cons next rest ih => simp [xorSites, ih]

theorem regular_runs (bit current : Bool) (rest : List Bool) :
    paritiesFrom bit ((!current) ^^ bit) (emitSites (!bit) rest) =
    (xorSites (phaseAfter bit rest.length) current rest).map (!·) := by
  induction rest generalizing bit current with
  | nil =>
    cases bit <;> cases current <;> rfl
  | cons next rest ih =>
    have nextRun := ih (!bit) next
    cases bit <;> cases current <;> cases next <;>
      simp [emitSites, emit, paritiesFrom, phaseAfter, xorSites] at nextRun ⊢ <;>
      exact nextRun

/-- The leading run either inserts a zero site or leaves the width alone. -/
def advances (bit site : Bool) : Bool := (!site) ^^ bit

theorem step_sites (bit current : Bool) (rest : List Bool) :
    step (emitSites bit (current :: rest)) =
      if advances bit current then
        emitSites (!bit) (false :: xorSites (phaseAfter bit rest.length) current rest)
      else
        emitSites bit (xorSites (phaseAfter bit rest.length) current rest) := by
  have runs := regular_runs bit current rest
  cases bit <;> cases current <;>
    simp [emitSites, emit, step, paritiesFrom, advances] at runs ⊢ <;>
    rw [runs]

structure EdgeState where
  bit : Bool
  first : Bool
  rest : List Bool

def EdgeState.encode (s : EdgeState) : List Bool :=
  emitSites s.bit (s.first :: s.rest)

def EdgeState.endBit (s : EdgeState) : Bool :=
  phaseAfter s.bit s.rest.length

def xorTail : List Bool → List Bool
  | [] => []
  | b :: bs => xorSites true b bs

theorem xorTail_length (rest : List Bool) : (xorTail rest).length = rest.length := by
  cases rest with
  | nil => rfl
  | cons b bs => simp [xorTail, xorSites_length]

theorem xorSites_split (first : Bool) (rest : List Bool) :
    xorSites true first rest = (first ^^ rest.headD true) :: xorTail rest := by
  cases rest <;> rfl

def nextEdge (s : EdgeState) : EdgeState :=
  let updated := s.first ^^ s.rest.headD true
  if advances s.bit s.first then
    ⟨!s.bit, false, updated :: xorTail s.rest⟩
  else
    ⟨s.bit, updated, xorTail s.rest⟩

theorem nextEdge_endBit (s : EdgeState) : (nextEdge s).endBit = s.endBit := by
  unfold nextEdge
  split <;> simp [EdgeState.endBit, xorTail_length, phaseAfter]

theorem nextEdge_encode (s : EdgeState) (h : s.endBit = true) :
    (nextEdge s).encode = step s.encode := by
  simp only [EdgeState.encode]
  rw [step_sites]
  rw [show phaseAfter s.bit s.rest.length = true from h, xorSites_split]
  unfold nextEdge
  split <;> rfl

def edgeState : Nat → EdgeState
  | 0 => ⟨true, false, []⟩
  | n + 1 => nextEdge (edgeState n)

theorem edgeState_endBit (n : Nat) : (edgeState n).endBit = true := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [edgeState, nextEdge_endBit] using ih

theorem edgeState_word (n : Nat) : (edgeState n).encode = word (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [edgeState, nextEdge_encode _ (edgeState_endBit n), ih]
    rfl

theorem phaseAfter_parity (bit : Bool) (n : Nat) :
    phaseAfter bit n = if n % 2 = 0 then bit else !bit := by
  induction n generalizing bit with
  | zero => simp [phaseAfter]
  | succ n ih =>
    by_cases h : n % 2 = 0
    · have h' : (n + 1) % 2 ≠ 0 := by omega
      simp [phaseAfter, ih, h, h']
    · have h' : (n + 1) % 2 = 0 := by omega
      simp [phaseAfter, ih, h, h']

theorem advances_width (s : EdgeState) (h : s.endBit = true) :
    advances s.bit s.first = (s.first ^^ decide ((s.rest.length + 1) % 2 = 0)) := by
  cases s with
  | mk bit first rest =>
    by_cases hp : rest.length % 2 = 0
    · have h' : (rest.length + 1) % 2 ≠ 0 := by omega
      simp [EdgeState.endBit, phaseAfter_parity, hp] at h
      subst bit
      cases first <;> simp [advances, h']
    · have h' : (rest.length + 1) % 2 = 0 := by omega
      simp [EdgeState.endBit, phaseAfter_parity, hp] at h
      subst bit
      cases first <;> simp [advances, h']

theorem word_length_from_sites (n : Nat) :
    (word (n + 1)).length = 2 * ((edgeState n).rest.length + 1) := by
  rw [← edgeState_word]
  simp [EdgeState.encode, emitSites, emit_length]

def EdgeState.sitesWithGhost (s : EdgeState) : List Bool :=
  s.first :: s.rest ++ [true]

/-- XOR with the neighbor to the right, using zero beyond the list. -/
def difference : List Bool → List Bool
  | [] => []
  | b :: bs => (b ^^ bs.headD false) :: difference bs

theorem difference_ghost (current : Bool) (rest : List Bool) :
    difference (current :: rest ++ [true]) = xorSites true current rest ++ [true] := by
  induction rest generalizing current with
  | nil => rfl
  | cons next rest ih =>
    change (current ^^ next) :: difference (next :: rest ++ [true]) =
      (current ^^ next) :: (xorSites true next rest ++ [true])
    rw [ih]

theorem nextEdge_sites (s : EdgeState) :
    (nextEdge s).sitesWithGhost =
      if advances s.bit s.first then false :: difference s.sitesWithGhost
      else difference s.sitesWithGhost := by
  simp only [EdgeState.sitesWithGhost, difference_ghost, xorSites_split]
  unfold nextEdge
  split <;> rfl

def fourSteps (s : EdgeState) : EdgeState :=
  nextEdge (nextEdge (nextEdge (nextEdge s)))

def fourDifferences (sites : List Bool) : List Bool :=
  difference (difference (difference (difference sites)))

theorem difference_getD (sites : List Bool) (i : Nat) :
    (difference sites)[i]?.getD false =
      (sites[i]?.getD false ^^ sites[i + 1]?.getD false) := by
  induction sites generalizing i with
  | nil => simp [difference]
  | cons bit rest ih =>
    cases i with
    | zero => cases rest <;> rfl
    | succ i => simpa [difference] using ih i

theorem fourDifferences_getD (sites : List Bool) (i : Nat) :
    (fourDifferences sites)[i]?.getD false =
      (sites[i]?.getD false ^^ sites[i + 4]?.getD false) := by
  simp only [fourDifferences, difference_getD, Nat.add_assoc, Nat.reduceAdd]
  cases sites[i]?.getD false <;>
    cases sites[i + 1]?.getD false <;>
    cases sites[i + 2]?.getD false <;>
    cases sites[i + 3]?.getD false <;>
    cases sites[i + 4]?.getD false <;> rfl

theorem pause_schedule (rest : List Bool) :
    let s : EdgeState := ⟨true, false, false :: false :: false :: rest⟩
    let a := nextEdge s
    let b := nextEdge a
    let c := nextEdge b
    [advances s.bit s.first, advances a.bit a.first,
     advances b.bit b.first, advances c.bit c.first] = [false, false, false, false] := by
  rfl

theorem grow_schedule (rest : List Bool) :
    let s : EdgeState := ⟨true, true, true :: rest⟩
    let a := nextEdge s
    let b := nextEdge a
    let c := nextEdge b
    [advances s.bit s.first, advances a.bit a.first,
     advances b.bit b.first, advances c.bit c.first] = [true, true, false, false] := by
  rfl

theorem pause_block (rest : List Bool) :
    let s : EdgeState := ⟨true, false, false :: false :: false :: rest⟩
    (fourSteps s).sitesWithGhost = fourDifferences s.sitesWithGhost := by
  have schedule := pause_schedule rest
  dsimp only at schedule ⊢
  simp only [List.cons.injEq] at schedule
  unfold fourSteps fourDifferences
  rw [nextEdge_sites, if_neg (by simp [schedule.2.2.2]),
      nextEdge_sites, if_neg (by simp [schedule.2.2.1]),
      nextEdge_sites, if_neg (by simp [schedule.2.1]),
      nextEdge_sites, if_neg (by simp [schedule.1])]

theorem grow_block (a b : Bool) (rest : List Bool) :
    let s : EdgeState := ⟨true, true, true :: a :: b :: rest⟩
    (fourSteps s).sitesWithGhost =
      (!a) :: (!b) :: fourDifferences s.sitesWithGhost := by
  have schedule := grow_schedule (a :: b :: rest)
  dsimp only at schedule ⊢
  simp only [List.cons.injEq] at schedule
  unfold fourSteps fourDifferences
  rw [nextEdge_sites, if_neg (by simp [schedule.2.2.2]),
      nextEdge_sites, if_neg (by simp [schedule.2.2.1]),
      nextEdge_sites, if_pos schedule.2.1,
      nextEdge_sites, if_pos schedule.1]
  cases a <;> cases b <;> rfl

example : (word 2) = [false, true] := by decide
example : (word 12).length = 10 := by decide

#print axioms word_growth
#print axioms edgeState_word
#print axioms advances_width
#print axioms grow_block
#print axioms pause_block
#print axioms fourDifferences_getD

end BinaryRunLengths
