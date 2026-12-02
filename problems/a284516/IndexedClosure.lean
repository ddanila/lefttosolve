import DiagramPreimage

namespace IndexedClosure

open DiagramPreimage DiagramPreimage.Replay

/-- A nonzero digit in a slot records one target reference plus one. -/
structure PairSlots where
  bits : Nat
  size : Nat
  readWord : Nat → Nat

def PairSlots.literal (bits : Nat) (words : Array Nat) : PairSlots :=
  ⟨bits, words.size, fun index => words[index]?.getD 0⟩

private def readDictionary (groups : Array (Unit → Array (Nat × Nat))) (index : Nat) : Nat :=
  let block := index / 16
  let group := groups[block / 16]?.getD (fun _ => #[])
  let (bits, data) := (group ())[block % 16]?.getD (1, 0)
  data / (2 ^ (bits * (index % 16))) % (2 ^ bits)

private def ones32 (mask : UInt32) : Nat :=
  let x : UInt32 := mask - ((mask >>> 1) &&& (0x55555555 : UInt32))
  let x : UInt32 := (x &&& (0x33333333 : UInt32)) + ((x >>> 2) &&& (0x33333333 : UInt32))
  let x : UInt32 := (x + (x >>> 4)) &&& (0x0f0f0f0f : UInt32)
  ((x * (0x01010101 : UInt32)) >>> 24).toNat

private def readRef (shortBits fullBits index data : Nat) : Nat :=
  let shortMask := UInt32.ofNat data
  let longMask := UInt32.ofNat (data / 2 ^ 32)
  let before := UInt32.ofNat (2 ^ index - 1)
  if shortMask.toNat.testBit index then
    data / 2 ^ (70 + shortBits * ones32 (shortMask &&& before)) % 2 ^ shortBits
  else if longMask.toNat.testBit index then
    let shortCount := data / 2 ^ 64 % 64
    data / 2 ^ (70 + shortBits * shortCount + fullBits * ones32 (longMask &&& before)) %
      2 ^ fullBits
  else 0

/-- Store shared slot words in fixed-width dictionary blocks. Each reference
packet uses bit masks to index its short and long references independently. -/
def PairSlots.packed (bits size refBits : Nat) (dictionary : Array (Unit → Array (Nat × Nat)))
    (packets : Array Nat) : PairSlots :=
  ⟨bits, size, fun index =>
    let data := packets[index / 32]?.getD 0
    let ref := readRef (min refBits 8) refBits (index % 32) data
    readDictionary dictionary ref⟩

private def targetsFrom (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, data =>
    if data = 0 then []
    else (data % base - 1) :: targetsFrom base fuel (data / base)

def PairSlots.targets (slots : PairSlots) (source : Nat) : List Nat :=
  if source < slots.size then targetsFrom (2 ^ slots.bits) 16 (slots.readWord source) else []

def PairSlots.Has (slots : PairSlots) (source target : Nat) : Prop :=
  source < slots.size ∧ target ∈ slots.targets source

def checkPart (fields : FieldMap digitWidth) (depth : Nat) (read : Nat → Row)
    (source target : PairSlots) (start count : Nat) : Bool :=
  (List.range' start count).all fun a =>
    let targets := source.targets a
    if targets.isEmpty then true
    else
      let left := read a
      targets.all fun b =>
        let right := read b
        (List.finRange (digitWidth depth)).all fun input =>
          match fields depth input with
          | none => true
          | some output =>
            let child := left[input.val]?.getD 0
            child == 0 || (target.targets child).contains (right[output.val]?.getD 0)

theorem checkPart_join (fields : FieldMap digitWidth) (depth : Nat) (read : Nat → Row)
    (source target : PairSlots) (start first second : Nat)
    (left : checkPart fields depth read source target start first = true)
    (right : checkPart fields depth read source target (start + first) second = true) :
    checkPart fields depth read source target start (first + second) = true := by
  unfold checkPart at *
  rw [← List.range'_append_1, List.all_append, left, right]
  rfl

theorem checkPart_append {fields : FieldMap digitWidth} {depth : Nat} {read : Nat → Row}
    {source target : PairSlots} (start size next middle total : Nat)
    (adjacent : start + size = middle) (covered : size + next = total)
    (left : checkPart fields depth read source target start size = true)
    (right : checkPart fields depth read source target middle next = true) :
    checkPart fields depth read source target start total = true := by
  subst middle
  subst total
  exact checkPart_join fields depth read source target start size next left right

theorem checkPart_blocks_from (fields : FieldMap digitWidth) (depth : Nat) (read : Nat → Row)
    (source target : PairSlots) (start blockSize blocks remainder : Nat)
    (checked : ∀ block < blocks,
      checkPart fields depth read source target (start + block * blockSize) blockSize = true)
    (tail : checkPart fields depth read source target (start + blocks * blockSize) remainder = true) :
    checkPart fields depth read source target start (blocks * blockSize + remainder) = true := by
  have through (n : Nat) (bound : n ≤ blocks) :
      checkPart fields depth read source target start (n * blockSize) = true := by
    induction n with
    | zero => simp [checkPart]
    | succ n ih =>
      rw [Nat.succ_mul]
      exact checkPart_join fields depth read source target start _ _
        (ih (Nat.le_of_succ_le bound)) (checked n (Nat.lt_of_succ_le bound))
  exact checkPart_join fields depth read source target start _ _ (through blocks (Nat.le_refl _)) tail

theorem checkPart_blocks (fields : FieldMap digitWidth) (depth : Nat) (read : Nat → Row)
    (source target : PairSlots) (blockSize blocks remainder : Nat)
    (checked : ∀ block < blocks,
      checkPart fields depth read source target (block * blockSize) blockSize = true)
    (tail : checkPart fields depth read source target (blocks * blockSize) remainder = true) :
    checkPart fields depth read source target 0 (blocks * blockSize + remainder) = true :=
  checkPart_blocks_from fields depth read source target 0 blockSize blocks remainder
    (by simpa only [Nat.zero_add] using checked) (by simpa only [Nat.zero_add] using tail)

/-- Split a dense part while keeping both subchecks strictly smaller. -/
theorem checkPart_halves {fields : FieldMap digitWidth} {depth : Nat}
    {read : Nat → Row} {source target : PairSlots} {start count : Nat}
    (_ : 2 ≤ count)
    (left : checkPart fields depth read source target start (count / 2) = true)
    (right : checkPart fields depth read source target (start + count / 2) (count - count / 2) = true) :
    checkPart fields depth read source target start count = true := by
  simpa only [Nat.add_sub_of_le (Nat.div_le_self count 2)] using
    checkPart_join fields depth read source target start (count / 2) (count - count / 2) left right

/-- At a given layer the selected digit matters only through equality with that layer. -/
theorem checkPart_digit_congr (first second : Fin 10) (depth : Nat) (read : Nat → Row)
    (source target : PairSlots) (start count : Nat)
    (same : depth = first.val ↔ depth = second.val) :
    checkPart (digitFieldMap first) depth read source target start count =
      checkPart (digitFieldMap second) depth read source target start count := by
  have fieldEq (input : Fin (digitWidth depth)) :
      digitFieldMap first depth input = digitFieldMap second depth input := by
    by_cases selected : depth = first.val
    · have equal : first = second := Fin.ext (selected.symm.trans (same.mp selected))
      rw [equal]
    · have other : depth ≠ second.val := fun h => selected (same.mpr h)
      simp [digitFieldMap, selected, other]
  simp only [checkPart, fieldEq]

def checkTerminal (slots : PairSlots) : Bool :=
  (slots.targets 1).all (· == 1)

theorem closed_of_parts (tables : Tables) (root : Nat) (fields : FieldMap digitWidth)
    (read : Nat → Nat → Row) (slots : Nat → PairSlots)
    (agrees : ∀ depth < 10, ∀ id field,
      tables.child depth id field = (read depth id)[field]?.getD 0)
    (start : (slots 10).Has root root)
    (finish : checkTerminal (slots 0) = true)
    (passes : ∀ depth < 10, checkPart fields depth (read depth) (slots (depth + 1))
      (slots depth) 0 (slots (depth + 1)).size = true)
    (source dest : Fields digitWidth 10) (edge : move fields source = some dest)
    (member : tables.eval root source = true) : tables.eval root dest = true := by
  let related (depth left right : Nat) := depth ≤ 10 ∧ (slots depth).Has left right
  apply tables.eval_imp_of_simulation tables fields related _ _ 10 root root
    ⟨Nat.le_refl _, start⟩ source dest edge member
  · intro a b pair h
    subst a
    exact beq_iff_eq.mp (List.all_eq_true.mp finish b pair.2.2)
  · intro depth a b pair input output taken
    have low : depth < 10 := pair.1
    have inRange : a ∈ List.range' 0 (slots (depth + 1)).size :=
      List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa using pair.2.1⟩
    have checked := List.all_eq_true.mp (passes depth low) a inRange
    have listed := pair.2.2
    have nonempty : ((slots (depth + 1)).targets a).isEmpty = false := by
      cases list : (slots (depth + 1)).targets a with
      | nil => simp [list] at listed
      | cons => rfl
    simp only [nonempty, Bool.false_eq_true, if_false] at checked
    have inPair := List.all_eq_true.mp checked b pair.2.2
    have atInput := List.all_eq_true.mp inPair input (List.mem_finRange input)
    rw [taken] at atInput
    simp only [← agrees depth low, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at atInput
    rcases atInput with empty | found
    · exact Or.inl empty
    · refine Or.inr ⟨Nat.le_of_lt low, ?_, found⟩
      by_cases inside : tables.child depth a input.val < (slots depth).size
      · exact inside
      · simp [PairSlots.targets, inside] at found

end IndexedClosure
