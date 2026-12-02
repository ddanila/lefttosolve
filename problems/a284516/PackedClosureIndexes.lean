import DiagramPreimage

namespace PackedClosureIndexes

open DiagramPreimage

private def sextet (c : Char) : Option Nat :=
  let n := c.toNat
  if 65 ≤ n && n ≤ 90 then some (n - 65)
  else if 97 ≤ n && n ≤ 122 then some (n - 97 + 26)
  else if 48 ≤ n && n ≤ 57 then some (n - 48 + 52)
  else if c = '+' then some 62
  else if c = '/' then some 63
  else none

private def base64 : List Char → List Nat → Option (List Nat)
  | [], bytes => some bytes.reverse
  | a :: b :: '=' :: '=' :: [], bytes => do
    let x ← sextet a
    let y ← sextet b
    if y % 16 != 0 then none else some ((x * 4 + y / 16) :: bytes).reverse
  | a :: b :: c :: '=' :: [], bytes => do
    let x ← sextet a
    let y ← sextet b
    let z ← sextet c
    if z % 4 != 0 then none
    else some ((y % 16 * 16 + z / 4) :: (x * 4 + y / 16) :: bytes).reverse
  | a :: b :: c :: d :: rest, bytes => do
    let x ← sextet a
    let y ← sextet b
    let z ← sextet c
    let w ← sextet d
    base64 rest ((z % 4 * 64 + w) :: (y % 16 * 16 + z / 4) ::
      (x * 4 + y / 16) :: bytes)
  | _, _ => none

private def varint : List Nat → Nat → Nat → Option (Nat × List Nat)
  | [], _, _ => none
  | byte :: rest, value, factor =>
    let next := value + byte % 128 * factor
    if byte < 128 then some (next, rest) else varint rest next (factor * 128)

private def readVarints : Nat → List Nat → List Nat → Option (List Nat)
  | _, [], values => some values.reverse
  | 0, _ :: _, _ => none
  | fuel + 1, bytes, values => do
    let (value, rest) ← varint bytes 0 1
    readVarints fuel rest (value :: values)

/-- Decode the base64 representation of a stream of unsigned varints. -/
def decodeVarints (payload : String) : Option (List Nat) := do
  let bytes ← base64 payload.toList []
  readVarints bytes.length bytes []

private def copy (distance : Nat) : Nat → Array Nat → Array Nat
  | 0, words => words
  | remaining + 1, words =>
    copy distance remaining (words.push (words[words.size - distance]?.getD 0))

/-- Expand the source-index token stream. Copies can overlap their output. -/
private def expand : Nat → List Nat → Array Nat → Option (Array Nat)
  | _, [], words => some words
  | 0, _ :: _, _ => none
  | fuel + 1, bytes, words => do
    let (tag, rest) ← varint bytes 0 1
    if tag = 1 then
      let (length, rest) ← varint rest 0 1
      let (distance, rest) ← varint rest 0 1
      if length = 0 || 4096 < length || distance = 0 || words.size < distance then none
      else expand fuel rest (copy distance length words)
    else if tag = 0 then none
    else expand fuel rest (words.push (tag - 2))

/-- Decode a standalone stream of packed words without a slot layout. -/
def decodePackedWordsFrom (start : Array Nat) (payload : String) : Option (Array Nat) := do
  let bytes ← base64 payload.toList []
  expand bytes.length bytes start

def decodePackedWords (payload : String) : Option (List Nat) := do
  let words ← decodePackedWordsFrom #[] payload
  return words.toList

def decodeLittleEndian (payload : String) : Option Nat := do
  let bytes ← base64 payload.toList []
  return bytes.foldr (fun byte value => byte + 256 * value) 0

private def readSlots : Nat → List Nat → PairIndex → Option (PairIndex × List Nat)
  | 0, words, slots => some (slots, words)
  | _ + 1, [], _ => none
  | count + 1, length :: words, slots =>
    let (targets, rest) := words.splitAt length
    if targets.length = length then readSlots count rest (slots.push targets) else none

private def decodeBytes (lengths bytes : List Nat) : Option (Array PairIndex) := do
  let words ← expand bytes.length bytes #[]
  let (indexes, remaining) ← lengths.foldlM (fun (indexes, remaining) size => do
    let (slots, rest) ← readSlots size remaining #[]
    return (indexes.push slots, rest)) (#[], words.toList)
  if remaining.isEmpty then some indexes else none

/-- Decode one stream containing any number of consecutive indexes. A block
can be decoded on its own by passing a singleton list of slot counts. -/
def decode (lengths : List Nat) (payload : String) : Option (Array PairIndex) := do
  let bytes ← base64 payload.toList []
  decodeBytes lengths bytes

private def unpackBytes : Nat → Nat → List Nat → List Nat
  | 0, _, bytes => bytes
  | left + 1, packed, bytes =>
    unpackBytes left (packed / 256) ((packed % 256) :: bytes)

/-- Decode the same byte stream from fixed-size, big-endian integer chunks. -/
def decodeIntegers (lengths : List Nat) (chunks : List (Nat × Nat)) :
    Option (Array PairIndex) :=
  decodeBytes lengths (chunks.foldr (fun (size, packed) rest =>
    unpackBytes size packed rest) [])

inductive PrefixTree where
  | byte (value : Nat)
  | branch (zero one : PrefixTree)

/-- The tree uses a preorder flag bit and eight additional bits for each leaf. -/
def decodePrefixTree : Nat → Nat → Option (PrefixTree × Nat)
  | 0, _ => none
  | fuel + 1, bits =>
    if bits % 2 = 0 then some (.byte (bits / 2 % 256), bits / 512)
    else do
      let (zero, rest) ← decodePrefixTree fuel (bits / 2)
      let (one, rest) ← decodePrefixTree fuel rest
      return (.branch zero one, rest)

private def readPrefix : PrefixTree → Nat → Nat × Nat
  | .byte value, bits => (value, bits)
  | .branch zero one, bits =>
    if bits % 2 = 0 then readPrefix zero (bits / 2) else readPrefix one (bits / 2)

private def readPrefixChunk (tree : PrefixTree) : Nat → Nat → List Nat → List Nat
  | 0, _, bytes => bytes.reverse
  | left + 1, bits, bytes =>
    let (value, remaining) := readPrefix tree bits
    readPrefixChunk tree left remaining (value :: bytes)

/-- Each integer carries a byte count and a little-endian prefix bit stream.
The reconstructed indexes still have to pass the pair checker. -/
def decodePrefix (lengths : List Nat) (tree : PrefixTree)
    (chunks : List (Nat × Nat)) : Option (Array PairIndex) :=
  decodeBytes lengths (chunks.flatMap fun (size, bits) => readPrefixChunk tree size bits [])

private def prefixBytes (tree : PrefixTree) (chunks : List (Nat × Nat)) : List Nat :=
  chunks.flatMap fun (size, bits) => readPrefixChunk tree size bits []

private def readTargets : Nat → Nat → List Nat → List Nat → Option (List Nat × List Nat)
  | 0, _, bytes, targets => some (targets.reverse, bytes)
  | count + 1, previous, bytes, targets => do
    let (delta, rest) ← varint bytes 0 1
    let next := previous + delta
    readTargets count next rest (next :: targets)

private def readDeltaRow (bytes : List Nat) : Option (List Nat × List Nat) := do
  let (count, rest) ← varint bytes 0 1
  readTargets count 0 rest []

private def readRowBlock (read : List Nat → Option (List Nat × List Nat)) :
    Nat → List Nat → PairIndex → Option PairIndex
  | 0, bytes, rows => if bytes.isEmpty then some rows else none
  | count + 1, bytes, rows => do
    let (row, rest) ← read bytes
    readRowBlock read count rest (rows.push row)

def decodeDictionary (size : Nat) (tree : PrefixTree) (chunks : List (Nat × Nat)) :
    Option PairIndex :=
  readRowBlock readDeltaRow size (prefixBytes tree chunks) #[]

/-- Each slot is either an inline target list or a reference to a shared list. -/
def decodeDictionaryBlock (size : Nat) (tree : PrefixTree) (chunks : List (Nat × Nat))
    (lookup : Nat → Option (List Nat)) : Option PairIndex :=
  readRowBlock (fun bytes => do
    let (tag, rest) ← varint bytes 0 1
    if tag = 0 then readDeltaRow rest
    else
      let targets ← lookup (tag - 1)
      return (targets, rest)) size (prefixBytes tree chunks) #[]

/-- The identifiers are stored in digit order, with depths descending
from ten to zero for each digit. Missing entries give empty indexes. -/
def scheduled (indexes : Array PairIndex) (ids : Array Nat)
    (chosen : Fin 10) (depth : Nat) : PairIndex :=
  (indexes[ids[11 * chosen.val + (10 - depth)]?.getD indexes.size]?).getD #[]

def checkDigit (tables : Tables) (root : Nat) (chosen : Fin 10)
    (index : Nat → PairIndex) : Bool :=
  (index 10).contains root root &&
    (index 0).pairs.all (fun (a, b) => a != 1 || b == 1) &&
    (List.range 10).all fun k =>
      tables.checkPairLayer tables (digitFieldMap chosen) (index k).contains k (index (k + 1)).pairs

def check (tables : Tables) (root : Nat) (indexes : Array PairIndex) (ids : Array Nat) : Bool :=
  (List.finRange 10).all fun chosen => checkDigit tables root chosen (scheduled indexes ids chosen)

/-- Check the outgoing obligations for a contiguous group of source slots.
The next layer can provide its lookup from a separate block. -/
def checkSlots (tables : Tables) (chosen : Fin 10) (lower : Nat → Nat → Bool)
    (depth offset : Nat) (slots : PairIndex) : Bool :=
  (List.finRange slots.size).all fun i =>
    slots[i].all fun target =>
      tables.checkPair tables (digitFieldMap chosen) lower depth (offset + i.val) target

/-- The same check using a supplied lookup for only the named rows. -/
def checkSlotsWith (lookup : Nat → Nat → Nat) (chosen : Fin 10)
    (lower : Nat → Nat → Bool) (depth offset : Nat) (slots : PairIndex) : Bool :=
  (List.finRange slots.size).all fun i =>
    slots[i].all fun target =>
      (List.finRange (digitWidth depth)).all fun input =>
        match digitFieldMap chosen depth input with
        | none => true
        | some output =>
          let child := lookup (offset + i.val) input.val
          child == 0 || lower child (lookup target output.val)

private theorem all_congr_members {α : Type} (xs : List α) {p q : α → Bool}
    (agree : ∀ a ∈ xs, p a = q a) : xs.all p = xs.all q := by
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, List.all_eq_true]
  constructor
  · intro pass a member
    rw [← agree a member]
    exact pass a member
  · intro pass a member
    rw [agree a member]
    exact pass a member

theorem checkSlotsWith_eq (tables : Tables) (lookup : Nat → Nat → Nat) (chosen : Fin 10)
    (lower : Nat → Nat → Bool) (depth offset : Nat) (slots : PairIndex)
    (agree : ∀ (i : Fin slots.size) (target : Nat), target ∈ slots[i] →
      ∀ ref, ref = offset + i.val ∨ ref = target →
        ∀ field : Nat, lookup ref field = tables.child depth ref field) :
    checkSlotsWith lookup chosen lower depth offset slots =
      checkSlots tables chosen lower depth offset slots := by
  unfold checkSlotsWith checkSlots
  apply all_congr_members
  intro i _
  apply all_congr_members
  intro target member
  unfold Tables.checkPair
  apply List.all_congr rfl
  intro field
  cases digitFieldMap chosen depth field with
  | none => rfl
  | some output =>
    dsimp only
    rw [agree i target member (offset + i.val) (Or.inl rfl),
      agree i target member target (Or.inr rfl)]

theorem checkSlotsWith_lower_congr (lookup : Nat → Nat → Nat) (chosen : Fin 10)
    (left right : Nat → Nat → Bool) (depth offset : Nat) (slots : PairIndex)
    (agree : ∀ (i : Fin slots.size), slots[i] ≠ [] →
      ∀ (input output : Fin (digitWidth depth)),
        digitFieldMap chosen depth input = some output →
        lookup (offset + i.val) input.val ≠ 0 →
        ∀ target, left (lookup (offset + i.val) input.val) target =
          right (lookup (offset + i.val) input.val) target) :
    checkSlotsWith lookup chosen left depth offset slots =
      checkSlotsWith lookup chosen right depth offset slots := by
  unfold checkSlotsWith
  apply List.all_congr rfl
  intro i
  apply all_congr_members
  intro target member
  apply List.all_congr rfl
  intro input
  cases step : digitFieldMap chosen depth input with
  | none => rfl
  | some output =>
    dsimp only
    by_cases zero : lookup (offset + i.val) input.val = 0
    · simp [zero]
    · have nonempty : slots[i] ≠ [] := by
        intro empty
        simp [empty] at member
      rw [agree i nonempty input output step zero]

/-- The nonempty source slots and their targets must all have certified rows. -/
def checkRowCoverage (refs : List Nat) (offset : Nat) (slots : PairIndex) : Bool :=
  (List.finRange slots.size).all fun i =>
    (slots[i].isEmpty || refs.contains (offset + i.val)) &&
      slots[i].all refs.contains

private theorem coveredRow_agrees (tables : Tables) (lookup : Nat → Nat → Nat)
    (depth offset : Nat) (slots : PairIndex) (rows : List Nat)
    (rowCoverage : checkRowCoverage rows offset slots = true)
    (rowAgree : ∀ ref ∈ rows, ∀ field, lookup ref field = tables.child depth ref field) :
    ∀ (i : Fin slots.size) (target : Nat), target ∈ slots[i] →
      ∀ ref, ref = offset + i.val ∨ ref = target →
        ∀ field : Nat, lookup ref field = tables.child depth ref field := by
  intro i target member ref used field
  have row := (List.all_eq_true.mp rowCoverage) i (List.mem_finRange i)
  simp only [Bool.and_eq_true, Bool.or_eq_true] at row
  rcases used with rfl | rfl
  · rcases row.1 with empty | inRows
    · have cleared : slots[i] = [] := List.isEmpty_iff.mp empty
      simp [cleared] at member
    · exact rowAgree _ (List.contains_iff_mem.mp inRows) field
  · exact rowAgree _ (List.contains_iff_mem.mp ((List.all_eq_true.mp row.2) ref member)) field


theorem checkSlots_from_local (tables : Tables) (lookup : Nat → Nat → Nat) (chosen : Fin 10)
    (localLower lower : Nat → Nat → Bool) (depth offset : Nat) (slots : PairIndex)
    (rows children : List Nat)
    (rowCoverage : checkRowCoverage rows offset slots = true)
    (childCoverage : checkSlotsWith lookup chosen (fun child _ => children.contains child)
      depth offset slots = true)
    (rowAgree : ∀ ref ∈ rows, ∀ field, lookup ref field = tables.child depth ref field)
    (childAgree : ∀ child ∈ children, ∀ target, localLower child target = lower child target)
    (accepted : checkSlotsWith lookup chosen localLower depth offset slots = true) :
    checkSlots tables chosen lower depth offset slots = true := by
  rw [← checkSlotsWith_eq tables lookup chosen lower depth offset slots]
  · rw [← checkSlotsWith_lower_congr lookup chosen localLower lower depth offset slots]
    · exact accepted
    · intro i nonempty input output step nonzero target
      cases targets : slots[i] with
      | nil => exact False.elim (nonempty targets)
      | cons first rest =>
        have atSource := (List.all_eq_true.mp childCoverage) i (List.mem_finRange i)
        have atTarget := (List.all_eq_true.mp atSource) first (by simp [targets])
        have atField := (List.all_eq_true.mp atTarget) input (List.mem_finRange input)
        simp only [step] at atField
        rw [Bool.or_eq_true] at atField
        rcases atField with zero | present
        · exact False.elim (nonzero (beq_iff_eq.mp zero))
        · exact childAgree _ (List.contains_iff_mem.mp present) target
  · exact coveredRow_agrees tables lookup depth offset slots rows rowCoverage rowAgree

/-- A sparse lower index only has to justify positive hits. Missing entries
cause the local check to fail, so there is no separate coverage check. -/
theorem checkSlots_from_local_subset (tables : Tables) (lookup : Nat → Nat → Nat)
    (chosen : Fin 10) (localLower lower : Nat → Nat → Bool)
    (depth offset : Nat) (slots : PairIndex) (rows : List Nat)
    (rowCoverage : checkRowCoverage rows offset slots = true)
    (rowAgree : ∀ ref ∈ rows, ∀ field, lookup ref field = tables.child depth ref field)
    (childSound : ∀ child target, localLower child target = true → lower child target = true)
    (accepted : checkSlotsWith lookup chosen localLower depth offset slots = true) :
    checkSlots tables chosen lower depth offset slots = true := by
  rw [← checkSlotsWith_eq tables lookup chosen lower depth offset slots]
  · unfold checkSlotsWith at accepted ⊢
    apply List.all_eq_true.mpr
    intro i hi
    have oldSource := (List.all_eq_true.mp accepted) i hi
    apply List.all_eq_true.mpr
    intro target ht
    have oldTarget := (List.all_eq_true.mp oldSource) target ht
    apply List.all_eq_true.mpr
    intro field hf
    have oldField := (List.all_eq_true.mp oldTarget) field hf
    cases step : digitFieldMap chosen depth field with
    | none => rfl
    | some output =>
      simp only [step, Bool.or_eq_true] at oldField ⊢
      exact oldField.imp id (childSound _ _)
  · exact coveredRow_agrees tables lookup depth offset slots rows rowCoverage rowAgree

/-- Search sorted cached references. For soundness only the positive hits
matter, so the proof does not depend on sorting. -/
def findCached {α : Type} (rows : Array (Nat × α)) (ref : Nat) :
    Nat → Nat → Nat → Option α
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      match rows[mid]? with
      | none => none
      | some (atRef, row) =>
        if atRef = ref then some row
        else if atRef < ref then findCached rows ref fuel (mid + 1) hi
        else findCached rows ref fuel lo mid
    else none

theorem findCached_sound {α : Type} (rows : Array (Nat × α)) (ref : Nat)
    (fuel lo hi : Nat) (value : α) (hit : findCached rows ref fuel lo hi = some value) :
    (ref, value) ∈ rows := by
  induction fuel generalizing lo hi with
  | zero => contradiction
  | succ fuel ih =>
    by_cases inside : lo < hi
    · simp only [findCached, inside, if_true] at hit
      cases read : rows[(lo + hi) / 2]? with
      | none => simp [read] at hit
      | some entry =>
        obtain ⟨key, row⟩ := entry
        rw [read] at hit
        by_cases same : key = ref
        · subst key
          simp at hit
          subst value
          exact Array.mem_iff_getElem?.mpr ⟨_, read⟩
        · by_cases order : key < ref
          · simp only [if_neg same, if_pos order] at hit
            exact ih _ _ hit
          · simp only [if_neg same, if_neg order] at hit
            exact ih _ _ hit
    · simp [findCached, inside] at hit

/-- Materialize selected blocks once per fragment. -/
def prefetch {α : Type} (load : Nat → Option α) (ids : List Nat) : List (Nat × α) :=
  ids.filterMap fun id => (load id).map fun block => (id, block)

def cachedBlock {α : Type} (blocks : List (Nat × α)) (id : Nat) : Option α :=
  (blocks.find? fun entry => entry.1 == id).map Prod.snd

theorem cachedBlock_sound {α : Type} (load : Nat → Option α) (ids : List Nat)
    (id : Nat) (block : α) (hit : cachedBlock (prefetch load ids) id = some block) :
    load id = some block := by
  unfold cachedBlock at hit
  cases found : (prefetch load ids).find? (fun entry => entry.1 == id) with
  | none => simp [found] at hit
  | some entry =>
    have key : entry.1 = id := beq_iff_eq.mp (List.find?_some (p := fun e => e.1 == id) (a := entry) found)
    have member := List.mem_of_find?_eq_some found
    obtain ⟨index, _, read⟩ := List.mem_filterMap.mp member
    cases loaded : load index with
    | none => simp [loaded] at read
    | some value =>
      simp only [loaded, Option.map_some, Option.some.injEq] at read
      subst entry
      simp only [found, Option.map_some, Option.some.injEq] at hit
      subst value
      change index = id at key
      rwa [← key]

/-- Fetch each source and target row once. A missing row fails the check. -/
def checkCachedSlots (row : Nat → Option (Array Nat)) (chosen : Fin 10)
    (lower : Nat → Nat → Bool) (depth offset : Nat) (slots : PairIndex) : Bool :=
  (List.finRange slots.size).all fun i =>
    if slots[i].isEmpty then true else
      match row (offset + i.val) with
      | none => false
      | some source =>
        slots[i].all fun target =>
          match row target with
          | none => false
          | some dest =>
            (List.finRange (digitWidth depth)).all fun input =>
              match digitFieldMap chosen depth input with
              | none => true
              | some output =>
                let child := source[input.val]?.getD 0
                child == 0 || lower child (dest[output.val]?.getD 0)

/-- The same row and lower-index invariants can serve any number of fragments. -/
theorem checkCachedSlots_sound (tables : Tables) (row : Nat → Option (Array Nat))
    (chosen : Fin 10) (localLower lower : Nat → Nat → Bool)
    (depth offset : Nat) (slots : PairIndex)
    (rowSound : ∀ ref values, row ref = some values → ∀ field,
      values[field]?.getD 0 = tables.child depth ref field)
    (lowerSound : ∀ child target, localLower child target = true → lower child target = true)
    (pass : checkCachedSlots row chosen localLower depth offset slots = true) :
    checkSlots tables chosen lower depth offset slots = true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro target member
  have sourceCheck := (List.all_eq_true.mp pass) i hi
  have nonempty : slots[i].isEmpty = false := by
    cases empty : slots[i] with
    | nil => simp [empty] at member
    | cons hd tl => simp
  simp only [nonempty, Bool.false_eq_true, if_false] at sourceCheck
  cases src : row (offset + i.val) with
  | none => simp [src] at sourceCheck
  | some fromRow =>
    simp only [src] at sourceCheck
    have targetCheck := (List.all_eq_true.mp sourceCheck) target member
    cases dest : row target with
    | none => simp [dest] at targetCheck
    | some toRow =>
      simp only [dest] at targetCheck
      apply List.all_eq_true.mpr
      intro field hf
      have one := (List.all_eq_true.mp targetCheck) field hf
      cases step : digitFieldMap chosen depth field with
      | none => simp
      | some output =>
        simp only [step, Bool.or_eq_true] at one ⊢
        rw [← rowSound _ _ src field.val, ← rowSound _ _ dest output.val]
        exact one.imp id (lowerSound _ _)

/-- Full blocks have a fixed width. The final block may be shorter. -/
def fixedLayout {α : Type} (width : Nat) : List (Unit → Array α) → Prop
  | [] => True
  | [block] => (block ()).size ≤ width
  | block :: next :: rest => (block ()).size = width ∧ fixedLayout width (next :: rest)

def fixedRead {α : Type} (width : Nat) (blocks : List (Unit → Array α))
    (index : Nat) : Option α := do
  let block ← blocks[index / width]?
  (block ())[index % width]?

theorem fixedRead_eq {α : Type} (width : Nat) (positive : 0 < width)
    (blocks : List (Unit → Array α)) (layout : fixedLayout width blocks) (index : Nat) :
    fixedRead width blocks index = chunkedRow (blocks.map fun block => block ()) index := by
  induction blocks generalizing index with
  | nil => rfl
  | cons block rest ih =>
    cases rest with
    | nil =>
      have fits : (block ()).size ≤ width := layout
      by_cases inside : index < width
      · simp only [fixedRead, Nat.div_eq_of_lt inside, Nat.mod_eq_of_lt inside,
          List.getElem?_cons_zero, List.map_cons, List.map_nil,
          chunkedRow]
        by_cases present : index < (block ()).size
        · simp [present]
        · simp [present]
      · have quot := Nat.div_eq_sub_div positive (Nat.le_of_not_gt inside)
        have absent : ¬index < (block ()).size := by omega
        simp [fixedRead, quot, chunkedRow, absent]
    | cons next rest =>
      obtain ⟨size, lower⟩ := layout
      by_cases inside : index < width
      · simp [fixedRead, Nat.div_eq_of_lt inside, Nat.mod_eq_of_lt inside, chunkedRow, size, inside]
      · have quot := Nat.div_eq_sub_div positive (Nat.le_of_not_gt inside)
        have remain := Nat.mod_eq_sub_mod (Nat.le_of_not_gt inside)
        have restEq := ih lower (index - width)
        simpa [fixedRead, quot, remain, chunkedRow, size, inside] using restEq

theorem fixedRead_row_sound (tables : Tables) (depth width ref : Nat)
    (positive : 0 < width) (blocks : List (Unit → Array (Array Nat)))
    (layout : fixedLayout width blocks)
    (layerRead : tables[depth]? = some ((blocks.map fun block => block ()).foldl (· ++ ·) #[]))
    (nonzero : ref ≠ 0) (row : Array Nat) (hit : fixedRead width blocks (ref - 1) = some row)
    (field : Nat) : row[field]?.getD 0 = tables.child depth ref field := by
  rw [fixedRead_eq width positive blocks layout, chunkedRow_eq_foldl] at hit
  simp [Tables.child, nonzero, layerRead, hit]

/-- Store the length separately so lookup can skip a block without loading its rows. -/
structure RowBlock where
  size : Nat
  load : Unit → Array (Array Nat)

def RowBlock.lookup : List RowBlock → Nat → Option (Array Nat)
  | [], _ => none
  | block :: rest, index =>
    if index < block.size then (block.load ())[index]?
    else RowBlock.lookup rest (index - block.size)

theorem RowBlock.lookup_eq (blocks : List RowBlock) (index : Nat)
    (sizes : ∀ b ∈ blocks, (b.load ()).size = b.size) :
    RowBlock.lookup blocks index = chunkedRow (blocks.map fun b => b.load ()) index := by
  induction blocks generalizing index with
  | nil => rfl
  | cons block rest ih =>
    have size := sizes block (List.mem_cons_self ..)
    simp only [RowBlock.lookup, List.map_cons, chunkedRow, size]
    split
    · rfl
    · exact ih _ (fun b member => sizes b (List.mem_cons_of_mem _ member))

def RowBlock.child (blocks : List RowBlock) (ref field : Nat) : Nat :=
  if ref = 0 then 0 else
    ((RowBlock.lookup blocks (ref - 1)).getD #[])[field]?.getD 0

theorem RowBlock.child_eq (tables : Tables) (depth : Nat) (blocks : List RowBlock)
    (sizes : ∀ b ∈ blocks, (b.load ()).size = b.size)
    (layerRead : tables[depth]? = some ((blocks.map fun b => b.load ()).foldl (· ++ ·) #[]))
    (ref field : Nat) :
    RowBlock.child blocks ref field = tables.child depth ref field := by
  rw [Tables.child_of_chunks tables depth ref field _ layerRead]
  by_cases zero : ref = 0
  · simp [RowBlock.child, chunkedRowForRef, zero]
  · simp [RowBlock.child, chunkedRowForRef, zero, RowBlock.lookup_eq blocks _ sizes]

def RowBlock.totalSize (blocks : List RowBlock) : Nat :=
  (blocks.map RowBlock.size).sum

theorem RowBlock.lookup_at (before after : List RowBlock) (block : RowBlock)
    (slot : Nat) (inside : slot < block.size) :
    RowBlock.lookup (before ++ block :: after) (RowBlock.totalSize before + slot) =
      (block.load ())[slot]? := by
  induction before with
  | nil => simp [RowBlock.lookup, RowBlock.totalSize, inside]
  | cons earlier rest ih =>
    have index : RowBlock.totalSize (earlier :: rest) + slot =
        earlier.size + (RowBlock.totalSize rest + slot) := by
      simp only [RowBlock.totalSize, List.map_cons, List.sum_cons]
      omega
    rw [index]
    simp only [List.cons_append, RowBlock.lookup,
      if_neg (show ¬earlier.size + (RowBlock.totalSize rest + slot) < earlier.size by omega)]
    rw [show earlier.size + (RowBlock.totalSize rest + slot) - earlier.size =
      RowBlock.totalSize rest + slot by omega]
    exact ih

/-- Check only the local entries requested from one original row block. -/
def RowBlock.checkAgreement (lookup : Nat → Array Nat) (base : Nat)
    (block : RowBlock) (slots : List Nat) : Bool :=
  slots.all fun slot =>
    lookup (base + slot + 1) == ((block.load ())[slot]?.getD #[])

theorem RowBlock.checkAgreement_sound (before after : List RowBlock) (block : RowBlock)
    (lookup : Nat → Array Nat) (slots : List Nat)
    (pass : RowBlock.checkAgreement lookup (RowBlock.totalSize before) block slots = true)
    (slot : Nat) (member : slot ∈ slots) (inside : slot < block.size) (field : Nat) :
    (lookup (RowBlock.totalSize before + slot + 1))[field]?.getD 0 =
      RowBlock.child (before ++ block :: after) (RowBlock.totalSize before + slot + 1) field := by
  have row := beq_iff_eq.mp ((List.all_eq_true.mp pass) slot member)
  rw [row]
  simp only [RowBlock.child, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel,
    RowBlock.lookup_at before after block slot inside]

theorem checkSlots_blocks (tables : Tables) (chosen : Fin 10) (lower : Nat → Nat → Bool)
    (depth offset : Nat) (slots : PairIndex) (blocks : List RowBlock)
    (sizes : ∀ b ∈ blocks, (b.load ()).size = b.size)
    (layerRead : tables[depth]? = some ((blocks.map fun b => b.load ()).foldl (· ++ ·) #[])) :
    checkSlotsWith (RowBlock.child blocks) chosen lower depth offset slots =
      checkSlots tables chosen lower depth offset slots :=
  checkSlotsWith_eq tables _ chosen lower depth offset slots
    (fun _ _ _ ref _ => RowBlock.child_eq tables depth blocks sizes layerRead ref)

theorem checkSlots_sound (tables : Tables) (chosen : Fin 10) (lower : Nat → Nat → Bool)
    (depth offset : Nat) (slots : PairIndex) (pass : checkSlots tables chosen lower depth offset slots = true)
    (i : Fin slots.size) (target : Nat) (member : target ∈ slots[i]) :
    tables.checkPair tables (digitFieldMap chosen) lower depth (offset + i.val) target = true := by
  have row := (List.all_eq_true.mp pass) i (List.mem_finRange i)
  exact (List.all_eq_true.mp row) target member

theorem checkDigit_of_rows (tables : Tables) (root : Nat) (chosen : Fin 10)
    (index : Nat → PairIndex) (rootHit : (index 10).contains root root = true)
    (terminal : (index 0).pairs.all (fun (a, b) => a != 1 || b == 1) = true)
    (rows : ∀ k < 10, ∀ source target, (index (k + 1)).contains source target = true →
      tables.checkPair tables (digitFieldMap chosen) (index k).contains k source target = true) :
    checkDigit tables root chosen index = true := by
  simp only [checkDigit, Bool.and_eq_true]
  refine ⟨⟨rootHit, terminal⟩, List.all_eq_true.mpr (fun k hk => ?_)⟩
  apply List.all_eq_true.mpr
  rintro ⟨a, b⟩ edge
  exact rows k (List.mem_range.mp hk) a b (((index (k + 1)).contains_iff a b).mpr edge)

def containsChunk (chunks : List PairIndex) (source target : Nat) : Bool :=
  ((chunkedRow chunks source).getD []).contains target

def fixedContains (width : Nat) (blocks : List (Unit → PairIndex)) (source target : Nat) : Bool :=
  ((fixedRead width blocks source).getD []).contains target

theorem fixedContains_eq (width : Nat) (positive : 0 < width)
    (blocks : List (Unit → PairIndex)) (layout : fixedLayout width blocks) :
    fixedContains width blocks = containsChunk (blocks.map fun block => block ()) := by
  funext source target
  simp only [fixedContains, containsChunk, fixedRead_eq width positive blocks layout]

def fixedRow (width : Nat) (blocks : List (Unit → Array (Array Nat)))
    (ref : Nat) : Option (Array Nat) :=
  if ref = 0 then some #[] else fixedRead width blocks (ref - 1)

/-- Both layout proofs can be supplied once for a whole layer. -/
theorem checkFixedSlots_sound (tables : Tables) (width depth offset : Nat)
    (chosen : Fin 10) (slots : PairIndex)
    (rows : List (Unit → Array (Array Nat))) (lower : List (Unit → PairIndex))
    (positive : 0 < width) (rowLayout : fixedLayout width rows) (lowerLayout : fixedLayout width lower)
    (layerRead : tables[depth]? = some ((rows.map fun block => block ()).foldl (· ++ ·) #[]))
    (pass : checkCachedSlots (fixedRow width rows) chosen (fixedContains width lower)
      depth offset slots = true) :
    checkSlots tables chosen (containsChunk (lower.map fun block => block ())) depth offset slots = true := by
  apply checkCachedSlots_sound tables (fixedRow width rows) chosen (fixedContains width lower) _ _ _ _ ?_ ?_ pass
  · intro ref values hit field
    by_cases zero : ref = 0
    · subst ref
      have empty : values = #[] := by simpa [fixedRow] using hit.symm
      simp [empty, Tables.child]
    · have h : fixedRead width rows (ref - 1) = some values := by simpa [fixedRow, zero] using hit
      exact fixedRead_row_sound tables depth width ref positive rows rowLayout layerRead zero values h field
  · intro source target hit
    rwa [fixedContains_eq width positive lower lowerLayout] at hit

theorem containsChunk_eq (chunks : List PairIndex) (source target : Nat) :
    containsChunk chunks source target = PairIndex.contains (chunks.foldr (· ++ ·) #[]) source target := by
  simp only [containsChunk, chunkedRow_eq, PairIndex.contains]

theorem chunkedRow_at {α : Type} (before after : List (Array α)) (block : Array α)
    (slot : Nat) (inside : slot < block.size) :
    chunkedRow (before ++ block :: after) ((before.map Array.size).sum + slot) =
      block[slot]? := by
  induction before with
  | nil => simp [chunkedRow, inside]
  | cons earlier rest ih =>
    have index : ((earlier :: rest).map Array.size).sum + slot =
        earlier.size + ((rest.map Array.size).sum + slot) := by
      simp only [List.map_cons, List.sum_cons]
      omega
    rw [index]
    simp only [List.cons_append, chunkedRow,
      if_neg (show ¬earlier.size + ((rest.map Array.size).sum + slot) < earlier.size by omega)]
    rw [show earlier.size + ((rest.map Array.size).sum + slot) - earlier.size =
      (rest.map Array.size).sum + slot by omega]
    exact ih

/-- Compare only the target lists a fragment reads from one lower block. -/
def checkLowerAgreement (lookup : Nat → List Nat) (base : Nat)
    (block : PairIndex) (slots : List Nat) : Bool :=
  slots.all fun slot => lookup (base + slot) == (block[slot]?.getD [])

theorem checkLowerAgreement_sound (before after : List PairIndex) (block : PairIndex)
    (lookup : Nat → List Nat) (slots : List Nat)
    (accepted : checkLowerAgreement lookup (before.map Array.size).sum block slots = true)
    (slot target : Nat) (member : slot ∈ slots) (inside : slot < block.size) :
    (lookup ((before.map Array.size).sum + slot)).contains target =
      containsChunk (before ++ block :: after) ((before.map Array.size).sum + slot) target := by
  have row := beq_iff_eq.mp ((List.all_eq_true.mp accepted) slot member)
  rw [row]
  simp only [containsChunk, chunkedRow_at before after block slot inside]

/-- A fragment can retain only the targets its checked transitions need. -/
def checkLowerSubset (lookup : Nat → List Nat) (base : Nat)
    (block : PairIndex) (slots : List Nat) : Bool :=
  slots.all fun slot =>
    (lookup (base + slot)).all ((block[slot]?.getD []).contains)

theorem checkLowerSubset_sound (before after : List PairIndex) (block : PairIndex)
    (lookup : Nat → List Nat) (slots : List Nat)
    (accepted : checkLowerSubset lookup (before.map Array.size).sum block slots = true)
    (slot target : Nat) (member : slot ∈ slots) (inside : slot < block.size)
    (hit : (lookup ((before.map Array.size).sum + slot)).contains target = true) :
    containsChunk (before ++ block :: after) ((before.map Array.size).sum + slot) target = true := by
  have targets := (List.all_eq_true.mp accepted) slot member
  have full := (List.all_eq_true.mp targets) target (List.contains_iff_mem.mp hit)
  simpa only [containsChunk, chunkedRow_at before after block slot inside] using full

def checkChunks (tables : Tables) (chosen : Fin 10) (lower : Nat → Nat → Bool)
    (depth : Nat) : Nat → List PairIndex → Bool
  | _, [] => true
  | offset, slots :: rest =>
    checkSlots tables chosen lower depth offset slots &&
      checkChunks tables chosen lower depth (offset + slots.size) rest

/-- Check consecutive source chunks while reusing the same row and lower lookups. -/
def checkCachedChunks (row : Nat → Option (Array Nat)) (chosen : Fin 10)
    (lower : Nat → Nat → Bool) (depth : Nat) : Nat → List PairIndex → Bool
  | _, [] => true
  | offset, slots :: rest =>
    checkCachedSlots row chosen lower depth offset slots &&
      checkCachedChunks row chosen lower depth (offset + slots.size) rest

theorem checkCachedChunks_sound (tables : Tables) (row : Nat → Option (Array Nat))
    (chosen : Fin 10) (localLower lower : Nat → Nat → Bool) (depth offset : Nat)
    (chunks : List PairIndex)
    (rowSound : ∀ ref values, row ref = some values → ∀ field,
      values[field]?.getD 0 = tables.child depth ref field)
    (lowerSound : ∀ child target, localLower child target = true → lower child target = true)
    (pass : checkCachedChunks row chosen localLower depth offset chunks = true) :
    checkChunks tables chosen lower depth offset chunks = true := by
  induction chunks generalizing offset with
  | nil => rfl
  | cons slots rest ih =>
    simp only [checkCachedChunks, Bool.and_eq_true] at pass
    simp only [checkChunks, Bool.and_eq_true]
    exact ⟨checkCachedSlots_sound tables row chosen localLower lower depth offset slots
      rowSound lowerSound pass.1, ih _ pass.2⟩

theorem checkChunks_sound (tables : Tables) (chosen : Fin 10) (lower : Nat → Nat → Bool)
    (depth : Nat) (chunks : List PairIndex) (offset source target : Nat)
    (pass : checkChunks tables chosen lower depth offset chunks = true)
    (hit : containsChunk chunks source target = true) :
    tables.checkPair tables (digitFieldMap chosen) lower depth (offset + source) target = true := by
  induction chunks generalizing offset source with
  | nil => simp [containsChunk, chunkedRow] at hit
  | cons slots rest ih =>
    simp only [checkChunks, Bool.and_eq_true] at pass
    by_cases inside : source < slots.size
    · have h : target ∈ slots[source] := by
        simpa [containsChunk, chunkedRow, inside, Array.getElem?_eq_getElem inside] using hit
      exact checkSlots_sound tables chosen lower depth offset slots pass.1 ⟨source, inside⟩ target h
    · have nextHit : containsChunk rest (source - slots.size) target = true := by
        simpa [containsChunk, chunkedRow, inside] using hit
      have proof := ih (offset + slots.size) (source - slots.size) pass.2 nextHit
      have eq : offset + slots.size + (source - slots.size) = offset + source := by omega
      rwa [eq] at proof

theorem checkDigit_of_chunks (tables : Tables) (root : Nat) (chosen : Fin 10)
    (chunks : Nat → List PairIndex)
    (rootHit : containsChunk (chunks 10) root root = true)
    (terminal : (PairIndex.pairs ((chunks 0).foldr (· ++ ·) #[])).all
      (fun (a, b) => a != 1 || b == 1) = true)
    (layers : ∀ k < 10, checkChunks tables chosen (containsChunk (chunks k))
      k 0 (chunks (k + 1)) = true) :
    checkDigit tables root chosen (fun depth => (chunks depth).foldr (· ++ ·) #[]) = true := by
  apply checkDigit_of_rows tables root chosen _ ((containsChunk_eq _ _ _) ▸ rootHit) terminal
  intro k bound source target hit
  have proof := checkChunks_sound tables chosen (containsChunk (chunks k)) k (chunks (k + 1))
    0 source target (layers k bound) ((containsChunk_eq _ _ _).symm ▸ hit)
  have same : containsChunk (chunks k) =
      PairIndex.contains ((chunks k).foldr (· ++ ·) #[]) :=
    funext fun a => funext fun b => containsChunk_eq (chunks k) a b
  rw [same, Nat.zero_add] at proof
  exact proof

theorem checkDigit_sound (tables : Tables) (root : Nat) (chosen : Fin 10)
    (index : Nat → PairIndex) (accepted : checkDigit tables root chosen index = true)
    (source dest : Fields digitWidth 10) (step : move (digitFieldMap chosen) source = some dest)
    (member : tables.eval root source = true) : tables.eval root dest = true := by
  simp only [checkDigit, Bool.and_eq_true] at accepted
  exact tables.eval_imp_of_pair_index tables (digitFieldMap chosen) index accepted.1.2
    10 root root accepted.1.1
    (fun k bound => (List.all_eq_true.mp accepted.2) k (List.mem_range.mpr bound))
    source dest step member

theorem check_sound (tables : Tables) (root : Nat) (indexes : Array PairIndex) (ids : Array Nat)
    (accepted : check tables root indexes ids = true)
    (chosen : Fin 10) (source dest : Fields digitWidth 10)
    (step : move (digitFieldMap chosen) source = some dest)
    (member : tables.eval root source = true) : tables.eval root dest = true := by
  exact checkDigit_sound tables root chosen (scheduled indexes ids chosen)
    ((List.all_eq_true.mp accepted) chosen (List.mem_finRange chosen)) source dest step member

def checkDecoded (tables : Tables) (root : Nat) (decoded : Option (Array PairIndex))
    (schedule : Array Nat) : Bool :=
  match decoded with
  | none => false
  | some indexes => check tables root indexes schedule

theorem checkDecoded_sound (tables : Tables) (root : Nat) (decoded : Option (Array PairIndex))
    (schedule : Array Nat) (accepted : checkDecoded tables root decoded schedule = true)
    (chosen : Fin 10) (source dest : Fields digitWidth 10)
    (step : move (digitFieldMap chosen) source = some dest)
    (member : tables.eval root source = true) : tables.eval root dest = true := by
  cases decoded with
  | none => contradiction
  | some indexes => exact check_sound tables root indexes schedule accepted chosen source dest step member

end PackedClosureIndexes
