import Mathlib

namespace DiagramPreimage

variable (width : ℕ → ℕ)

/-- Layers are ordered from the largest field index down to zero. -/
def Fields : ℕ → Type
  | 0 => PUnit
  | n + 1 => Fin (width n) × Fields n

inductive Diagram : ℕ → Type
  | empty {n} : Diagram n
  | accept : Diagram 0
  | branch {n} (children : Fin (width n) → Diagram n) : Diagram (n + 1)

abbrev FieldMap := ∀ n, Fin (width n) → Option (Fin (width n))

variable {width}

def Diagram.eval : {n : ℕ} → Diagram width n → Fields width n → Bool
  | _, .empty, _ => false
  | _, .accept, _ => true
  | _, .branch children, state => (children state.1).eval state.2

def move (fields : FieldMap width) : {n : ℕ} → Fields width n → Option (Fields width n)
  | 0, state => some state
  | n + 1, state => do
    let head ← fields n state.1
    let tail ← move fields state.2
    pure (head, tail)

def Diagram.pull (fields : FieldMap width) : {n : ℕ} → Diagram width n → Diagram width n
  | _, .empty => .empty
  | _, .accept => .accept
  | n + 1, .branch children =>
    .branch fun input =>
      match fields n input with
      | none => .empty
      | some output => (children output).pull fields

theorem Diagram.eval_pull (fields : FieldMap width) {n : ℕ}
    (target : Diagram width n) (state : Fields width n) :
    (target.pull fields).eval state =
      ((move fields state).map target.eval).getD false := by
  induction target with
  | empty => cases move fields state <;> rfl
  | accept => rfl
  | @branch n children ih =>
    obtain ⟨head, tail⟩ := state
    cases update : fields n head with
    | none => simp [Diagram.pull, Diagram.eval, move, update]
    | some output =>
      simp only [Diagram.pull, move, update, Diagram.eval]
      rw [ih]
      cases move fields tail <;> rfl

theorem Diagram.eval_pull_iff (fields : FieldMap width) {n : ℕ}
    (target : Diagram width n) (state : Fields width n) :
    (target.pull fields).eval state = true ↔
      ∃ output, move fields state = some output ∧ target.eval output = true := by
  rw [Diagram.eval_pull]
  cases move fields state <;> simp

def Diagram.child {n : ℕ} (diagram : Diagram width (n + 1))
    (input : Fin (width n)) : Diagram width n :=
  match diagram with
  | .empty => .empty
  | .branch children => children input

theorem Diagram.eval_child {n : ℕ} (diagram : Diagram width (n + 1))
    (head : Fin (width n)) (tail : Fields width n) :
    (diagram.child head).eval tail = diagram.eval (head, tail) := by
  cases diagram <;> rfl

/-- Apply a Boolean set operation pointwise on the accepted states. -/
def Diagram.combine (op : Bool → Bool → Bool) :
    {n : ℕ} → Diagram width n → Diagram width n → Diagram width n
  | 0, left, right =>
    if op (left.eval PUnit.unit) (right.eval PUnit.unit) then .accept else .empty
  | _n + 1, left, right =>
    .branch fun input => (left.child input).combine op (right.child input)

theorem Diagram.eval_combine (op : Bool → Bool → Bool) {n : ℕ}
    (left right : Diagram width n) (state : Fields width n) :
    (left.combine op right).eval state = op (left.eval state) (right.eval state) := by
  induction n with
  | zero =>
    cases state
    simp only [Diagram.combine]
    split <;> simp_all [Diagram.eval]
  | succ n ih =>
    obtain ⟨head, tail⟩ := state
    simp only [Diagram.combine, Diagram.eval]
    rw [ih, Diagram.eval_child, Diagram.eval_child]

/-- Pull back a target along any of the listed componentwise moves. -/
def Diagram.pre {n : ℕ} (target : Diagram width n) :
    List (FieldMap width) → Diagram width n
  | [] => .empty
  | fields :: rest => (target.pull fields).combine (· || ·) (target.pre rest)

theorem Diagram.eval_pre_iff {n : ℕ} (target : Diagram width n)
    (choices : List (FieldMap width)) (state : Fields width n) :
    (target.pre choices).eval state = true ↔
      ∃ fields ∈ choices, ∃ output,
        move fields state = some output ∧ target.eval output = true := by
  induction choices with
  | nil => simp [Diagram.pre, Diagram.eval]
  | cons fields rest ih =>
    rw [Diagram.pre, Diagram.eval_combine, Bool.or_eq_true, Diagram.eval_pull_iff, ih]
    simp only [List.mem_cons]
    constructor
    · rintro (path | ⟨choice, member, path⟩)
      · exact ⟨fields, Or.inl rfl, path⟩
      · exact ⟨choice, Or.inr member, path⟩
    · rintro ⟨choice, rfl | member, path⟩
      · exact Or.inl path
      · exact Or.inr ⟨choice, member, path⟩


abbrev Tables := Array (Array (Array ℕ))

/-- References are one-based within a layer. Zero denotes the empty set. -/
def Tables.child (tables : Tables) (layer id field : ℕ) : ℕ :=
  if id = 0 then 0 else
    let rows := tables[layer]?.getD #[]
    let row := rows[id - 1]?.getD #[]
    row[field]?.getD 0

def Tables.eval {width : ℕ → ℕ} (tables : Tables) :
    {n : ℕ} → ℕ → Fields width n → Bool
  | 0, id, _ => id == 1
  | n + 1, id, state =>
    tables.eval (tables.child n id state.1.val) state.2

def Tables.expand (width : ℕ → ℕ) (tables : Tables) : (n : ℕ) → ℕ → Diagram width n
  | 0, id => if id == 1 then .accept else .empty
  | n + 1, id => .branch fun field => tables.expand width n (tables.child n id field.val)

theorem Tables.eval_expand (tables : Tables) (n id : ℕ) (state : Fields width n) :
    (tables.expand width n id).eval state = tables.eval id state := by
  induction n generalizing id with
  | zero =>
    simp only [Tables.expand, Tables.eval]
    split <;> simp_all [Diagram.eval]
  | succ n ih =>
    obtain ⟨head, tail⟩ := state
    simp only [Tables.expand, Tables.eval, Diagram.eval]
    exact ih _ _

def word16 (bytes : ByteArray) (offset : ℕ) : Option ℕ := do
  let low ← bytes[offset]?
  let high ← bytes[offset + 1]?
  pure (low.toNat + 256 * high.toNat)

/-- Decode the ten-layer little-endian certificate emitted by check_reset. -/
def decodeCertificate (bytes : ByteArray) : Option (Tables × ℕ) := do
  let mut offset := 0
  let mut tables := #[]
  let mut previousRows := 1
  for layer in [:10] do
    let count ← word16 bytes offset
    offset := offset + 2
    let mut rows := #[]
    for _ in [:count] do
      let mut children := #[]
      for _ in [:2 * layer + 3] do
        let child ← word16 bytes offset
        guard (child ≤ previousRows)
        children := children.push child
        offset := offset + 2
      rows := rows.push children
    tables := tables.push rows
    previousRows := count
  let root ← word16 bytes offset
  guard (0 < root ∧ root ≤ previousRows ∧ offset + 2 = bytes.size)
  pure (tables, root)


/-- The field contains zero for absence, an age for a paired copy,
or the age plus the radius for a copy that needs a partner. -/
def digitWidth (digit : ℕ) : ℕ := 2 * digit + 3

def digitFieldMap (chosen : Fin 10) : FieldMap digitWidth := fun digit field =>
  let radius := digit + 1
  let age := if radius < field.val then field.val - radius else field.val
  if digit = chosen.val then
    if age = 0 then some ⟨radius + 1, by unfold digitWidth; omega⟩
    else if age = radius then some ⟨1, by unfold digitWidth; omega⟩
    else none
  else if overdue : field.val = 2 * radius then none
  else if 0 < age ∧ age < radius then
    some ⟨field.val + 1, by
      have valid := field.isLt
      unfold digitWidth at valid ⊢
      omega⟩
  else some ⟨0, by unfold digitWidth; omega⟩

def zeroFields : (n : ℕ) → Fields digitWidth n
  | 0 => PUnit.unit
  | digit + 1 =>
    (⟨if digit = 0 then 1 else 0, by unfold digitWidth; split <;> omega⟩,
      zeroFields digit)

def decimalChoices : List (FieldMap digitWidth) :=
  List.ofFn digitFieldMap

end DiagramPreimage
