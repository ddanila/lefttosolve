import Std

namespace DiagramPreimage

local notation "ℕ" => Nat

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

/-- Assemble the layered tuple from digit fields indexed in ascending order. -/
def Fields.ofFn : (n : ℕ) → (∀ i : Fin n, Fin (width i.val)) → Fields width n
  | 0, _ => PUnit.unit
  | n + 1, fn =>
    (fn ⟨n, Nat.lt_succ_self n⟩, Fields.ofFn n (fun i => fn i.castSucc))

/-- The move succeeds with the specified output exactly when every
individual field move succeeds with its specified output. -/
theorem move_ofFn_iff (fields : FieldMap width) (n : ℕ)
    (input output : ∀ i : Fin n, Fin (width i.val)) :
    move fields (Fields.ofFn n input) = some (Fields.ofFn n output) ↔
      ∀ i : Fin n, fields i.val (input i) = some (output i) := by
  induction n with
  | zero =>
    simp [move, Fields.ofFn]
  | succ n ih =>
    let top : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    have splitIndex :
        (∀ i : Fin (n + 1), fields i.val (input i) = some (output i)) ↔
          fields n (input top) = some (output top) ∧
            (∀ i : Fin n, fields i.val (input i.castSucc) = some (output i.castSucc)) := by
      constructor
      · intro all
        exact ⟨all top, fun i => all i.castSucc⟩
      · rintro ⟨atTop, below⟩ i
        by_cases hi : i.val < n
        · exact below ⟨i.val, hi⟩
        · have eq : i = top := Fin.ext (by change i.val = n; have := i.isLt; omega)
          subst i
          exact atTop
    rw [splitIndex, ← ih]
    change (do
      let head ← fields n (input top)
      let tail ← move fields (Fields.ofFn n (fun i => input i.castSucc))
      pure (head, tail)) = some (output top, Fields.ofFn n (fun i => output i.castSucc)) ↔ _
    cases fields n (input top) <;>
      cases move fields (Fields.ofFn n (fun i => input i.castSucc)) <;> simp

theorem move_ofFn_isSome_iff (fields : FieldMap width) (n : ℕ)
    (input : ∀ i : Fin n, Fin (width i.val)) :
    (move fields (Fields.ofFn n input)).isSome = true ↔
      ∀ i : Fin n, (fields i.val (input i)).isSome = true := by
  constructor
  · intro success
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih =>
      let top : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      change ((do
        let head ← fields n (input top)
        let tail ← move fields (Fields.ofFn n (fun i => input i.castSucc))
        pure (head, tail) : Option (Fields width (n + 1)))).isSome = true at success
      cases head : fields n (input top) with
      | none => simp [head] at success
      | some value =>
        have tail : (move fields (Fields.ofFn n (fun i => input i.castSucc))).isSome = true := by
          cases h : move fields (Fields.ofFn n (fun i => input i.castSucc)) <;>
            simp_all
        intro i
        by_cases hi : i.val < n
        · exact ih _ tail ⟨i.val, hi⟩
        · have eq : i = top := Fin.ext (by change i.val = n; have := i.isLt; omega)
          subst i
          change (fields n (input top)).isSome = true
          simp [head]
  · intro all
    let output (i : Fin n) : Fin (width i.val) := (fields i.val (input i)).get (all i)
    have each (i : Fin n) : fields i.val (input i) = some (output i) := by
      exact Option.eq_some_of_isSome (all i)
    rw [(move_ofFn_iff fields n input output).mpr each]
    rfl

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

theorem Tables.eval_zero (tables : Tables) (n : ℕ) (state : Fields width n) :
    tables.eval 0 state = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa [Tables.eval, Tables.child] using ih state.2

/-- The largest valid reference at a depth, including the accepting
terminal at depth zero. -/
def Tables.maxRef (tables : Tables) : ℕ → ℕ
  | 0 => 1
  | depth + 1 => (tables[depth]?.getD #[]).size

def Tables.Closed (width : ℕ → ℕ) (tables : Tables) : Prop :=
  ∀ depth id (field : Fin (width depth)), id ≤ tables.maxRef (depth + 1) →
    tables.child depth id field.val ≤ tables.maxRef depth

/-- If old child pointers are retained, evaluating any old valid
reference gives the same answer after the tables grow. -/
theorem Tables.eval_preserved (old new : Tables)
    (closed : old.Closed width)
    (same : ∀ depth id (field : Fin (width depth)), id ≤ old.maxRef (depth + 1) →
      new.child depth id field.val = old.child depth id field.val)
    (n id : ℕ) (valid : id ≤ old.maxRef n) (state : Fields width n) :
    new.eval id state = old.eval id state := by
  induction n generalizing id with
  | zero => rfl
  | succ n ih =>
    obtain ⟨head, tail⟩ := state
    simp only [Tables.eval]
    rw [same n id head valid]
    exact ih _ (closed n id head valid) tail

/-- A partial renumbering preserves evaluation on every retained root
when it preserves terminals and commutes with child lookups. -/
theorem Tables.eval_reindexed (old new : Tables) (refs : ℕ → ℕ → Option ℕ)
    (terminal : ∀ a b, refs 0 a = some b → (b == 1) = (a == 1))
    (children : ∀ depth a b, refs (depth + 1) a = some b →
      ∀ field : Fin (width depth),
        refs depth (old.child depth a field.val) = some (new.child depth b field.val))
    (n a b : ℕ) (retained : refs n a = some b) (state : Fields width n) :
    new.eval b state = old.eval a state := by
  induction n generalizing a b with
  | zero => exact terminal a b retained
  | succ n ih =>
    obtain ⟨head, tail⟩ := state
    exact ih _ _ (children n a b retained head) tail

/-- The mapping for each layer is indexed by the old one-based reference.
An absent entry drops the row. Zero and the terminals keep their references. -/
def Tables.remapRef (maps : Array (Array (Option ℕ))) : ℕ → ℕ → Option ℕ
  | 0, id => some id
  | depth + 1, id =>
    if id = 0 then some 0 else
      ((maps[depth]?.getD #[])[id - 1]?).getD none

def Tables.checkRemapLayer (width : ℕ → ℕ) (old new : Tables)
    (maps : Array (Array (Option ℕ))) (depth : ℕ) : Bool :=
  (List.range (old.maxRef (depth + 1) + 1)).all fun a =>
    match Tables.remapRef maps (depth + 1) a with
    | none => true
    | some b =>
      (b ≤ new.maxRef (depth + 1)) &&
      (List.finRange (width depth)).all fun field =>
        Tables.remapRef maps depth (old.child depth a field.val) ==
          some (new.child depth b field.val)

def Tables.checkRemap (width : ℕ → ℕ) (old new : Tables)
    (maps : Array (Array (Option ℕ))) (depth : ℕ) : Bool :=
  (List.range depth).all (old.checkRemapLayer width new maps)

theorem Tables.checkRemap_top_bound (old new : Tables)
    (maps : Array (Array (Option ℕ))) (depth a b : ℕ)
    (valid : a ≤ old.maxRef (depth + 1))
    (retained : Tables.remapRef maps (depth + 1) a = some b)
    (pass : old.checkRemap width new maps (depth + 1) = true) :
    b ≤ new.maxRef (depth + 1) := by
  have layer := (List.all_eq_true.mp pass) depth (List.mem_range.mpr (by omega))
  have row := (List.all_eq_true.mp layer) a (List.mem_range.mpr (by omega))
  simp only [retained, Bool.and_eq_true, decide_eq_true_eq] at row
  exact row.1

theorem Tables.checkRemap_sound (old new : Tables) (maps : Array (Array (Option ℕ)))
    (depth a b : ℕ) (closed : old.Closed width) (valid : a ≤ old.maxRef depth)
    (retained : Tables.remapRef maps depth a = some b)
    (pass : old.checkRemap width new maps depth = true) (state : Fields width depth) :
    new.eval b state = old.eval a state := by
  let refs n a := if n ≤ depth ∧ a ≤ old.maxRef n then Tables.remapRef maps n a else none
  apply old.eval_reindexed new refs _ _ depth a b _ state
  · intro l r h
    dsimp only [refs] at h
    split at h
    · have same : l = r := Option.some.inj h
      rw [same]
    · contradiction
  · intro n l r h field
    have good : n + 1 ≤ depth ∧ l ≤ old.maxRef (n + 1) := by
      dsimp only [refs] at h
      split at h
      · assumption
      · contradiction
    have layer := (List.all_eq_true.mp pass) n (List.mem_range.mpr (by omega))
    have row := (List.all_eq_true.mp layer) l (List.mem_range.mpr (by omega))
    have mapped : Tables.remapRef maps (n + 1) l = some r := by
      simpa [refs, good] using h
    simp only [mapped, Bool.and_eq_true] at row
    have child := (List.all_eq_true.mp row.2) field
      (List.mem_finRange field)
    have childGood : n ≤ depth ∧ old.child n l field.val ≤ old.maxRef n :=
      ⟨by omega, closed n l field good.2⟩
    simpa [refs, childGood] using child
  · simpa [refs, valid] using retained

structure CompactedTables where
  tables : Tables
  maps : Array (Array (Option ℕ))

/-- Copy the rows reachable from one reference, visiting children before
assigning a new reference to the parent. Shared children are copied once. -/
def Tables.copyReachable (width : ℕ → ℕ) (old : Tables) :
    ℕ → ℕ → CompactedTables → ℕ × CompactedTables
  | 0, id, result => (id, result)
  | depth + 1, id, result =>
    if id = 0 ∨ old.maxRef (depth + 1) < id then (0, result) else
      match Tables.remapRef result.maps (depth + 1) id with
      | some found => (found, result)
      | none =>
        let (row, next) := (List.range (width depth)).foldl
          (fun (row, current) field =>
            let (child, updated) := old.copyReachable width depth
              (old.child depth id field) current
            (row.push child, updated))
          (#[], result)
        let (rows, tables) := next.tables.swapAt! depth #[]
        let (map, maps) := next.maps.swapAt! depth #[]
        let fresh := rows.size + 1
        (fresh, ⟨tables.set! depth (rows.push row),
          maps.set! depth (map.set! (id - 1) (some fresh))⟩)

/-- Generate a compact table and partial renumbering for roots at one depth. -/
def Tables.compact (width : ℕ → ℕ) (old : Tables) (depth : ℕ)
    (roots : List ℕ) : List ℕ × CompactedTables :=
  let initial : CompactedTables :=
    ⟨Array.replicate depth #[], (List.range depth).toArray.map fun layer =>
      Array.replicate (old.maxRef (layer + 1)) none⟩
  let (reverseRoots, result) := roots.foldl (fun (reverseRoots, current) root =>
    let (fresh, updated) := old.copyReachable width depth root current
    (fresh :: reverseRoots, updated)) ([], initial)
  (reverseRoots.reverse, result)

/-- Characterize a preimage computed while restricting the source.
The relation describes the entries of a memo table for the selected move. -/
theorem Tables.eval_restricted_pull (input output : Tables) (fields : FieldMap width)
    (related : ℕ → ℕ → ℕ → ℕ → Prop)
    (terminal : ∀ domain target result, related 0 domain target result →
      (result == 1) = ((domain == 1) && (target == 1)))
    (children : ∀ depth domain target result, related (depth + 1) domain target result →
      ∀ head : Fin (width depth),
        match fields depth head with
        | none => output.child depth result head.val = 0
        | some next => related depth (input.child depth domain head.val)
            (input.child depth target next.val) (output.child depth result head.val))
    (n domain target result : ℕ) (entry : related n domain target result)
    (state : Fields width n) :
    output.eval result state = (input.eval domain state &&
      ((move fields state).map (fun dest => input.eval target dest)).getD false) := by
  induction n generalizing domain target result with
  | zero => exact terminal domain target result entry
  | succ n ih =>
    obtain ⟨head, tail⟩ := state
    have row := children n domain target result entry head
    cases update : fields n head with
    | none =>
      simp only [update] at row
      simp [Tables.eval, move, update, row, output.eval_zero n tail]
    | some next =>
      simp only [update] at row
      simp only [Tables.eval, move, update]
      rw [ih _ _ _ row tail]
      cases move fields tail <;> rfl

/-- A relation on references that is closed under paired child lookups
certifies inclusion after applying the selected field map. -/
theorem Tables.eval_imp_of_simulation {width : ℕ → ℕ} (source target : Tables)
    (fields : FieldMap width) (related : ℕ → ℕ → ℕ → Prop)
    (terminal : ∀ a b, related 0 a b → a = 1 → b = 1)
    (children : ∀ n a b, related (n + 1) a b →
      ∀ input output, fields n input = some output →
        source.child n a input.val = 0 ∨
          related n (source.child n a input.val) (target.child n b output.val))
    (n a b : ℕ) (root : related n a b) (state dest : Fields width n)
    (edge : move fields state = some dest) (member : source.eval a state = true) :
    target.eval b dest = true := by
  induction n generalizing a b with
  | zero =>
    exact beq_iff_eq.mpr (terminal a b root (beq_iff_eq.mp member))
  | succ n ih =>
    obtain ⟨input, tail⟩ := state
    obtain ⟨output, rest⟩ := dest
    cases head : fields n input with
    | none => simp [move, head] at edge
    | some next =>
      cases suffix : move fields tail with
      | none => simp [move, head, suffix] at edge
      | some nextTail =>
        have pair : (some ((next, nextTail) : Fields width (n + 1))) = some (output, rest) := by
          simp only [move, head, suffix] at edge
          exact edge
        have same := Prod.mk.inj (Option.some.inj pair)
        obtain ⟨rfl, rfl⟩ := same
        rcases children n a b root input next head with empty | relatedChild
        · change source.eval (source.child n a input.val) tail = true at member
          rw [empty, Tables.eval_zero] at member
          contradiction
        · exact ih _ _ relatedChild tail nextTail suffix member

/-- The diagonal field map turns the same certificate into ordinary
pointwise inclusion between two layered tables. -/
theorem Tables.eval_imp_of_inclusion {width : ℕ → ℕ} (source target : Tables)
    (related : ℕ → ℕ → ℕ → Prop)
    (terminal : ∀ a b, related 0 a b → a = 1 → b = 1)
    (children : ∀ n a b, related (n + 1) a b → ∀ field : Fin (width n),
      source.child n a field.val = 0 ∨
        related n (source.child n a field.val) (target.child n b field.val))
    (n a b : ℕ) (root : related n a b) (state : Fields width n)
    (member : source.eval a state = true) : target.eval b state = true := by
  let identity : FieldMap width := fun _ field => some field
  have unchanged (n : ℕ) (state : Fields width n) : move identity state = some state := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨field, tail⟩ := state
      simp [move, identity, ih tail]
  apply source.eval_imp_of_simulation target identity related terminal _ n a b root
    state state (unchanged n state) member
  intro depth left right pair input output equal
  have same : input = output := Option.some.inj equal
  subst output
  exact children depth left right pair input

/-- Validate the outgoing child pairs of one reference pair.
The supplied test looks up child pairs in the preceding layer. -/
def Tables.checkPair {width : ℕ → ℕ} (source target : Tables) (fields : FieldMap width)
    (test : ℕ → ℕ → Bool) (depth a b : ℕ) : Bool :=
  (List.finRange (width depth)).all fun input =>
    match fields depth input with
    | none => true
    | some output =>
      let child := source.child depth a input.val
      child == 0 || test child (target.child depth b output.val)

def Tables.checkPairLayer {width : ℕ → ℕ} (source target : Tables) (fields : FieldMap width)
    (test : ℕ → ℕ → Bool) (depth : ℕ) (pairs : List (ℕ × ℕ)) : Bool :=
  pairs.all fun (a, b) => source.checkPair target fields test depth a b

theorem Tables.checkPair_sound {width : ℕ → ℕ} (source target : Tables) (fields : FieldMap width)
    (test : ℕ → ℕ → Bool) (depth a b : ℕ)
    (pass : source.checkPair target fields test depth a b = true)
    (input output : Fin (width depth)) (edge : fields depth input = some output) :
    source.child depth a input.val = 0 ∨
      test (source.child depth a input.val) (target.child depth b output.val) = true := by
  have atInput := (List.all_eq_true.mp pass) input (List.mem_finRange input)
  rw [edge] at atInput
  simpa only [Bool.or_eq_true, beq_iff_eq] using atInput

/-- Layer checks can be evaluated independently. Membership tests may
use an index as long as every positive hit has a pair in the list. -/
theorem Tables.eval_imp_of_pair_checks {width : ℕ → ℕ} (source target : Tables)
    (fields : FieldMap width) (pairs : ℕ → List (ℕ × ℕ))
    (test : ℕ → ℕ → ℕ → Bool)
    (hits : ∀ n a b, test n a b = true → (a, b) ∈ pairs n)
    (terminal : (pairs 0).all (fun (a, b) => a != 1 || b == 1) = true)
    (n a b : ℕ) (root : (a, b) ∈ pairs n)
    (checked : ∀ k < n, source.checkPairLayer target fields (test k) k (pairs (k + 1)) = true)
    (state dest : Fields width n) (edge : move fields state = some dest)
    (member : source.eval a state = true) : target.eval b dest = true := by
  let related (k a b : ℕ) := k ≤ n ∧ (a, b) ∈ pairs k
  apply source.eval_imp_of_simulation target fields related _ _ n a b
    ⟨Nat.le_refl _, root⟩ state dest edge member
  · intro l r pair accepts
    have result := (List.all_eq_true.mp terminal) (l, r) pair.2
    simpa [accepts] using result
  · intro depth l r pair input output valid
    have enough : depth < n := pair.1
    have pass : source.checkPair target fields (test depth) depth l r = true :=
      (List.all_eq_true.mp (checked depth enough)) (l, r) pair.2
    rcases source.checkPair_sound target fields (test depth) depth l r pass input output valid with
      empty | found
    · exact Or.inl empty
    · exact Or.inr ⟨Nat.le_of_lt enough, hits _ _ _ found⟩

/-- Index pairs by their source reference. Each slot contains the
short list of related target references. -/
abbrev PairIndex := Array (List ℕ)

def PairIndex.contains (index : PairIndex) (source target : ℕ) : Bool :=
  (index[source]?.getD []).contains target

def PairIndex.pairs (index : PairIndex) : List (ℕ × ℕ) :=
  (List.finRange index.size).flatMap fun source =>
    index[source].map fun target => (source.val, target)

theorem PairIndex.contains_iff (index : PairIndex) (source target : ℕ) :
    index.contains source target = true ↔ (source, target) ∈ index.pairs := by
  constructor
  · intro hit
    have inRange : source < index.size := by
      by_cases good : source < index.size
      · exact good
      · have missing := Array.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt good)
        simp [PairIndex.contains, missing] at hit
    have member : target ∈ index[source] := by
      simpa [PairIndex.contains, Array.getElem?_eq_getElem inRange] using hit
    apply List.mem_flatMap.mpr
    exact ⟨⟨source, inRange⟩, List.mem_finRange _, List.mem_map.mpr ⟨target, member, rfl⟩⟩
  · intro member
    obtain ⟨slot, _, pair⟩ := List.mem_flatMap.mp member
    obtain ⟨entry, found, equal⟩ := List.mem_map.mp pair
    have src : slot.val = source := congrArg Prod.fst equal
    have dest : entry = target := congrArg Prod.snd equal
    subst source
    subst target
    simpa [PairIndex.contains, Array.getElem?_eq_getElem slot.isLt] using found

theorem Tables.eval_imp_of_pair_index {width : ℕ → ℕ} (source target : Tables)
    (fields : FieldMap width) (index : ℕ → PairIndex)
    (terminal : (index 0).pairs.all (fun (a, b) => a != 1 || b == 1) = true)
    (n a b : ℕ) (root : (index n).contains a b = true)
    (checked : ∀ k < n,
      source.checkPairLayer target fields (index k).contains k (index (k + 1)).pairs = true)
    (state dest : Fields width n) (edge : move fields state = some dest)
    (member : source.eval a state = true) : target.eval b dest = true :=
  source.eval_imp_of_pair_checks target fields (fun k => (index k).pairs)
    (fun k => (index k).contains) (fun k l r => ((index k).contains_iff l r).mp)
    terminal n a b (((index n).contains_iff a b).mp root) checked state dest edge member

private theorem mem_eraseReps {α : Type} [BEq α] [LawfulBEq α] (value : α) (entries : List α) :
    value ∈ entries.eraseReps ↔ value ∈ entries := by
  have loop (head : α) (tail acc : List α) :
      value ∈ List.eraseRepsBy.loop (· == ·) head tail acc ↔
        value = head ∨ value ∈ tail ∨ value ∈ acc := by
    induction tail generalizing head acc with
    | nil => simp [List.eraseRepsBy.loop, or_comm]
    | cons next rest ih =>
      by_cases same : head = next
      · subst next
        simp [List.eraseRepsBy.loop, ih] <;> grind
      · have different : (head == next) = false := by simpa using same
        simp only [List.eraseRepsBy.loop, different, ih, List.mem_cons]
        grind
  cases entries with
  | nil => rfl
  | cons head tail => simpa [List.eraseReps, List.eraseRepsBy] using loop head tail []

private def dedupPairs (pairs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (pairs.mergeSort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2))).eraseReps

private theorem mem_dedupPairs (pair : ℕ × ℕ) (pairs : List (ℕ × ℕ)) :
    pair ∈ dedupPairs pairs ↔ pair ∈ pairs :=
  (mem_eraseReps _ _).trans List.mem_mergeSort

/-- Generate the next layer of simulation pairs from the current layer. -/
def Tables.nextPairs {width : ℕ → ℕ} (source target : Tables) (fields : FieldMap width)
    (depth : ℕ) (pairs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  dedupPairs (pairs.flatMap fun (a, b) =>
    (List.finRange (width depth)).filterMap fun input => do
      let output ← fields depth input
      let child := source.child depth a input.val
      if child = 0 then none else some (child, target.child depth b output.val))

/-- Read a row by walking chunk sizes, without concatenating the arrays. -/
def chunkedRow {α : Type} : List (Array α) → ℕ → Option α
  | [], _ => none
  | chunk :: remaining, index =>
    if index < chunk.size then chunk[index]?
    else chunkedRow remaining (index - chunk.size)

/-- The chunk lookup has the same result as a lookup in the joined rows. -/
theorem chunkedRow_eq {α : Type} (chunks : List (Array α)) (index : ℕ) :
    chunkedRow chunks index = (chunks.foldr (· ++ ·) #[])[index]? := by
  induction chunks generalizing index with
  | nil => simp [chunkedRow]
  | cons chunk remaining ih =>
    simp only [chunkedRow, List.foldr_cons]
    split
    · rename_i inside
      exact (Array.getElem?_append_left inside).symm
    · rename_i outside
      rw [ih, Array.getElem?_append_right (Nat.le_of_not_gt outside)]

/-- The same lookup lemma for left-associated array concatenation. -/
theorem chunkedRow_eq_foldl {α : Type} (chunks : List (Array α)) (index : ℕ) :
    chunkedRow chunks index = (chunks.foldl (· ++ ·) #[])[index]? := by
  have join (prefixRows : Array α) :
      chunks.foldl (· ++ ·) prefixRows = prefixRows ++ chunks.foldr (· ++ ·) #[] := by
    induction chunks generalizing prefixRows with
    | nil => simp
    | cons chunk remaining ih =>
      simp only [List.foldl_cons, List.foldr_cons, ih, Array.append_assoc]
  rw [chunkedRow_eq, join, Array.empty_append]

/-- Generate a singleton fragment from its two concrete rows. -/
def nextPairsOfRows {width : ℕ → ℕ} (fields : FieldMap width)
    (depth : ℕ) (source target : Array ℕ) : List (ℕ × ℕ) :=
  dedupPairs ((List.finRange (width depth)).filterMap fun input => do
    let output ← fields depth input
    let child := source[input.val]?.getD 0
    if child = 0 then none else some (child, target[output.val]?.getD 0))

theorem Tables.child_of_row {tables : Tables} {depth id : ℕ} {rows : Array (Array ℕ)} {row : Array ℕ}
    (nonzero : id ≠ 0) (layerRead : tables[depth]? = some rows) (rowRead : rows[id - 1]? = some row)
    (field : ℕ) : tables.child depth id field = row[field]?.getD 0 := by
  simp [Tables.child, nonzero, layerRead, rowRead]

theorem Tables.nextPairs_singleton_of_rows {width : ℕ → ℕ}
    (source target : Tables) (fields : FieldMap width) (depth a b : ℕ)
    (left right : Array ℕ)
    (leftRead : ∀ i, source.child depth a i = left[i]?.getD 0)
    (rightRead : ∀ i, target.child depth b i = right[i]?.getD 0) :
    source.nextPairs target fields depth [(a, b)] = nextPairsOfRows fields depth left right := by
  simp only [Tables.nextPairs, nextPairsOfRows, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, leftRead, rightRead]

def chunkedRowForRef (chunks : List (Array (Array ℕ))) (id : ℕ) : Array ℕ :=
  if id = 0 then #[] else (chunkedRow chunks (id - 1)).getD #[]

theorem Tables.child_of_chunks (tables : Tables) (depth id field : ℕ)
    (chunks : List (Array (Array ℕ)))
    (layerRead : tables[depth]? = some (chunks.foldl (· ++ ·) #[])) :
    tables.child depth id field = (chunkedRowForRef chunks id)[field]?.getD 0 := by
  by_cases zero : id = 0
  · simp [Tables.child, chunkedRowForRef, zero]
  · simp only [Tables.child, chunkedRowForRef, if_neg zero, layerRead, Option.getD_some,
      chunkedRow_eq_foldl]

private def nextPairsByRows {width : ℕ → ℕ} (fields : FieldMap width) (depth : ℕ)
    (source target : ℕ → Array ℕ) (pairs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  dedupPairs (pairs.flatMap fun (a, b) =>
    let left := source a
    let right := target b
    (List.finRange (width depth)).filterMap fun input => do
      let output ← fields depth input
      let child := left[input.val]?.getD 0
      if child = 0 then none else some (child, right[output.val]?.getD 0))

theorem Tables.child_of_indexed_layer (tables : Tables) (depth count id field : Nat)
    (read : Nat → Array Nat)
    (layerRead : tables[depth]? = some (Array.ofFn fun row : Fin count => read row.val)) :
    tables.child depth id field =
      (if id = 0 ∨ count ≤ id - 1 then #[] else read (id - 1))[field]?.getD 0 := by
  by_cases zero : id = 0
  · simp [Tables.child, zero]
  by_cases inside : id - 1 < count
  · simp [Tables.child, zero, layerRead, inside, Nat.not_le_of_lt inside]
  · simp [Tables.child, zero, layerRead, inside, Nat.le_of_not_gt inside]

/-- Use a row lookup with the same child references as the table. -/
theorem Tables.nextPairs_of_rowLookups {width : ℕ → ℕ}
    (source target : Tables) (fields : FieldMap width) (depth : ℕ) (pairs : List (ℕ × ℕ))
    (left right : ℕ → Array ℕ)
    (sourceChild : ∀ id field, source.child depth id field = (left id)[field]?.getD 0)
    (targetChild : ∀ id field, target.child depth id field = (right id)[field]?.getD 0) :
    source.nextPairs target fields depth pairs = nextPairsByRows fields depth left right pairs := by
  simp only [Tables.nextPairs, nextPairsByRows, sourceChild, targetChild]

/-- Compute a layer from chunked tables, loading each pair's two rows once. -/
def nextPairsFromChunks {width : ℕ → ℕ} (fields : FieldMap width) (depth : ℕ)
    (source target : List (Array (Array ℕ))) (pairs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  nextPairsByRows fields depth (chunkedRowForRef source) (chunkedRowForRef target) pairs

theorem Tables.nextPairs_of_chunks {width : ℕ → ℕ} (source target : Tables) (fields : FieldMap width)
    (depth : ℕ) (pairs : List (ℕ × ℕ)) (left right : List (Array (Array ℕ)))
    (sourceLayer : source[depth]? = some (left.foldl (· ++ ·) #[]))
    (targetLayer : target[depth]? = some (right.foldl (· ++ ·) #[])) :
    source.nextPairs target fields depth pairs = nextPairsFromChunks fields depth left right pairs := by
  exact source.nextPairs_of_rowLookups target fields depth pairs _ _
    (fun id field => source.child_of_chunks depth id field left sourceLayer)
    (fun id field => target.child_of_chunks depth id field right targetLayer)

/-- Skip a block using its recorded row count without decoding its rows. -/
def chunkedRowSized {α : Type} : List (ℕ × (Unit → Array α)) → ℕ → Option α
  | [], _ => none
  | (size, read) :: rest, index =>
    if index < size then (read ())[index]?
    else chunkedRowSized rest (index - size)

theorem chunkedRowSized_eq {α : Type} (chunks : List (ℕ × (Unit → Array α))) (index : ℕ)
    (sizes : ∀ block ∈ chunks, (block.2 ()).size = block.1) :
    chunkedRowSized chunks index = chunkedRow (chunks.map fun block => block.2 ()) index := by
  induction chunks generalizing index with
  | nil => rfl
  | cons block rest ih =>
    obtain ⟨size, read⟩ := block
    have same := sizes (size, read) (List.mem_cons_self ..)
    simp only [chunkedRowSized, List.map_cons, chunkedRow, same]
    split
    · rfl
    · exact ih _ (fun block found => sizes block (List.mem_cons_of_mem _ found))

private def rowForSizedRef (chunks : List (ℕ × (Unit → Array (Array ℕ)))) (id : ℕ) : Array ℕ :=
  if id = 0 then #[] else (chunkedRowSized chunks (id - 1)).getD #[]

def nextPairsFromSizedChunks {width : ℕ → ℕ} (fields : FieldMap width) (depth : ℕ)
    (source target : List (ℕ × (Unit → Array (Array ℕ)))) (pairs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  nextPairsByRows fields depth (rowForSizedRef source) (rowForSizedRef target) pairs

theorem Tables.nextPairs_of_sized_chunks {width : ℕ → ℕ}
    (source target : Tables) (fields : FieldMap width) (depth : ℕ) (pairs : List (ℕ × ℕ))
    (left right : List (ℕ × (Unit → Array (Array ℕ))))
    (leftSizes : ∀ block ∈ left, (block.2 ()).size = block.1)
    (rightSizes : ∀ block ∈ right, (block.2 ()).size = block.1)
    (sourceLayer : source[depth]? = some ((left.map fun block => block.2 ()).foldl (· ++ ·) #[]))
    (targetLayer : target[depth]? = some ((right.map fun block => block.2 ()).foldl (· ++ ·) #[])) :
    source.nextPairs target fields depth pairs = nextPairsFromSizedChunks fields depth left right pairs := by
  rw [source.nextPairs_of_chunks target fields depth pairs _ _ sourceLayer targetLayer]
  have leftEq (i : ℕ) := chunkedRowSized_eq left i leftSizes
  have rightEq (i : ℕ) := chunkedRowSized_eq right i rightSizes
  simp only [nextPairsFromChunks, nextPairsFromSizedChunks]
  congr 1 <;> funext id <;> simp only [rowForSizedRef, chunkedRowForRef, leftEq, rightEq]

/-- One step reads only the selected source and target layer. -/
theorem Tables.nextPairs_congr_layers {width : ℕ → ℕ}
    (source target smallSource smallTarget : Tables) (fields : FieldMap width)
    (depth : ℕ) (pairs : List (ℕ × ℕ))
    (sameSource : source[depth]? = smallSource[depth]?)
    (sameTarget : target[depth]? = smallTarget[depth]?) :
    source.nextPairs target fields depth pairs =
      smallSource.nextPairs smallTarget fields depth pairs := by
  simp only [Tables.nextPairs, Tables.child, sameSource, sameTarget]

/-- A scan fragment needs only the rows named by its input pairs. -/
theorem Tables.nextPairs_congr_children {width : ℕ → ℕ}
    (source target smallSource smallTarget : Tables) (fields : FieldMap width)
    (depth : ℕ) (pairs : List (ℕ × ℕ))
    (same : ∀ a b, (a, b) ∈ pairs → ∀ field,
      source.child depth a field = smallSource.child depth a field ∧
        target.child depth b field = smallTarget.child depth b field) :
    source.nextPairs target fields depth pairs =
      smallSource.nextPairs smallTarget fields depth pairs := by
  unfold Tables.nextPairs
  congr 1
  induction pairs with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨a, b⟩ := pair
    simp only [List.flatMap_cons]
    congr 1
    · apply congrArg (List.filterMap · (List.finRange (width depth)))
      funext input
      cases mapped : fields depth input with
      | none => rfl
      | some output =>
        have sameAt := same a b (List.mem_cons_self ..)
        change (if source.child depth a input.val = 0 then none
          else some (source.child depth a input.val, target.child depth b output.val)) =
          (if smallSource.child depth a input.val = 0 then none
          else some (smallSource.child depth a input.val, smallTarget.child depth b output.val))
        rw [(sameAt input.val).1, (sameAt output.val).2]
    · exact ih (fun l r member field => same l r (List.mem_cons_of_mem _ member) field)

theorem Tables.mem_nextPairs {width : ℕ → ℕ} (source target : Tables) (fields : FieldMap width)
    (depth a b : ℕ) (pairs : List (ℕ × ℕ)) (pair : (a, b) ∈ pairs)
    (input output : Fin (width depth)) (edge : fields depth input = some output)
    (nonzero : source.child depth a input.val ≠ 0) :
    (source.child depth a input.val, target.child depth b output.val) ∈
      source.nextPairs target fields depth pairs := by
  apply (mem_dedupPairs _ _).mpr
  apply List.mem_flatMap.mpr
  refine ⟨(a, b), pair, List.mem_filterMap.mpr ⟨input, List.mem_finRange input, ?_⟩⟩
  simp [edge, nonzero]

/-- Fragment results jointly cover the children of the concatenated frontier. -/
theorem Tables.mem_nextPairs_flatten {width : ℕ → ℕ} (source target : Tables)
    (fields : FieldMap width) (depth : ℕ) (parts : List (List (ℕ × ℕ))) (child : ℕ × ℕ) :
    child ∈ source.nextPairs target fields depth parts.flatten ↔
      ∃ part ∈ parts, child ∈ source.nextPairs target fields depth part := by
  simp only [Tables.nextPairs, mem_dedupPairs, List.mem_flatMap, List.mem_flatten]
  constructor
  · rintro ⟨pair, ⟨part, inParts, inPart⟩, found⟩
    exact ⟨part, inParts, pair, inPart, found⟩
  · rintro ⟨part, inParts, pair, inPart, found⟩
    exact ⟨pair, ⟨part, inParts, inPart⟩, found⟩

/-- Merge independently evaluated fragments into one frontier. -/
def nextPairsFromSizedFragments {width : ℕ → ℕ} (fields : FieldMap width) (depth : ℕ)
    (source target : List (ℕ × (Unit → Array (Array ℕ)))) (parts : List (List (ℕ × ℕ))) :
    List (ℕ × ℕ) :=
  dedupPairs (parts.flatMap (nextPairsFromSizedChunks fields depth source target))

theorem Tables.mem_nextPairs_of_sized_fragments {width : ℕ → ℕ}
    (source target : Tables) (fields : FieldMap width) (depth : ℕ)
    (parts : List (List (ℕ × ℕ))) (child : ℕ × ℕ)
    (left right : List (ℕ × (Unit → Array (Array ℕ))))
    (leftSizes : ∀ block ∈ left, (block.2 ()).size = block.1)
    (rightSizes : ∀ block ∈ right, (block.2 ()).size = block.1)
    (sourceLayer : source[depth]? = some ((left.map fun block => block.2 ()).foldl (· ++ ·) #[]))
    (targetLayer : target[depth]? = some ((right.map fun block => block.2 ()).foldl (· ++ ·) #[])) :
    child ∈ source.nextPairs target fields depth parts.flatten ↔
      child ∈ nextPairsFromSizedFragments fields depth left right parts := by
  rw [source.mem_nextPairs_flatten target fields depth parts child]
  simp only [nextPairsFromSizedFragments, mem_dedupPairs, List.mem_flatMap]
  have agrees (part : List (ℕ × ℕ)) :=
    source.nextPairs_of_sized_chunks target fields depth part left right
      leftSizes rightSizes sourceLayer targetLayer
  simp only [agrees]

/-- A layer can be checked in fragments. Each fragment's generated
children need only be included in the certified layer below it. -/
theorem Tables.eval_imp_of_pair_fragments {width : ℕ → ℕ} (source target : Tables)
    (fields : FieldMap width) (layers : ℕ → List (ℕ × ℕ)) (n a b : ℕ)
    (root : (a, b) ∈ layers n)
    (terminal : (layers 0).all (fun (l, r) => l != 1 || r == 1) = true)
    (fragments : ∀ k < n, ∀ pair ∈ layers (k + 1), ∃ part : List (ℕ × ℕ),
      pair ∈ part ∧ ∀ child ∈ source.nextPairs target fields k part, child ∈ layers k)
    (state dest : Fields width n) (edge : move fields state = some dest)
    (member : source.eval a state = true) : target.eval b dest = true := by
  let related (k l r : ℕ) := k ≤ n ∧ (l, r) ∈ layers k
  apply source.eval_imp_of_simulation target fields related _ _ n a b
    ⟨Nat.le_refl _, root⟩ state dest edge member
  · intro l r wherePair accepts
    have result := (List.all_eq_true.mp terminal) (l, r) wherePair.2
    simpa [accepts] using result
  · intro depth l r wherePair input output taken
    by_cases empty : source.child depth l input.val = 0
    · exact Or.inl empty
    · obtain ⟨part, inPart, children⟩ := fragments depth wherePair.1 (l, r) wherePair.2
      have child := source.mem_nextPairs target fields depth l r part inPart input output taken empty
      exact Or.inr ⟨Nat.le_of_lt wherePair.1, children _ child⟩

/-- Check only the pairs reachable from the supplied roots, storing one
layer at a time. This avoids embedding the pair lists as certificate data. -/
def Tables.scanPairs {width : ℕ → ℕ} (source target : Tables) (fields : FieldMap width) :
    ℕ → List (ℕ × ℕ) → Bool
  | 0, pairs => pairs.all fun (a, b) => a != 1 || b == 1
  | depth + 1, pairs => source.scanPairs target fields depth (source.nextPairs target fields depth pairs)

/-- Run the pair scan directly on chunked rows, without constructing
the concatenated tables during evaluation. -/
def scanPairsFromChunks {width : ℕ → ℕ} (fields : FieldMap width)
    (source target : ℕ → List (Array (Array ℕ))) : ℕ → List (ℕ × ℕ) → Bool
  | 0, pairs => pairs.all fun (a, b) => a != 1 || b == 1
  | depth + 1, pairs => scanPairsFromChunks fields source target depth
      (nextPairsFromChunks fields depth (source depth) (target depth) pairs)

theorem Tables.scanPairs_of_chunks {width : ℕ → ℕ} (source target : Tables)
    (fields : FieldMap width) (left right : ℕ → List (Array (Array ℕ)))
    (n : ℕ) (pairs : List (ℕ × ℕ))
    (sourceLayers : ∀ k < n, source[k]? = some ((left k).foldl (· ++ ·) #[]))
    (targetLayers : ∀ k < n, target[k]? = some ((right k).foldl (· ++ ·) #[])) :
    source.scanPairs target fields n pairs = scanPairsFromChunks fields left right n pairs := by
  induction n generalizing pairs with
  | zero => rfl
  | succ n ih =>
    rw [Tables.scanPairs, scanPairsFromChunks,
      source.nextPairs_of_chunks target fields n pairs _ _
        (sourceLayers n (Nat.lt_succ_self n)) (targetLayers n (Nat.lt_succ_self n))]
    apply ih
    · exact fun k hk => sourceLayers k (Nat.lt_trans hk (Nat.lt_succ_self n))
    · exact fun k hk => targetLayers k (Nat.lt_trans hk (Nat.lt_succ_self n))

/-- A scan can be certified by equations for its individual layers.
Each equation can reduce using the preceding layer's literal pairs. -/
theorem Tables.scanPairs_of_layers {width : ℕ → ℕ} (source target : Tables)
    (fields : FieldMap width) (layers : ℕ → List (ℕ × ℕ)) (n : ℕ)
    (steps : ∀ k < n,
      source.nextPairs target fields k (layers (k + 1)) = layers k)
    (terminal : (layers 0).all (fun (a, b) => a != 1 || b == 1) = true) :
    source.scanPairs target fields n (layers n) = true := by
  induction n with
  | zero => exact terminal
  | succ n ih =>
    rw [Tables.scanPairs, steps n (Nat.lt_succ_self n)]
    exact ih fun k hk => steps k (Nat.lt_trans hk (Nat.lt_succ_self n))

theorem Tables.scanPairs_sound {width : ℕ → ℕ} (source target : Tables) (fields : FieldMap width)
    (depth : ℕ) (pairs : List (ℕ × ℕ))
    (pass : source.scanPairs target fields depth pairs = true)
    (a b : ℕ) (pair : (a, b) ∈ pairs) (state dest : Fields width depth)
    (edge : move fields state = some dest) (member : source.eval a state = true) :
    target.eval b dest = true := by
  induction depth generalizing pairs a b with
  | zero =>
    have accepts : a = 1 := beq_iff_eq.mp member
    have result := (List.all_eq_true.mp pass) (a, b) pair
    simpa [Tables.eval, accepts] using result
  | succ depth ih =>
    obtain ⟨input, tail⟩ := state
    obtain ⟨output, rest⟩ := dest
    cases head : fields depth input with
    | none => simp [move, head] at edge
    | some next =>
      cases suffix : move fields tail with
      | none => simp [move, head, suffix] at edge
      | some nextTail =>
        have same : (some ((next, nextTail) : Fields width (depth + 1))) = some (output, rest) := by
          simp only [move, head, suffix] at edge
          exact edge
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
        change source.eval (source.child depth a input.val) tail = true at member
        have nonzero : source.child depth a input.val ≠ 0 := by
          intro empty
          rw [empty, Tables.eval_zero] at member
          contradiction
        exact ih _ pass _ _ (source.mem_nextPairs target fields depth a b pairs pair input next head nonzero)
          tail nextTail suffix member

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

/-- Encode an age and whether its copy still needs a partner on the right. -/
def packDigit (digit age : ℕ) (pending : Bool) (bound : age ≤ digit + 1) :
    Fin (digitWidth digit) :=
  ⟨age + (if pending then digit + 1 else 0), by
    unfold digitWidth
    cases pending <;> simp <;> omega⟩

/-- A missing copy carries no pending obligation. On selection, a due
copy gives its successor a left partner, even if it was itself pending. -/
theorem digitFieldMap_chosen (chosen : Fin 10) (age : ℕ) (pending : Bool)
    (bound : age ≤ chosen.val + 1) (absent : age = 0 → pending = false) :
    digitFieldMap chosen chosen.val (packDigit chosen.val age pending bound) =
      if age = 0 then some (packDigit chosen.val 1 true (by omega))
      else if age = chosen.val + 1 then some (packDigit chosen.val 1 false (by omega))
      else none := by
  by_cases zero : age = 0
  · simp [digitFieldMap, packDigit, zero, absent zero, Nat.add_comm]
  · have positive : 0 < age := by omega
    cases pending
    · simp [digitFieldMap, packDigit, show ¬ chosen.val + 1 < age by omega,
        zero, Nat.add_comm]
    · have exceeds : chosen.val + 1 < age + (chosen.val + 1) := by omega
      simp [digitFieldMap, packDigit, exceeds, zero, Nat.add_comm]

/-- An unselected copy expires at its deadline. This is legal only if
it already has a left partner. A younger copy keeps its obligation. -/
theorem digitFieldMap_other (chosen : Fin 10) (digit age : ℕ) (pending : Bool)
    (other : digit ≠ chosen.val) (bound : age ≤ digit + 1)
    (absent : age = 0 → pending = false) :
    digitFieldMap chosen digit (packDigit digit age pending bound) =
      if age = digit + 1 ∧ pending = true then none
      else if keep : 0 < age ∧ age < digit + 1 then
        some (packDigit digit (age + 1) pending (by omega))
      else some (packDigit digit 0 false (by omega)) := by
  by_cases zero : age = 0
  · simp [digitFieldMap, packDigit, other, zero, absent zero]
  · have positive : 0 < age := by omega
    cases pending
    · have below : ¬ digit + 1 < age := by omega
      have notOverdue : age ≠ 2 * (digit + 1) := by omega
      simp [digitFieldMap, packDigit, other, below, notOverdue]
      split <;> simp_all
    · have exceeds : digit + 1 < age + (digit + 1) := by omega
      have overdue : age + (digit + 1) = 2 * (digit + 1) ↔ age = digit + 1 := by omega
      simp [digitFieldMap, packDigit, other, exceeds, overdue]
      split <;> simp_all [Nat.add_right_comm]
      split <;> simp_all

/-- A packed context accepts precisely the chosen digit's cooldown test
and every other digit's pending-deadline test. -/
theorem decimal_move_isSome_iff (chosen : Fin 10)
    (age : Fin 10 → ℕ) (pending : Fin 10 → Bool)
    (bound : ∀ i, age i ≤ i.val + 1)
    (absent : ∀ i, age i = 0 → pending i = false) :
    (move (digitFieldMap chosen)
      (Fields.ofFn 10 (fun i => packDigit i.val (age i) (pending i) (bound i)))).isSome = true ↔
      (age chosen = 0 ∨ age chosen = chosen.val + 1) ∧
        ∀ i : Fin 10, i ≠ chosen → age i = i.val + 1 → pending i = false := by
  rw [move_ofFn_isSome_iff]
  have selected :
      (digitFieldMap chosen chosen.val
        (packDigit chosen.val (age chosen) (pending chosen) (bound chosen))).isSome = true ↔
        age chosen = 0 ∨ age chosen = chosen.val + 1 := by
    rw [digitFieldMap_chosen chosen _ _ _ (absent chosen)]
    split <;> simp_all
  have other (i : Fin 10) (diff : i ≠ chosen) :
      (digitFieldMap chosen i.val
        (packDigit i.val (age i) (pending i) (bound i))).isSome = true ↔
        (age i = i.val + 1 → pending i = false) := by
    rw [digitFieldMap_other chosen _ _ _ (fun h => diff (Fin.ext h)) _ (absent i)]
    by_cases due : age i = i.val + 1 <;> cases pending i <;>
      simp [due] <;> split <;> rfl
  constructor
  · intro all
    exact ⟨selected.mp (all chosen), fun i diff => (other i diff).mp (all i)⟩
  · rintro ⟨cooldown, deadlines⟩ i
    by_cases eq : i = chosen
    · subst i
      exact selected.mpr cooldown
    · exact (other i eq).mpr (deadlines i eq)

def digitClosureCheck (tables : Tables) (root : ℕ) : Bool :=
  (List.finRange 10).all fun chosen => tables.scanPairs tables (digitFieldMap chosen) 10 [(root, root)]

theorem digitClosureCheck_sound (tables : Tables) (root : ℕ)
    (accepted : digitClosureCheck tables root = true)
    (chosen : Fin 10) (source dest : Fields digitWidth 10)
    (edge : move (digitFieldMap chosen) source = some dest)
    (member : tables.eval root source = true) : tables.eval root dest = true :=
  tables.scanPairs_sound tables (digitFieldMap chosen) 10 [(root, root)]
    ((List.all_eq_true.mp accepted) chosen (List.mem_finRange chosen))
    root root (List.mem_cons_self ..) source dest edge member

def zeroFields : (n : ℕ) → Fields digitWidth n
  | 0 => PUnit.unit
  | digit + 1 =>
    (⟨if digit = 0 then 1 else 0, by unfold digitWidth; split <;> omega⟩,
      zeroFields digit)

def decimalChoices : List (FieldMap digitWidth) :=
  List.ofFn digitFieldMap


namespace Replay

abbrev Row := Array ℕ

structure Store where
  tables : Tables
  ids : Array (Std.HashMap Row ℕ)
  memo : Std.HashMap (ℕ × ℕ × ℕ) ℕ := {}

private def rowIndex (rows : Array Row) : Std.HashMap Row ℕ :=
  (List.finRange rows.size).foldl (fun index i => index.insert rows[i] (i.val + 1)) {}

def Store.ofTables (tables : Tables) : Store :=
  { tables, ids := tables.map rowIndex }

def intern (depth : ℕ) (row : Row) : StateM Store ℕ := do
  if row.all (· == 0) then return 0
  modifyGet fun store =>
    let (index, ids) := store.ids.swapAt! depth {}
    match index[row]? with
    | some id => (id, { store with ids := ids.set! depth index })
    | none =>
      let (rows, tables) := store.tables.swapAt! depth #[]
      let id := rows.size + 1
      (id, { store with
        ids := ids.set! depth (index.insert row id)
        tables := tables.set! depth (rows.push row) })

theorem intern_run (store : Store) (depth : ℕ) (row : Row)
    (layers : depth < store.tables.size) (indices : depth < store.ids.size) :
    (intern depth row).run store =
      if row.all (· == 0) then (0, store)
      else
        let index := store.ids[depth]
        match index[row]? with
        | some id => (id, store)
        | none =>
          let rows := store.tables[depth]
          let id := rows.size + 1
          (id, { store with
            ids := store.ids.set depth (index.insert row id)
            tables := store.tables.set depth (rows.push row) }) := by
  by_cases zero : row.all (· == 0)
  · rw [if_pos zero]
    simp only [intern, zero, if_true]
    rfl
  · simp only [intern, zero, Bool.false_eq_true, if_false]
    change (let (index, ids) := store.ids.swapAt! depth {}
      match index[row]? with
      | some id => (id, { store with ids := ids.set! depth index })
      | none =>
        let (rows, tables) := store.tables.swapAt! depth #[]
        let id := rows.size + 1
        (id, { store with
          ids := ids.set! depth (index.insert row id)
          tables := tables.set! depth (rows.push row) })) = _
    rw [Array.swapAt!_def indices, Array.swapAt!_def layers]
    simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, Array.size_set,
      indices, layers, dite_true, Array.set_set]
    cases store.ids[depth][row]? <;> simp [Array.set_getElem_self]

/-- The row index may omit rows, but any hit must point to the matching row. -/
def Store.IndexSound (store : Store) : Prop :=
  ∀ depth (inTables : depth < store.tables.size) (inIndex : depth < store.ids.size)
    (row : Row) (id : ℕ), store.ids[depth][row]? = some id →
    0 < id ∧ store.tables[depth][id - 1]? = some row

private theorem rowIndex_sound (rows : Array Row)
    (key : Row) (id : ℕ) (hit : (rowIndex rows)[key]? = some id) :
    0 < id ∧ rows[id - 1]? = some key := by
  let step (index : Std.HashMap Row ℕ) (i : Fin rows.size) :=
    index.insert rows[i] (i.val + 1)
  have fold_sound (positions : List (Fin rows.size)) (index : Std.HashMap Row ℕ)
      (initial : ∀ value, index[key]? = some value →
        0 < value ∧ rows[value - 1]? = some key) :
      ∀ value, (positions.foldl step index)[key]? = some value →
        0 < value ∧ rows[value - 1]? = some key := by
    induction positions generalizing index with
    | nil => exact initial
    | cons i rest ih =>
      rw [List.foldl_cons]
      apply ih
      intro value found
      simp only [step, Std.HashMap.getElem?_insert, beq_iff_eq] at found
      split at found
      · rename_i same
        simp only [Option.some.injEq] at found
        subst value
        exact ⟨by omega, by simpa [Array.getElem?_eq_getElem i.isLt] using same⟩
      · exact initial value found
  exact fold_sound _ {} (by simp) id hit

theorem Store.ofTables_index_sound (tables : Tables) :
    (Store.ofTables tables).IndexSound := by
  intro depth _ _ row id hit
  simp only [Store.ofTables, Array.getElem_map] at hit
  exact rowIndex_sound _ row id hit

theorem intern_old_row (store : Store) (depth : ℕ) (row : Row)
    (layers : depth < store.tables.size) (indices : depth < store.ids.size)
    (layer slot : ℕ) (oldRow : Row)
    (found : ((store.tables[layer]?.getD #[])[slot]?) = some oldRow) :
    ((((intern depth row).run store).2.tables[layer]?.getD #[])[slot]?) = some oldRow := by
  rw [intern_run store depth row layers indices]
  split
  · exact found
  · dsimp only
    split
    · exact found
    · by_cases eq : layer = depth
      · subst layer
        simp [Array.getElem?_set_self layers, Array.getElem?_eq_getElem layers] at found ⊢
        have inRows : slot < store.tables[depth].size := by
          by_cases inBounds : slot < store.tables[depth].size
          · exact inBounds
          · exfalso
            simp [Array.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt inBounds)] at found
        simpa [Array.getElem?_push, inRows, Nat.ne_of_lt inRows] using found
      · simpa [Array.getElem?_set_ne layers (Ne.symm eq)] using found

theorem intern_row (store : Store) (depth : ℕ) (row : Row)
    (layers : depth < store.tables.size) (indices : depth < store.ids.size)
    (sound : store.IndexSound) (nonzero : row.all (· == 0) = false) :
    let (id, next) := (intern depth row).run store
    0 < id ∧ ((next.tables[depth]?.getD #[])[id - 1]?) = some row := by
  rw [intern_run store depth row layers indices]
  simp only [nonzero, Bool.false_eq_true, if_false]
  split
  · rename_i id hit
    simpa [Array.getElem?_eq_getElem layers] using sound depth layers indices row id hit
  · simp [Array.getElem?_set_self layers]

theorem intern_shape (store : Store) (depth : ℕ) (row : Row)
    (layers : depth < store.tables.size) (indices : depth < store.ids.size) :
    let next := ((intern depth row).run store).2
    next.tables.size = store.tables.size ∧ next.ids.size = store.ids.size ∧
      next.memo = store.memo := by
  rw [intern_run store depth row layers indices]
  split
  · exact ⟨rfl, rfl, rfl⟩
  · dsimp only
    split <;> simp

theorem intern_index_sound (store : Store) (depth : ℕ) (row : Row)
    (layers : depth < store.tables.size) (indices : depth < store.ids.size)
    (sound : store.IndexSound) : ((intern depth row).run store).2.IndexSound := by
  rw [intern_run store depth row layers indices]
  split
  · exact sound
  · dsimp only
    split
    · exact sound
    · intro layer inTables inIndex key id hit
      have oldTables : layer < store.tables.size := by simpa using inTables
      have oldIndex : layer < store.ids.size := by simpa using inIndex
      by_cases sameLayer : layer = depth
      · subst layer
        simp only [Array.getElem_set_self, Std.HashMap.getElem?_insert, beq_iff_eq] at hit
        simp only [Array.getElem_set_self]
        by_cases sameRow : row = key
        · subst key
          simp only [if_true, Option.some.injEq] at hit
          subst id
          simp
        · rw [if_neg sameRow] at hit
          obtain ⟨positive, found⟩ := sound depth layers indices key id hit
          have inRows := Array.getElem?_eq_some_iff.mp found
          obtain ⟨inside, _⟩ := inRows
          exact ⟨positive, by simpa [Array.getElem?_push, inside, Nat.ne_of_lt inside] using found⟩
      · rw [Array.getElem_set_ne indices oldIndex (Ne.symm sameLayer)] at hit
        rw [Array.getElem_set_ne layers oldTables (Ne.symm sameLayer)]
        exact sound layer oldTables oldIndex key id hit

theorem intern_child (store : Store) (depth : ℕ) (row : Row)
    (layers : depth < store.tables.size) (indices : depth < store.ids.size)
    (sound : store.IndexSound) (field : ℕ) :
    let (id, next) := (intern depth row).run store
    next.tables.child depth id field = row[field]?.getD 0 := by
  cases zero : row.all (· == 0) with
  | false =>
    have h := intern_row store depth row layers indices sound zero
    cases run : (intern depth row).run store with
    | mk id next =>
      rw [run] at h
      simp [Tables.child, Nat.ne_of_gt h.1, h.2]
  | true =>
    have run : (intern depth row).run store = (0, store) := by
      rw [intern_run store depth row layers indices, if_pos zero]
    rw [run]
    simp only [Tables.child, ↓reduceIte]
    by_cases inside : field < row.size
    · have value := (Array.all_eq_true.mp zero) field inside
      simpa [Array.getElem?_eq_getElem inside] using (beq_iff_eq.mp value).symm
    · simp [Array.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt inside)]

theorem intern_old_child (store : Store) (depth : ℕ) (row : Row)
    (layers : depth < store.tables.size) (indices : depth < store.ids.size)
    (layer id field : ℕ) (valid : id ≤ store.tables.maxRef (layer + 1)) :
    (((intern depth row).run store).2.tables).child layer id field =
      store.tables.child layer id field := by
  by_cases zero : id = 0
  · simp [Tables.child, zero]
  · have inRows : id - 1 < (store.tables[layer]?.getD #[]).size := by
      change id ≤ (store.tables[layer]?.getD #[]).size at valid
      omega
    let old := (store.tables[layer]?.getD #[])[id - 1]
    have found : (store.tables[layer]?.getD #[])[id - 1]? = some old :=
      Array.getElem?_eq_getElem inRows
    have retained := intern_old_row store depth row layers indices layer (id - 1) old found
    simp [Tables.child, zero, found, retained]

theorem intern_ref_bounds (store : Store) (depth : ℕ) (row : Row)
    (layers : depth < store.tables.size) (indices : depth < store.ids.size)
    (sound : store.IndexSound) :
    let result := (intern depth row).run store
    result.1 ≤ result.2.tables.maxRef (depth + 1) ∧
      ∀ n, store.tables.maxRef n ≤ result.2.tables.maxRef n := by
  dsimp only
  rw [intern_run store depth row layers indices]
  split
  · simp
  · dsimp only
    cases hit : store.ids[depth][row]? with
    | some id =>
      obtain ⟨positive, found⟩ := sound depth layers indices row id hit
      obtain ⟨inside, _⟩ := Array.getElem?_eq_some_iff.mp found
      constructor
      · simp [Tables.maxRef, Array.getElem?_eq_getElem layers]
        omega
      · intro n
        exact Nat.le_refl _
    | none =>
      constructor
      · simp [Tables.maxRef]
      · intro n
        cases n with
        | zero => simp [Tables.maxRef]
        | succ layer =>
          by_cases same : layer = depth
          · subst layer
            simp [Tables.maxRef, Array.getElem?_eq_getElem layers]
          · simp [Tables.maxRef, Array.getElem?_set_ne layers (Ne.symm same)]

theorem intern_ref_cases (store : Store) (depth : ℕ) (row : Row)
    (layers : depth < store.tables.size) (indices : depth < store.ids.size)
    (layer id : ℕ)
    (valid : id ≤ ((intern depth row).run store).2.tables.maxRef (layer + 1)) :
    id ≤ store.tables.maxRef (layer + 1) ∨
      layer = depth ∧ id = ((intern depth row).run store).1 := by
  rw [intern_run store depth row layers indices] at valid ⊢
  split at valid
  · exact Or.inl valid
  · rename_i nonzero
    simp only [nonzero] at ⊢
    cases hit : store.ids[depth][row]? with
    | some result =>
      simp only [hit] at valid
      exact Or.inl valid
    | none =>
      by_cases same : layer = depth
      · subst layer
        simp [hit, Tables.maxRef, Array.getElem?_eq_getElem layers] at valid ⊢
        omega
      · apply Or.inl
        simpa [hit, Tables.maxRef, Array.getElem?_set_ne layers (Ne.symm same)] using valid

theorem intern_closed (store : Store) (depth : ℕ) (row : Row)
    (layers : depth < store.tables.size) (indices : depth < store.ids.size)
    (sound : store.IndexSound) (closed : store.tables.Closed digitWidth)
    (children : ∀ i : Fin (digitWidth depth), row[i.val]?.getD 0 ≤ store.tables.maxRef depth) :
    ((intern depth row).run store).2.tables.Closed digitWidth := by
  intro layer id field valid
  have grows := (intern_ref_bounds store depth row layers indices sound).2
  rcases intern_ref_cases store depth row layers indices layer id valid with old | ⟨same, fresh⟩
  · rw [intern_old_child store depth row layers indices layer id field.val old]
    exact Nat.le_trans (closed layer id field old) (grows layer)
  · subst layer
    subst id
    have read := intern_child store depth row layers indices sound field.val
    cases run : (intern depth row).run store with
    | mk result next =>
      rw [run] at read grows
      change next.tables.child depth result field.val ≤ next.tables.maxRef depth
      rw [read]
      exact Nat.le_trans (children field) (grows depth)

theorem intern_eval_preserved (store : Store) (depth : ℕ) (row : Row)
    (layers : depth < store.tables.size) (indices : depth < store.ids.size)
    (closed : store.tables.Closed digitWidth) (n id : ℕ)
    (valid : id ≤ store.tables.maxRef n) (state : Fields digitWidth n) :
    ((intern depth row).run store).2.tables.eval id state = store.tables.eval id state :=
  Tables.eval_preserved _ _ closed
    (fun layer ref field h => intern_old_child store depth row layers indices layer ref field.val h)
    n id valid state

/-- The newly interned row evaluates by taking its chosen child in
the original tables. This also covers a row compressed to zero. -/
theorem intern_eval (store : Store) (depth : ℕ) (row : Row)
    (layers : depth < store.tables.size) (indices : depth < store.ids.size)
    (sound : store.IndexSound) (closed : store.tables.Closed digitWidth)
    (children : ∀ i : Fin (digitWidth depth), row[i.val]?.getD 0 ≤ store.tables.maxRef depth)
    (state : Fields digitWidth (depth + 1)) :
    let result := (intern depth row).run store
    result.2.tables.eval result.1 state =
      store.tables.eval (row[state.1.val]?.getD 0) state.2 := by
  dsimp only
  rw [Tables.eval]
  have read := intern_child store depth row layers indices sound state.1.val
  change ((intern depth row).run store).2.tables.child depth
    ((intern depth row).run store).1 state.1.val = row[state.1.val]?.getD 0 at read
  rw [read]
  exact intern_eval_preserved store depth row layers indices closed depth _
    (children state.1) state.2

/-- A recursive call may grow the tables while preserving the bounds
and meaning of every reference available to its caller. -/
structure TablesGrow (old new : Tables) : Prop where
  bounds : ∀ n, old.maxRef n ≤ new.maxRef n
  children : ∀ layer id field, id ≤ old.maxRef (layer + 1) →
    new.child layer id field = old.child layer id field

theorem TablesGrow.refl (tables : Tables) : TablesGrow tables tables :=
  ⟨fun _ => Nat.le_refl _, fun _ _ _ _ => rfl⟩

theorem TablesGrow.trans {first middle last : Tables}
    (initial : TablesGrow first middle) (later : TablesGrow middle last) :
    TablesGrow first last := by
  refine ⟨fun n => Nat.le_trans (initial.bounds n) (later.bounds n), ?_⟩
  intro layer id field valid
  rw [later.children _ _ _ (Nat.le_trans valid (initial.bounds (layer + 1)))]
  exact initial.children _ _ _ valid

theorem TablesGrow.eval {old new : Tables} (growth : TablesGrow old new)
    (closed : old.Closed digitWidth) (n id : ℕ) (valid : id ≤ old.maxRef n)
    (state : Fields digitWidth n) : new.eval id state = old.eval id state :=
  Tables.eval_preserved old new closed
    (fun layer ref field h => growth.children layer ref field.val h) n id valid state

theorem intern_grows (store : Store) (depth : ℕ) (row : Row)
    (layers : depth < store.tables.size) (indices : depth < store.ids.size)
    (sound : store.IndexSound) :
    TablesGrow store.tables ((intern depth row).run store).2.tables :=
  ⟨(intern_ref_bounds store depth row layers indices sound).2,
    fun layer id field valid => intern_old_child store depth row layers indices layer id field valid⟩

/-- Each child accumulated so far is valid and implements its part
of the parent operation. -/
def RowMatches (tables : Tables) (depth : ℕ) (row : Row)
    (meaning : ℕ → Fields digitWidth depth → Bool) : Prop :=
  ∀ i (inRow : i < row.size),
    row[i] ≤ tables.maxRef depth ∧
      ∀ state, tables.eval row[i] state = meaning i state

theorem RowMatches.empty (tables : Tables) (depth : ℕ)
    (meaning : ℕ → Fields digitWidth depth → Bool) : RowMatches tables depth #[] meaning := by
  intro i inRow
  simp at inRow

theorem RowMatches.push {old new : Tables} {depth : ℕ} {row : Row}
    {meaning : ℕ → Fields digitWidth depth → Bool} (matched : RowMatches old depth row meaning)
    (growth : TablesGrow old new) (closed : old.Closed digitWidth)
    (id : ℕ) (valid : id ≤ new.maxRef depth)
    (correct : ∀ state, new.eval id state = meaning row.size state) :
    RowMatches new depth (row.push id) meaning := by
  intro i inRow
  by_cases earlier : i < row.size
  · obtain ⟨oldValid, oldCorrect⟩ := matched i earlier
    rw [Array.getElem_push_lt earlier]
    exact ⟨Nat.le_trans oldValid (growth.bounds depth),
      fun state => (growth.eval closed depth _ oldValid state).trans (oldCorrect state)⟩
  · have last : i = row.size := by
      have := inRow
      rw [Array.size_push] at this
      omega
    subst i
    simpa using And.intro valid correct

theorem RowMatches.intern_eval {store : Store} {depth : ℕ} {row : Row}
    {meaning : ℕ → Fields digitWidth depth → Bool} (matched : RowMatches store.tables depth row meaning)
    (complete : row.size = digitWidth depth)
    (layers : depth < store.tables.size) (indices : depth < store.ids.size)
    (sound : store.IndexSound) (closed : store.tables.Closed digitWidth)
    (state : Fields digitWidth (depth + 1)) :
    let result := (intern depth row).run store
    result.2.tables.eval result.1 state = meaning state.1.val state.2 := by
  have inside (i : Fin (digitWidth depth)) : i.val < row.size := complete.symm ▸ i.isLt
  have ref (i : Fin (digitWidth depth)) :
      row[i.val]?.getD 0 = row[i.val]'(inside i) := by
    simp [Array.getElem?_eq_getElem (inside i)]
  have valid (i : Fin (digitWidth depth)) : row[i.val]?.getD 0 ≤ store.tables.maxRef depth := by
    rw [ref i]
    exact (matched i.val (inside i)).1
  refine (Replay.intern_eval store depth row layers indices sound closed valid state).trans ?_
  rw [ref state.1]
  exact (matched state.1.val (inside state.1)).2 state.2

/-- Append the remaining children in ascending field order. -/
def buildRow (child : ℕ → StateM Store ℕ) : ℕ → Row → StateM Store Row
  | 0, row => pure row
  | remaining + 1, row => do
    let id ← child row.size
    buildRow child remaining (row.push id)

theorem buildRow_sound (child : ℕ → StateM Store ℕ) (depth width : ℕ)
    (meaning : ℕ → Fields digitWidth depth → Bool) (invariant : Store → Prop)
    (closed : ∀ store, invariant store → store.tables.Closed digitWidth)
    (step : ∀ store i, invariant store → i < width →
      let result := (child i).run store
      invariant result.2 ∧ TablesGrow store.tables result.2.tables ∧
        result.1 ≤ result.2.tables.maxRef depth ∧
        ∀ state, result.2.tables.eval result.1 state = meaning i state)
    (remaining : ℕ) (row : Row) (store : Store)
    (count : row.size + remaining = width)
    (matched : RowMatches store.tables depth row meaning)
    (initial : invariant store) :
    let result := (buildRow child remaining row).run store
    result.1.size = width ∧ invariant result.2 ∧
      TablesGrow store.tables result.2.tables ∧ RowMatches result.2.tables depth result.1 meaning := by
  induction remaining generalizing row store with
  | zero =>
    have size : row.size = width := by simpa using count
    exact ⟨size, initial, TablesGrow.refl _, matched⟩
  | succ remaining ih =>
    let next := (child row.size).run store
    have inside : row.size < width := by omega
    obtain ⟨validStore, grows, validChild, correct⟩ := step store row.size initial inside
    have validRow := matched.push grows (closed store initial) next.1 validChild correct
    have nextCount : (row.push next.1).size + remaining = width := by
      rw [Array.size_push]
      omega
    obtain ⟨size, validFinal, further, result⟩ :=
      ih (row.push next.1) next.2 nextCount validRow validStore
    exact ⟨size, validFinal, grows.trans further, result⟩

inductive SetOp
  | union | intersection | difference

def SetOp.shortcut (op : SetOp) (left right : ℕ) : Option ℕ :=
  match op with
  | .union => if left = 0 then some right else if right = 0 ∨ left = right then some left else none
  | .intersection =>
    if left = 0 ∨ right = 0 then some 0 else if left = right then some left else none
  | .difference => if left = 0 ∨ left = right then some 0 else if right = 0 then some left else none

def SetOp.eval : SetOp → Bool → Bool → Bool
  | .union => (· || ·)
  | .intersection => (· && ·)
  | .difference => fun left right => left && !right

/-- A shortcut is valid for any consistent interpretation of the IDs
in which zero denotes the empty set. -/
theorem SetOp.shortcut_sound (op : SetOp) (left right result : ℕ)
    (eval : ℕ → Bool) (empty : eval 0 = false)
    (shortcut : op.shortcut left right = some result) :
    eval result = op.eval (eval left) (eval right) := by
  cases op <;> simp only [SetOp.shortcut] at shortcut
  · split at shortcut
    · rename_i h
      simpa [h, empty, SetOp.eval] using congrArg eval (Option.some.inj shortcut).symm
    · split at shortcut
      · rename_i h
        rcases h with h | h <;>
          simpa [h, empty, SetOp.eval] using congrArg eval (Option.some.inj shortcut).symm
      · contradiction
  · split at shortcut
    · rename_i h
      rcases h with h | h <;>
        simpa [h, empty, SetOp.eval] using congrArg eval (Option.some.inj shortcut).symm
    · split at shortcut
      · rename_i h
        simpa [h, SetOp.eval] using congrArg eval (Option.some.inj shortcut).symm
      · contradiction
  · split at shortcut
    · rename_i h
      rcases h with h | h <;>
        simpa [h, empty, SetOp.eval] using congrArg eval (Option.some.inj shortcut).symm
    · split at shortcut
      · rename_i h
        simpa [h, empty, SetOp.eval] using congrArg eval (Option.some.inj shortcut).symm
      · contradiction

/-- At the terminal layer, the only references are empty and accept. -/
theorem SetOp.terminal_sound (op : SetOp) (left right : ℕ)
    (leftValid : left ≤ 1) (rightValid : right ≤ 1) :
    (((op.shortcut left right).getD 0) == 1) = op.eval (left == 1) (right == 1) := by
  have l : left = 0 ∨ left = 1 := by omega
  have r : right = 0 ∨ right = 1 := by omega
  rcases l with rfl | rfl <;> rcases r with rfl | rfl <;> cases op <;> decide

/-- A memo belongs to one operation. Its key stores the layer just
below the referenced diagrams and the operation's input IDs. -/
abbrev MemoSpec :=
  Tables → (depth : ℕ) → ℕ → ℕ → Fields digitWidth (depth + 1) → Bool

def Store.MemoSound (store : Store) (spec : MemoSpec) : Prop :=
  ∀ depth left right result, store.memo[(depth, left, right)]? = some result →
    left ≤ store.tables.maxRef (depth + 1) ∧
    right ≤ store.tables.maxRef (depth + 1) ∧
    result ≤ store.tables.maxRef (depth + 1) ∧
    ∀ state, store.tables.eval result state = spec store.tables depth left right state

def SetOp.memoSpec (op : SetOp) : MemoSpec := fun tables _ left right state =>
  op.eval (tables.eval left state) (tables.eval right state)

def pullMemoSpec (chosen : Fin 10) : MemoSpec := fun tables _ input _ state =>
  ((move (digitFieldMap chosen) state).map (tables.eval input)).getD false

def restrictedPullMemoSpec (chosen : Fin 10) : MemoSpec :=
  fun tables _ domain target state =>
    tables.eval domain state && ((move (digitFieldMap chosen) state).map
      (tables.eval target)).getD false

theorem Store.memo_empty (store : Store) (spec : MemoSpec) :
    ({ store with memo := {} } : Store).MemoSound spec := by
  intro depth left right result hit
  simp at hit

theorem Store.memo_insert (store : Store) (spec : MemoSpec) (depth left right result : ℕ)
    (sound : store.MemoSound spec)
    (l : left ≤ store.tables.maxRef (depth + 1))
    (r : right ≤ store.tables.maxRef (depth + 1))
    (out : result ≤ store.tables.maxRef (depth + 1))
    (meaning : ∀ state, store.tables.eval result state = spec store.tables depth left right state) :
    ({ store with memo := store.memo.insert (depth, left, right) result } : Store).MemoSound spec := by
  intro d a b value hit
  simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at hit
  by_cases same : (depth, left, right) = (d, a, b)
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.ext_iff.mp same |>.imp_right Prod.ext_iff.mp
    simp at hit
    subst value
    exact ⟨l, r, out, meaning⟩
  · rw [if_neg same] at hit
    exact sound d a b value hit

private theorem intern_memo_sound (store : Store) (spec : MemoSpec) (depth : ℕ) (row : Row)
    (layers : depth < store.tables.size) (indices : depth < store.ids.size)
    (sound : store.IndexSound) (closed : store.tables.Closed digitWidth)
    (memo : store.MemoSound spec)
    (stable : ∀ next : Tables,
      (∀ n id, id ≤ store.tables.maxRef n → ∀ state : Fields digitWidth n,
        next.eval id state = store.tables.eval id state) →
      ∀ d a b, a ≤ store.tables.maxRef (d + 1) → b ≤ store.tables.maxRef (d + 1) →
        ∀ state, spec next d a b state = spec store.tables d a b state) :
    ((intern depth row).run store).2.MemoSound spec := by
  intro d a b result hit
  rw [(intern_shape store depth row layers indices).2.2] at hit
  obtain ⟨l, r, out, meaning⟩ := memo d a b result hit
  have grows := (intern_ref_bounds store depth row layers indices sound).2 (d + 1)
  have oldEval := intern_eval_preserved store depth row layers indices closed
  refine ⟨Nat.le_trans l grows, Nat.le_trans r grows, Nat.le_trans out grows, fun state => ?_⟩
  rw [oldEval _ result out state, meaning, stable _ oldEval _ a b l r state]

theorem intern_combine_memo_sound (store : Store) (op : SetOp) (depth : ℕ) (row : Row)
    (layers : depth < store.tables.size) (indices : depth < store.ids.size)
    (sound : store.IndexSound) (closed : store.tables.Closed digitWidth)
    (memo : store.MemoSound op.memoSpec) :
    ((intern depth row).run store).2.MemoSound op.memoSpec := by
  apply intern_memo_sound store op.memoSpec depth row layers indices sound closed memo
  intro next agrees d a b l r state
  simp only [SetOp.memoSpec, agrees _ a l state, agrees _ b r state]

theorem intern_pull_memo_sound (store : Store) (chosen : Fin 10) (depth : ℕ) (row : Row)
    (layers : depth < store.tables.size) (indices : depth < store.ids.size)
    (sound : store.IndexSound) (closed : store.tables.Closed digitWidth)
    (memo : store.MemoSound (pullMemoSpec chosen)) :
    ((intern depth row).run store).2.MemoSound (pullMemoSpec chosen) := by
  apply intern_memo_sound store (pullMemoSpec chosen) depth row layers indices sound closed memo
  intro next agrees d a b l r state
  unfold pullMemoSpec
  cases move (digitFieldMap chosen) state with
  | none => rfl
  | some output => exact agrees _ a l output

theorem intern_restrictedPull_memo_sound (store : Store) (chosen : Fin 10)
    (depth : ℕ) (row : Row)
    (layers : depth < store.tables.size) (indices : depth < store.ids.size)
    (sound : store.IndexSound) (closed : store.tables.Closed digitWidth)
    (memo : store.MemoSound (restrictedPullMemoSpec chosen)) :
    ((intern depth row).run store).2.MemoSound (restrictedPullMemoSpec chosen) := by
  apply intern_memo_sound store (restrictedPullMemoSpec chosen) depth row layers indices sound closed memo
  intro next agrees d a b l r state
  unfold restrictedPullMemoSpec
  rw [agrees _ a l state]
  cases move (digitFieldMap chosen) state with
  | none => rfl
  | some output => rw [show (Option.map (next.eval b) (some output)).getD false =
      next.eval b output from rfl, agrees _ b r output]; rfl

/-- The structural invariants needed by one memoized replay operation. -/
structure Store.Ready (store : Store) (spec : MemoSpec) : Prop where
  layers : 10 ≤ store.tables.size
  indices : 10 ≤ store.ids.size
  indexSound : store.IndexSound
  closed : store.tables.Closed digitWidth
  memoSound : store.MemoSound spec

structure ResultSound (start : Store) (spec : MemoSpec) (depth : ℕ)
    (meaning : Fields digitWidth depth → Bool) (result : ℕ × Store) : Prop where
  ready : result.2.Ready spec
  growth : TablesGrow start.tables result.2.tables
  valid : result.1 ≤ result.2.tables.maxRef depth
  eval : ∀ state, result.2.tables.eval result.1 state = meaning state

def combineMeaning (op : SetOp) (tables : Tables) (depth left right : ℕ)
    (state : Fields digitWidth depth) : Bool :=
  op.eval (tables.eval left state) (tables.eval right state)

/-- The child loop for set operations uses the result at the preceding
depth and evaluates all child fields relative to the original tables. -/
theorem combine_buildRow_sound (op : SetOp) (store : Store) (depth left right : ℕ)
    (child : ℕ → ℕ → StateM Store ℕ)
    (ready : store.Ready op.memoSpec)
    (l : left ≤ store.tables.maxRef (depth + 1))
    (r : right ≤ store.tables.maxRef (depth + 1))
    (childSound : ∀ next a b, next.Ready op.memoSpec →
      a ≤ next.tables.maxRef depth → b ≤ next.tables.maxRef depth →
      ResultSound next op.memoSpec depth (combineMeaning op next.tables depth a b) ((child a b).run next)) :
    let action := buildRow (fun field => do
      let leftChild := (← get).tables.child depth left field
      let rightChild := (← get).tables.child depth right field
      child leftChild rightChild) (digitWidth depth) #[]
    let result := action.run store
    result.1.size = digitWidth depth ∧ result.2.Ready op.memoSpec ∧
      TablesGrow store.tables result.2.tables ∧
      RowMatches result.2.tables depth result.1
        (fun field => combineMeaning op store.tables depth
          (store.tables.child depth left field) (store.tables.child depth right field)) := by
  let meaning (field : ℕ) := combineMeaning op store.tables depth
    (store.tables.child depth left field) (store.tables.child depth right field)
  let invariant (next : Store) := next.Ready op.memoSpec ∧ TablesGrow store.tables next.tables
  have built := buildRow_sound (fun field => do
      let leftChild := (← get).tables.child depth left field
      let rightChild := (← get).tables.child depth right field
      child leftChild rightChild)
    depth (digitWidth depth) meaning invariant
    (fun next h => h.1.closed) ?_ (digitWidth depth) #[] store
    (by simp) (RowMatches.empty _ _ _) ⟨ready, TablesGrow.refl _⟩
  · exact ⟨built.1, built.2.1.1, built.2.2.1, built.2.2.2⟩
  · intro next field inv inside
    let a := store.tables.child depth left field
    let b := store.tables.child depth right field
    have aValid := ready.closed depth left ⟨field, inside⟩ l
    have bValid := ready.closed depth right ⟨field, inside⟩ r
    have aEqual := inv.2.children depth left field l
    have bEqual := inv.2.children depth right field r
    have result := childSound next a b inv.1
      (Nat.le_trans aValid (inv.2.bounds depth)) (Nat.le_trans bValid (inv.2.bounds depth))
    change let out := (child (next.tables.child depth left field)
      (next.tables.child depth right field)).run next
      invariant out.2 ∧ TablesGrow next.tables out.2.tables ∧
        out.1 ≤ out.2.tables.maxRef depth ∧
        ∀ state, out.2.tables.eval out.1 state = meaning field state
    dsimp only
    rw [aEqual, bEqual]
    refine ⟨⟨result.ready, inv.2.trans result.growth⟩, result.growth, result.valid, fun state => ?_⟩
    exact (result.eval state).trans (by
      simp only [combineMeaning, meaning, a, b, inv.2.eval ready.closed depth a aValid state,
        inv.2.eval ready.closed depth b bValid state])

def combine (op : SetOp) : (depth left right : ℕ) → StateM Store ℕ
  | 0, left, right => pure ((op.shortcut left right).getD 0)
  | depth + 1, left, right => fun store =>
    if let some result := op.shortcut left right then (result, store)
    else
      let key := (depth, left, right)
      match store.memo[key]? with
      | some result => (result, store)
      | none => (do
        let row ← buildRow (fun field => do
          let leftChild := (← get).tables.child depth left field
          let rightChild := (← get).tables.child depth right field
          combine op depth leftChild rightChild) (digitWidth depth) #[]
        let id ← intern depth row
        modify fun next => { next with memo := next.memo.insert key id }
        return id : StateM Store ℕ).run store

theorem SetOp.shortcut_bound (op : SetOp) (a b id bound : ℕ)
    (left : a ≤ bound) (right : b ≤ bound)
    (hit : op.shortcut a b = some id) : id ≤ bound := by
  cases op <;> simp only [SetOp.shortcut] at hit
  all_goals
    split at hit
    · simp_all <;> omega
    · split at hit <;> simp_all

theorem combine_sound (op : SetOp) (n left right : ℕ) (store : Store)
    (depthBound : n ≤ 10) (ready : store.Ready op.memoSpec)
    (l : left ≤ store.tables.maxRef n) (r : right ≤ store.tables.maxRef n) :
    ResultSound store op.memoSpec n (combineMeaning op store.tables n left right)
      ((combine op n left right).run store) := by
  induction n generalizing store left right with
  | zero =>
    have valid : (op.shortcut left right).getD 0 ≤ 1 := by
      cases h : op.shortcut left right with
      | none => decide
      | some id => exact op.shortcut_bound left right id 1 l r h
    exact ⟨ready, TablesGrow.refl _, valid, fun _ => op.terminal_sound left right l r⟩
  | succ depth ih =>
    cases shortcut : op.shortcut left right with
    | some id =>
      have sound : ResultSound store op.memoSpec (depth + 1)
          (combineMeaning op store.tables (depth + 1) left right) (id, store) :=
        ⟨ready, TablesGrow.refl _, op.shortcut_bound left right id _ l r shortcut, fun state =>
          op.shortcut_sound left right id (fun ref => store.tables.eval ref state)
            (Tables.eval_zero store.tables _ state) shortcut⟩
      rw [combine, shortcut]
      exact sound
    | none =>
      cases hit : store.memo[(depth, left, right)]? with
      | some id =>
        obtain ⟨_, _, valid, meaning⟩ := ready.memoSound depth left right id hit
        have sound : ResultSound store op.memoSpec (depth + 1)
            (combineMeaning op store.tables (depth + 1) left right) (id, store) :=
          ⟨ready, TablesGrow.refl _, valid, meaning⟩
        simp only [combine, StateT.run, shortcut, hit]
        exact sound
      | none =>
        have loop := combine_buildRow_sound op store depth left right (combine op depth)
          ready l r (fun next a b h av bv => ih a b next (by omega) h av bv)
        let built := (buildRow (fun field => do
            let a := (← get).tables.child depth left field
            let b := (← get).tables.child depth right field
            combine op depth a b) (digitWidth depth) #[]).run store
        obtain ⟨size, builtReady, growth, matched⟩ := loop
        have layers : depth < built.2.tables.size := Nat.lt_of_lt_of_le depthBound builtReady.layers
        have indices : depth < built.2.ids.size := Nat.lt_of_lt_of_le depthBound builtReady.indices
        let result := (intern depth built.1).run built.2
        have shape := intern_shape built.2 depth built.1 layers indices
        have index := intern_index_sound built.2 depth built.1 layers indices builtReady.indexSound
        have validChild (i : Fin (digitWidth depth)) :
            built.1[i.val]?.getD 0 ≤ built.2.tables.maxRef depth := by
          have inside : i.val < built.1.size := size.symm ▸ i.isLt
          rw [Array.getElem?_eq_getElem inside]
          exact (matched i.val inside).1
        have closed := intern_closed built.2 depth built.1 layers indices builtReady.indexSound
          builtReady.closed validChild
        have memo := intern_combine_memo_sound built.2 op depth built.1 layers indices
          builtReady.indexSound builtReady.closed builtReady.memoSound
        have grows := growth.trans (intern_grows built.2 depth built.1 layers indices builtReady.indexSound)
        have valid : result.1 ≤ result.2.tables.maxRef (depth + 1) :=
          (intern_ref_bounds built.2 depth built.1 layers indices builtReady.indexSound).1
        have correct (state : Fields digitWidth (depth + 1)) :
            result.2.tables.eval result.1 state =
              combineMeaning op store.tables (depth + 1) left right state := by
          exact matched.intern_eval size layers indices builtReady.indexSound builtReady.closed state
        have updated := Store.memo_insert result.2 op.memoSpec depth left right result.1 memo
          (Nat.le_trans l (grows.bounds _)) (Nat.le_trans r (grows.bounds _)) valid (fun state => by
            exact (correct state).trans (by
              unfold combineMeaning SetOp.memoSpec
              rw [grows.eval ready.closed _ left l state, grows.eval ready.closed _ right r state]))
        have finish : ResultSound store op.memoSpec (depth + 1)
            (combineMeaning op store.tables (depth + 1) left right)
            (result.1, { result.2 with memo := result.2.memo.insert (depth, left, right) result.1 }) :=
          ⟨⟨shape.1.symm ▸ builtReady.layers, shape.2.1.symm ▸ builtReady.indices,
            index, closed, updated⟩, grows, valid, correct⟩
        simp only [combine, StateT.run, shortcut, hit]
        exact finish

def apply (op : SetOp) (left right : ℕ) : StateM Store ℕ := do
  modify fun store => { store with memo := {} }
  combine op 10 left right

theorem apply_sound (op : SetOp) (left right : ℕ) (store : Store)
    (layers : 10 ≤ store.tables.size) (indices : 10 ≤ store.ids.size)
    (index : store.IndexSound) (closed : store.tables.Closed digitWidth)
    (l : left ≤ store.tables.maxRef 10) (r : right ≤ store.tables.maxRef 10) :
    ResultSound store op.memoSpec 10 (combineMeaning op store.tables 10 left right)
      ((apply op left right).run store) := by
  let cleared : Store := { store with memo := {} }
  have sound := combine_sound op 10 left right cleared (Nat.le_refl _)
    ⟨layers, indices, index, closed, Store.memo_empty store op.memoSpec⟩ l r
  exact ⟨sound.ready, sound.growth, sound.valid, sound.eval⟩

def pullMeaning (chosen : Fin 10) (tables : Tables) (depth input : ℕ)
    (state : Fields digitWidth depth) : Bool :=
  ((move (digitFieldMap chosen) state).map (tables.eval input)).getD false

def pullChild (chosen : Fin 10) (depth input : ℕ)
    (recurse : ℕ → StateM Store ℕ) (field : ℕ) : StateM Store ℕ := do
  if inside : field < digitWidth depth then
    match digitFieldMap chosen depth ⟨field, inside⟩ with
    | none => pure 0
    | some output => recurse ((← get).tables.child depth input output.val)
  else pure 0

def pullChildMeaning (chosen : Fin 10) (tables : Tables) (depth input field : ℕ)
    (state : Fields digitWidth depth) : Bool :=
  if inside : field < digitWidth depth then
    match digitFieldMap chosen depth ⟨field, inside⟩ with
    | none => false
    | some output => pullMeaning chosen tables depth (tables.child depth input output.val) state
  else false

theorem pullChildMeaning_parent (chosen : Fin 10) (tables : Tables)
    (depth input : ℕ) (field : Fin (digitWidth depth)) (tail : Fields digitWidth depth) :
    pullChildMeaning chosen tables depth input field.val tail =
      pullMeaning chosen tables (depth + 1) input (field, tail) := by
  simp only [pullChildMeaning, field.isLt, dif_pos, pullMeaning, move]
  cases digitFieldMap chosen depth field with
  | none => rfl
  | some output => cases move (digitFieldMap chosen) tail <;> rfl

theorem pull_buildRow_sound (chosen : Fin 10) (store : Store) (depth input : ℕ)
    (recurse : ℕ → StateM Store ℕ) (ready : store.Ready (pullMemoSpec chosen))
    (valid : input ≤ store.tables.maxRef (depth + 1))
    (recurseSound : ∀ next id, next.Ready (pullMemoSpec chosen) → id ≤ next.tables.maxRef depth →
      ResultSound next (pullMemoSpec chosen) depth (pullMeaning chosen next.tables depth id)
        ((recurse id).run next)) :
    let result := (buildRow (pullChild chosen depth input recurse) (digitWidth depth) #[]).run store
    result.1.size = digitWidth depth ∧ result.2.Ready (pullMemoSpec chosen) ∧
      TablesGrow store.tables result.2.tables ∧
      RowMatches result.2.tables depth result.1 (pullChildMeaning chosen store.tables depth input) := by
  let invariant (next : Store) := next.Ready (pullMemoSpec chosen) ∧ TablesGrow store.tables next.tables
  have built := buildRow_sound (pullChild chosen depth input recurse)
    depth (digitWidth depth) (pullChildMeaning chosen store.tables depth input) invariant
    (fun next h => h.1.closed) ?_ (digitWidth depth) #[] store
    (by simp) (RowMatches.empty _ _ _) ⟨ready, TablesGrow.refl _⟩
  · exact ⟨built.1, built.2.1.1, built.2.2.1, built.2.2.2⟩
  · intro next field inv inside
    simp only [pullChild, pullChildMeaning, dif_pos inside]
    cases transition : digitFieldMap chosen depth ⟨field, inside⟩ with
    | none =>
      exact ⟨inv, TablesGrow.refl _, Nat.zero_le _, fun state => Tables.eval_zero _ _ state⟩
    | some output =>
      let id := store.tables.child depth input output.val
      have oldValid : id ≤ store.tables.maxRef depth := ready.closed depth input output valid
      have agrees := inv.2.children depth input output.val valid
      have result := recurseSound next id inv.1 (Nat.le_trans oldValid (inv.2.bounds depth))
      change let out := (recurse (next.tables.child depth input output.val)).run next
        invariant out.2 ∧ TablesGrow next.tables out.2.tables ∧
          out.1 ≤ out.2.tables.maxRef depth ∧
          ∀ state, out.2.tables.eval out.1 state = pullMeaning chosen store.tables depth id state
      dsimp only
      rw [agrees]
      refine ⟨⟨result.ready, inv.2.trans result.growth⟩, result.growth, result.valid, fun state => ?_⟩
      refine (result.eval state).trans ?_
      unfold pullMeaning
      cases move (digitFieldMap chosen) state with
      | none => rfl
      | some target => exact inv.2.eval ready.closed depth id oldValid target

def pull (chosen : Fin 10) : (depth id : ℕ) → StateM Store ℕ
  | 0, id => pure id
  | depth + 1, id => fun store =>
    if id = 0 then (0, store)
    else
      let key := (depth, id, 0)
      match store.memo[key]? with
      | some result => (result, store)
      | none => (do
        let row ← buildRow (pullChild chosen depth id (pull chosen depth)) (digitWidth depth) #[]
        let result ← intern depth row
        modify fun next => { next with memo := next.memo.insert key result }
        return result : StateM Store ℕ).run store

def restrictedPullMeaning (chosen : Fin 10) (tables : Tables) (depth domain target : ℕ)
    (state : Fields digitWidth depth) : Bool :=
  tables.eval domain state && pullMeaning chosen tables depth target state

def restrictedPullChild (chosen : Fin 10) (depth domain target : ℕ)
    (recurse : ℕ → ℕ → StateM Store ℕ) (field : ℕ) : StateM Store ℕ := do
  if inside : field < digitWidth depth then
    match digitFieldMap chosen depth ⟨field, inside⟩ with
    | none => return 0
    | some next =>
      let tables := (← get).tables
      recurse (tables.child depth domain field) (tables.child depth target next.val)
  else return 0

def restrictedPullChildMeaning (chosen : Fin 10) (tables : Tables)
    (depth domain target field : ℕ) (tail : Fields digitWidth depth) : Bool :=
  if inside : field < digitWidth depth then
    match digitFieldMap chosen depth ⟨field, inside⟩ with
    | none => false
    | some next => restrictedPullMeaning chosen tables depth (tables.child depth domain field)
        (tables.child depth target next.val) tail
  else false

theorem restrictedPullChildMeaning_eval (chosen : Fin 10) (tables : Tables)
    (depth domain target : ℕ) (field : Fin (digitWidth depth)) (tail : Fields digitWidth depth) :
    restrictedPullChildMeaning chosen tables depth domain target field.val tail =
      restrictedPullMeaning chosen tables (depth + 1) domain target (field, tail) := by
  simp only [restrictedPullChildMeaning, field.isLt, dif_pos, restrictedPullMeaning, Tables.eval,
    pullMeaning, move]
  cases digitFieldMap chosen depth field with
  | none => simp
  | some next => cases move (digitFieldMap chosen) tail <;> rfl

theorem restrictedPull_buildRow_sound (chosen : Fin 10) (store : Store)
    (depth domain target : ℕ) (recurse : ℕ → ℕ → StateM Store ℕ)
    (ready : store.Ready (restrictedPullMemoSpec chosen))
    (domainValid : domain ≤ store.tables.maxRef (depth + 1))
    (targetValid : target ≤ store.tables.maxRef (depth + 1))
    (recurseSound : ∀ next a b, next.Ready (restrictedPullMemoSpec chosen) →
      a ≤ next.tables.maxRef depth → b ≤ next.tables.maxRef depth →
      ResultSound next (restrictedPullMemoSpec chosen) depth
        (restrictedPullMeaning chosen next.tables depth a b) ((recurse a b).run next)) :
    let result := (buildRow (restrictedPullChild chosen depth domain target recurse)
      (digitWidth depth) #[]).run store
    result.1.size = digitWidth depth ∧ result.2.Ready (restrictedPullMemoSpec chosen) ∧
      TablesGrow store.tables result.2.tables ∧
      RowMatches result.2.tables depth result.1
        (restrictedPullChildMeaning chosen store.tables depth domain target) := by
  let invariant (next : Store) :=
    next.Ready (restrictedPullMemoSpec chosen) ∧ TablesGrow store.tables next.tables
  have built := buildRow_sound (restrictedPullChild chosen depth domain target recurse)
    depth (digitWidth depth) (restrictedPullChildMeaning chosen store.tables depth domain target)
    invariant (fun next h => h.1.closed) ?_ (digitWidth depth) #[] store
    (by simp) (RowMatches.empty _ _ _) ⟨ready, TablesGrow.refl _⟩
  · exact ⟨built.1, built.2.1.1, built.2.2.1, built.2.2.2⟩
  · intro next field inv inside
    simp only [restrictedPullChild, restrictedPullChildMeaning, dif_pos inside]
    cases transition : digitFieldMap chosen depth ⟨field, inside⟩ with
    | none =>
      exact ⟨inv, TablesGrow.refl _, Nat.zero_le _, fun state => Tables.eval_zero _ _ state⟩
    | some output =>
      let a := store.tables.child depth domain field
      let b := store.tables.child depth target output.val
      have ha := ready.closed depth domain ⟨field, inside⟩ domainValid
      have hb := ready.closed depth target output targetValid
      have result := recurseSound next a b inv.1 (Nat.le_trans ha (inv.2.bounds _))
        (Nat.le_trans hb (inv.2.bounds _))
      change let out := (recurse (next.tables.child depth domain field)
        (next.tables.child depth target output.val)).run next
        invariant out.2 ∧ TablesGrow next.tables out.2.tables ∧
          out.1 ≤ out.2.tables.maxRef depth ∧
          ∀ state, out.2.tables.eval out.1 state =
            restrictedPullMeaning chosen store.tables depth a b state
      dsimp only
      rw [inv.2.children depth domain field domainValid,
        inv.2.children depth target output.val targetValid]
      refine ⟨⟨result.ready, inv.2.trans result.growth⟩, result.growth, result.valid, fun state => ?_⟩
      refine (result.eval state).trans ?_
      unfold restrictedPullMeaning pullMeaning
      rw [inv.2.eval ready.closed depth a ha state]
      cases move (digitFieldMap chosen) state with
      | none => rfl
      | some dest =>
        exact congrArg (fun accepted => store.tables.eval a state && accepted)
          (inv.2.eval ready.closed depth b hb dest)

/-- Compute the part of one digit's preimage that lies in the source domain.
The memo belongs to this digit alone; clear it before the first call. -/
def pullRestricted (chosen : Fin 10) : (depth domain target : ℕ) → StateM Store ℕ
  | 0, domain, target => pure (if domain == 1 && target == 1 then 1 else 0)
  | depth + 1, domain, target => fun store =>
    if domain == 0 || target == 0 then (0, store)
    else
      let key := (depth, domain, target)
      match store.memo[key]? with
      | some result => (result, store)
      | none => (do
        let row ← buildRow (restrictedPullChild chosen depth domain target
          (pullRestricted chosen depth)) (digitWidth depth) #[]
        let result ← intern depth row
        modify fun next => { next with memo := next.memo.insert key result }
        return result : StateM Store ℕ).run store

def preRestrictedList (domain target : ℕ) : List (Fin 10) → ℕ → StateM Store ℕ
  | [], result => pure result
  | chosen :: rest, result => do
    modify fun store => { store with memo := {} }
    let choice ← pullRestricted chosen 10 domain target
    let union ← apply .union result choice
    preRestrictedList domain target rest union

def preRestricted (domain target : ℕ) : StateM Store ℕ :=
  preRestrictedList domain target (List.finRange 10) 0

theorem pullRestricted_sound (chosen : Fin 10) (n domain target : ℕ) (store : Store)
    (depthBound : n ≤ 10) (ready : store.Ready (restrictedPullMemoSpec chosen))
    (domainValid : domain ≤ store.tables.maxRef n) (targetValid : target ≤ store.tables.maxRef n) :
    ResultSound store (restrictedPullMemoSpec chosen) n
      (restrictedPullMeaning chosen store.tables n domain target)
      ((pullRestricted chosen n domain target).run store) := by
  induction n generalizing store domain target with
  | zero =>
    have a : domain = 0 ∨ domain = 1 := by simp [Tables.maxRef] at domainValid; omega
    have b : target = 0 ∨ target = 1 := by simp [Tables.maxRef] at targetValid; omega
    rcases a with rfl | rfl <;> rcases b with rfl | rfl <;>
      exact ⟨ready, TablesGrow.refl _, by first | exact Nat.zero_le _ | exact Nat.le_refl _, fun _ => rfl⟩
  | succ depth ih =>
    by_cases zero : (domain == 0 || target == 0) = true
    · simp only [pullRestricted, StateT.run, if_pos zero]
      refine ⟨ready, TablesGrow.refl _, Nat.zero_le _, fun state => ?_⟩
      rw [Tables.eval_zero]
      simp only [Bool.or_eq_true, beq_iff_eq] at zero
      unfold restrictedPullMeaning pullMeaning
      rcases zero with h | h
      · simp [h, Tables.eval_zero]
      · rw [h]
        cases move (digitFieldMap chosen) state with
        | none => exact (Bool.and_false _).symm
        | some dest => simp [Option.map, Option.getD, Tables.eval_zero]
    · cases hit : store.memo[(depth, domain, target)]? with
      | some id =>
        obtain ⟨_, _, inBounds, meaning⟩ := ready.memoSound depth domain target id hit
        simp only [pullRestricted, StateT.run, if_neg zero, hit]
        exact ⟨ready, TablesGrow.refl _, inBounds, meaning⟩
      | none =>
        have loop := restrictedPull_buildRow_sound chosen store depth domain target
          (pullRestricted chosen depth) ready domainValid targetValid
          (fun next a b h av bv => ih a b next (by omega) h av bv)
        let built := (buildRow (restrictedPullChild chosen depth domain target (pullRestricted chosen depth))
          (digitWidth depth) #[]).run store
        obtain ⟨size, builtReady, growth, matched⟩ := loop
        have layers : depth < built.2.tables.size := Nat.lt_of_lt_of_le depthBound builtReady.layers
        have indices : depth < built.2.ids.size := Nat.lt_of_lt_of_le depthBound builtReady.indices
        let result := (intern depth built.1).run built.2
        have shape := intern_shape built.2 depth built.1 layers indices
        have index := intern_index_sound built.2 depth built.1 layers indices builtReady.indexSound
        have validChild (i : Fin (digitWidth depth)) :
            built.1[i.val]?.getD 0 ≤ built.2.tables.maxRef depth := by
          have inside : i.val < built.1.size := size.symm ▸ i.isLt
          rw [Array.getElem?_eq_getElem inside]
          exact (matched i.val inside).1
        have closed := intern_closed built.2 depth built.1 layers indices builtReady.indexSound
          builtReady.closed validChild
        have memo := intern_restrictedPull_memo_sound built.2 chosen depth built.1 layers indices
          builtReady.indexSound builtReady.closed builtReady.memoSound
        have grows := growth.trans (intern_grows built.2 depth built.1 layers indices builtReady.indexSound)
        have inBounds : result.1 ≤ result.2.tables.maxRef (depth + 1) :=
          (intern_ref_bounds built.2 depth built.1 layers indices builtReady.indexSound).1
        have correct (state : Fields digitWidth (depth + 1)) :
            result.2.tables.eval result.1 state =
              restrictedPullMeaning chosen store.tables (depth + 1) domain target state :=
          (matched.intern_eval size layers indices builtReady.indexSound builtReady.closed state).trans
            (restrictedPullChildMeaning_eval chosen store.tables depth domain target state.1 state.2)
        have updated := Store.memo_insert result.2 (restrictedPullMemoSpec chosen)
          depth domain target result.1 memo (Nat.le_trans domainValid (grows.bounds _))
          (Nat.le_trans targetValid (grows.bounds _)) inBounds (fun state => by
            refine (correct state).trans ?_
            unfold restrictedPullMeaning pullMeaning restrictedPullMemoSpec
            rw [grows.eval ready.closed _ domain domainValid state]
            cases move (digitFieldMap chosen) state with
            | none => rfl
            | some dest =>
              exact congrArg (fun accepted => store.tables.eval domain state && accepted)
                (grows.eval ready.closed _ target targetValid dest).symm)
        have finish : ResultSound store (restrictedPullMemoSpec chosen) (depth + 1)
            (restrictedPullMeaning chosen store.tables (depth + 1) domain target)
            (result.1, { result.2 with memo := result.2.memo.insert (depth, domain, target) result.1 }) :=
          ⟨⟨shape.1.symm ▸ builtReady.layers, shape.2.1.symm ▸ builtReady.indices,
            index, closed, updated⟩, grows, inBounds, correct⟩
        simp only [pullRestricted, StateT.run, if_neg zero, hit]
        exact finish

theorem pull_sound (chosen : Fin 10) (n input : ℕ) (store : Store)
    (depthBound : n ≤ 10) (ready : store.Ready (pullMemoSpec chosen))
    (valid : input ≤ store.tables.maxRef n) :
    ResultSound store (pullMemoSpec chosen) n (pullMeaning chosen store.tables n input)
      ((pull chosen n input).run store) := by
  induction n generalizing store input with
  | zero =>
    exact ⟨ready, TablesGrow.refl _, valid, fun _ => rfl⟩
  | succ depth ih =>
    by_cases zero : input = 0
    · subst input
      simp only [pull, StateT.run, if_true]
      refine ⟨ready, TablesGrow.refl _, Nat.zero_le _, fun state => ?_⟩
      unfold pullMeaning
      rw [Tables.eval_zero]
      cases move (digitFieldMap chosen) state with
      | none => rfl
      | some target => exact (Tables.eval_zero _ _ target).symm
    · cases hit : store.memo[(depth, input, 0)]? with
      | some id =>
        obtain ⟨_, _, inBounds, meaning⟩ := ready.memoSound depth input 0 id hit
        simp only [pull, StateT.run, if_neg zero, hit]
        exact ⟨ready, TablesGrow.refl _, inBounds, meaning⟩
      | none =>
        have loop := pull_buildRow_sound chosen store depth input (pull chosen depth)
          ready valid (fun next id h bound => ih id next (by omega) h bound)
        let built := (buildRow (pullChild chosen depth input (pull chosen depth))
          (digitWidth depth) #[]).run store
        obtain ⟨size, builtReady, growth, matched⟩ := loop
        have layers : depth < built.2.tables.size := Nat.lt_of_lt_of_le depthBound builtReady.layers
        have indices : depth < built.2.ids.size := Nat.lt_of_lt_of_le depthBound builtReady.indices
        let result := (intern depth built.1).run built.2
        have shape := intern_shape built.2 depth built.1 layers indices
        have index := intern_index_sound built.2 depth built.1 layers indices builtReady.indexSound
        have validChild (i : Fin (digitWidth depth)) :
            built.1[i.val]?.getD 0 ≤ built.2.tables.maxRef depth := by
          have inside : i.val < built.1.size := size.symm ▸ i.isLt
          rw [Array.getElem?_eq_getElem inside]
          exact (matched i.val inside).1
        have closed := intern_closed built.2 depth built.1 layers indices builtReady.indexSound
          builtReady.closed validChild
        have memo := intern_pull_memo_sound built.2 chosen depth built.1 layers indices
          builtReady.indexSound builtReady.closed builtReady.memoSound
        have grows := growth.trans (intern_grows built.2 depth built.1 layers indices builtReady.indexSound)
        have inBounds : result.1 ≤ result.2.tables.maxRef (depth + 1) :=
          (intern_ref_bounds built.2 depth built.1 layers indices builtReady.indexSound).1
        have correct (state : Fields digitWidth (depth + 1)) :
            result.2.tables.eval result.1 state =
              pullMeaning chosen store.tables (depth + 1) input state :=
          (matched.intern_eval size layers indices builtReady.indexSound builtReady.closed state).trans
            (pullChildMeaning_parent chosen store.tables depth input state.1 state.2)
        have updated := Store.memo_insert result.2 (pullMemoSpec chosen) depth input 0 result.1 memo
          (Nat.le_trans valid (grows.bounds _)) (Nat.zero_le _) inBounds (fun state => by
            refine (correct state).trans ?_
            unfold pullMeaning pullMemoSpec
            cases move (digitFieldMap chosen) state with
            | none => rfl
            | some target => exact (grows.eval ready.closed _ input valid target).symm)
        have finish : ResultSound store (pullMemoSpec chosen) (depth + 1)
            (pullMeaning chosen store.tables (depth + 1) input)
            (result.1, { result.2 with memo := result.2.memo.insert (depth, input, 0) result.1 }) :=
          ⟨⟨shape.1.symm ▸ builtReady.layers, shape.2.1.symm ▸ builtReady.indices,
            index, closed, updated⟩, grows, inBounds, correct⟩
        simp only [pull, StateT.run, if_neg zero, hit]
        exact finish

attribute [local irreducible] pull apply
def preList (target : ℕ) : List (Fin 10) → ℕ → StateM Store ℕ
  | [], result => pure result
  | chosen :: rest, result => do
    modify fun store => { store with memo := {} }
    let choice ← pull chosen 10 target
    let union ← apply .union result choice
    preList target rest union

def pre (target : ℕ) : StateM Store ℕ :=
  fun store => (preList target (List.finRange 10) 0).run { store with memo := {} }

theorem TablesGrow.pullMeaning {old new : Tables} (growth : TablesGrow old new)
    (closed : old.Closed digitWidth) (n target : ℕ) (valid : target ≤ old.maxRef n)
    (chosen : Fin 10) (state : Fields digitWidth n) :
    Replay.pullMeaning chosen new n target state = Replay.pullMeaning chosen old n target state := by
  unfold Replay.pullMeaning
  cases move (digitFieldMap chosen) state with
  | none => rfl
  | some dest => exact growth.eval closed _ target valid dest

theorem preList_sound (target : ℕ) (digits : List (Fin 10)) (initial : ℕ) (store : Store)
    (ready : store.Ready SetOp.union.memoSpec)
    (targetValid : target ≤ store.tables.maxRef 10)
    (initialValid : initial ≤ store.tables.maxRef 10) :
    ResultSound store SetOp.union.memoSpec 10
      (fun state => store.tables.eval initial state ||
        digits.any (fun chosen => pullMeaning chosen store.tables 10 target state))
      ((preList target digits initial).run store) := by
  induction digits generalizing store initial with
  | nil =>
    exact ⟨ready, TablesGrow.refl _, initialValid, fun state => (Bool.or_false _).symm⟩
  | cons chosen rest ih =>
    let cleared : Store := { store with memo := {} }
    let single := (pull chosen 10 target).run cleared
    have singleSound := pull_sound chosen 10 target cleared (Nat.le_refl _)
      ⟨ready.layers, ready.indices, ready.indexSound, ready.closed,
        Store.memo_empty store (pullMemoSpec chosen)⟩ targetValid
    let united := (apply .union initial single.1).run single.2
    have initialInSingle := Nat.le_trans initialValid (singleSound.growth.bounds 10)
    have unionSound := apply_sound .union initial single.1 single.2 singleSound.ready.layers
      singleSound.ready.indices singleSound.ready.indexSound singleSound.ready.closed
      initialInSingle singleSound.valid
    have growth : TablesGrow store.tables united.2.tables := singleSound.growth.trans unionSound.growth
    have final := ih united.1 united.2 unionSound.ready
      (Nat.le_trans targetValid (growth.bounds 10)) unionSound.valid
    refine ⟨final.ready, growth.trans final.growth, final.valid, fun state => ?_⟩
    refine (final.eval state).trans ?_
    have unionEval : united.2.tables.eval united.1 state =
        (store.tables.eval initial state || pullMeaning chosen store.tables 10 target state) := by
      refine (unionSound.eval state).trans ?_
      unfold combineMeaning SetOp.eval
      rw [singleSound.growth.eval ready.closed _ initial initialValid state, singleSound.eval state]
    have preserved (digit : Fin 10) :=
      growth.pullMeaning ready.closed 10 target targetValid digit state
    exact (congrArg (fun x => x || rest.any (fun digit =>
      pullMeaning digit united.2.tables 10 target state)) unionEval).trans
      ((congrArg (fun x => (store.tables.eval initial state ||
        pullMeaning chosen store.tables 10 target state) || x)
        (List.any_congr rfl preserved)).trans (Bool.or_assoc _ _ _))

attribute [local irreducible] preList
theorem pre_sound (target : ℕ) (store : Store)
    (layers : 10 ≤ store.tables.size) (indices : 10 ≤ store.ids.size)
    (index : store.IndexSound) (closed : store.tables.Closed digitWidth)
    (valid : target ≤ store.tables.maxRef 10) :
    ResultSound store SetOp.union.memoSpec 10
      (fun state => (List.finRange 10).any
        (fun chosen => pullMeaning chosen store.tables 10 target state))
      ((pre target).run store) := by
  let cleared : Store := { store with memo := {} }
  have emptyMemo := Store.memo_empty store SetOp.union.memoSpec
  have sound := preList_sound target (List.finRange 10) 0 cleared
    ⟨layers, indices, index, closed, emptyMemo⟩ valid (Nat.zero_le _)
  exact ⟨sound.ready, sound.growth, sound.valid, fun state => by
    exact (sound.eval state).trans
      (congrArg (fun x => x || (List.finRange 10).any
        (fun chosen => pullMeaning chosen store.tables 10 target state))
        (Tables.eval_zero cleared.tables 10 state))⟩

def seedRow (reset : Bool) (depth id : ℕ) : Row :=
  Array.ofFn fun field : Fin (digitWidth depth) =>
    if !reset || field.val == (if depth = 0 then 1 else 0) then id else 0

def seed (reset : Bool) : ℕ → StateM Store ℕ
  | 0 => pure 1
  | depth + 1 => do
    let id ← seed reset depth
    intern depth (seedRow reset depth id)

def seedMeaning (reset : Bool) : (n : ℕ) → Fields digitWidth n → Bool
  | 0, _ => true
  | depth + 1, state =>
    (!reset || state.1.val == (if depth = 0 then 1 else 0)) &&
      seedMeaning reset depth state.2

theorem seedMeaning_all (n : ℕ) (state : Fields digitWidth n) :
    seedMeaning false n state = true := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [seedMeaning] using ih state.2

/-- The universe reference is the extra row at each positive depth. -/
def universeRef (tables : Tables) : ℕ → ℕ
  | 0 => 1
  | depth + 1 => tables.maxRef (depth + 1) + 1

/-- Preallocate the universe diagram directly, leaving old reference numbers fixed. -/
def appendUniverse (tables : Tables) : Tables :=
  Array.ofFn fun i : Fin tables.size =>
    tables[i].push (seedRow false i.val (universeRef tables i.val))

private theorem appendUniverse_layer (tables : Tables) (depth : ℕ)
    (inside : depth < tables.size) :
    (appendUniverse tables)[depth]? =
      some (tables[depth].push (seedRow false depth (universeRef tables depth))) := by
  simp [appendUniverse, inside]

theorem appendUniverse_child (tables : Tables) (depth : ℕ)
    (inside : depth < tables.size) (head : Fin (digitWidth depth)) :
    (appendUniverse tables).child depth (universeRef tables (depth + 1)) head.val =
      universeRef tables depth := by
  have reference : universeRef tables (depth + 1) = tables[depth].size + 1 := by
    simp [universeRef, Tables.maxRef, Array.getElem?_eq_getElem inside]
  rw [reference]
  simp [Tables.child, appendUniverse_layer tables depth inside, seedRow]

theorem appendUniverse_eval (tables : Tables) (n : ℕ) (fits : n ≤ tables.size)
    (state : Fields digitWidth n) :
    (appendUniverse tables).eval (universeRef tables n) state = true := by
  induction n with
  | zero => rfl
  | succ depth ih =>
    obtain ⟨head, tail⟩ := state
    change (appendUniverse tables).eval
      ((appendUniverse tables).child depth (universeRef tables (depth + 1)) head.val) tail = true
    rw [appendUniverse_child tables depth (by omega) head]
    exact ih (by omega) tail

theorem appendUniverse_maxRef (tables : Tables) (n : ℕ) (fits : n ≤ tables.size) :
    (appendUniverse tables).maxRef n = universeRef tables n := by
  cases n with
  | zero => rfl
  | succ depth =>
    have inside : depth < tables.size := by omega
    simp [Tables.maxRef, universeRef, Array.getElem?_eq_getElem inside,
      appendUniverse_layer tables depth inside]

theorem appendUniverse_grow (tables : Tables) : TablesGrow tables (appendUniverse tables) := by
  constructor
  · intro n
    cases n with
    | zero => exact Nat.le_refl _
    | succ depth =>
      by_cases inside : depth < tables.size
      · simp [Tables.maxRef, Array.getElem?_eq_getElem inside,
          appendUniverse_layer tables depth inside]
      · simp [Tables.maxRef, Array.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt inside)]
  intro depth ref field bound
  by_cases z : ref = 0
  · simp [Tables.child, z]
  · have inside : depth < tables.size := by
      by_cases good : depth < tables.size
      · exact good
      · simp [Tables.maxRef, Array.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt good)] at bound
        contradiction
    have refInside : ref - 1 < tables[depth].size := by
      simp only [Tables.maxRef, Array.getElem?_eq_getElem inside, Option.getD_some] at bound
      omega
    simp [Tables.child, z, appendUniverse_layer tables depth inside,
      Array.getElem?_eq_getElem inside, Array.getElem?_push_lt refInside,
      Array.getElem?_eq_getElem refInside]

theorem appendUniverse_closed (tables : Tables) (closed : tables.Closed digitWidth) :
    (appendUniverse tables).Closed digitWidth := by
  intro depth id field valid
  have growth := appendUniverse_grow tables
  by_cases old : id ≤ tables.maxRef (depth + 1)
  · rw [growth.children depth id field.val old]
    exact Nat.le_trans (closed depth id field old) (growth.bounds depth)
  · have size : (appendUniverse tables).size = tables.size := by simp [appendUniverse]
    have inside : depth < tables.size := by
      by_cases good : depth < tables.size
      · exact good
      · have absent : (appendUniverse tables)[depth]? = none :=
          Array.getElem?_eq_none_iff.mpr (by rw [size]; omega)
        simp [Tables.maxRef, absent] at valid
        omega
    have top := appendUniverse_maxRef tables (depth + 1) (by omega)
    have lower := appendUniverse_maxRef tables depth (by omega)
    have fresh : id = universeRef tables (depth + 1) := by
      rw [top] at valid
      simp only [universeRef] at valid ⊢
      omega
    rw [fresh, appendUniverse_child tables depth inside field, lower]
    exact Nat.le_refl _

theorem seedMeaning_reset (n : ℕ) (state : Fields digitWidth n) :
    seedMeaning true n state = true ↔ state = zeroFields n := by
  induction n with
  | zero => cases state; exact iff_of_true rfl rfl
  | succ n ih =>
    obtain ⟨head, tail⟩ := state
    simp only [seedMeaning, zeroFields, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, ih]
    change _ ↔ ((head, tail) : Fin (digitWidth n) × Fields digitWidth n) = _
    rw [Prod.mk.injEq, Fin.ext_iff]

theorem seed_sound (reset : Bool) (n : ℕ) (store : Store)
    (bound : n ≤ 10) (ready : store.Ready SetOp.union.memoSpec) :
    ResultSound store SetOp.union.memoSpec n (seedMeaning reset n) ((seed reset n).run store) := by
  induction n with
  | zero => exact ⟨ready, TablesGrow.refl _, Nat.le_refl _, fun _ => rfl⟩
  | succ depth ih =>
    let lower := (seed reset depth).run store
    have previous := ih (by omega)
    let row := seedRow reset depth lower.1
    have layers : depth < lower.2.tables.size := Nat.lt_of_lt_of_le bound previous.ready.layers
    have indices : depth < lower.2.ids.size := Nat.lt_of_lt_of_le bound previous.ready.indices
    have read (i : Fin (digitWidth depth)) :
        row[i.val]?.getD 0 =
          if !reset || i.val == (if depth = 0 then 1 else 0) then lower.1 else 0 := by
      simp [row, seedRow]
    have children (i : Fin (digitWidth depth)) :
        row[i.val]?.getD 0 ≤ lower.2.tables.maxRef depth := by
      rw [read i]
      by_cases accept : (!reset || i.val == (if depth = 0 then 1 else 0)) = true
      · rw [if_pos accept]
        exact previous.valid
      · rw [if_neg accept]
        exact Nat.zero_le _
    let result := (intern depth row).run lower.2
    have shape := intern_shape lower.2 depth row layers indices
    have index := intern_index_sound lower.2 depth row layers indices previous.ready.indexSound
    have closed := intern_closed lower.2 depth row layers indices previous.ready.indexSound
      previous.ready.closed children
    have memo := intern_combine_memo_sound lower.2 .union depth row layers indices
      previous.ready.indexSound previous.ready.closed previous.ready.memoSound
    have grows := previous.growth.trans
      (intern_grows lower.2 depth row layers indices previous.ready.indexSound)
    have valid := (intern_ref_bounds lower.2 depth row layers indices previous.ready.indexSound).1
    change ResultSound store SetOp.union.memoSpec (depth + 1) _ result
    refine ⟨⟨shape.1.symm ▸ previous.ready.layers, shape.2.1.symm ▸ previous.ready.indices,
      index, closed, memo⟩, grows, valid, fun state => ?_⟩
    refine (intern_eval lower.2 depth row layers indices previous.ready.indexSound
      previous.ready.closed children state).trans ?_
    obtain ⟨head, tail⟩ := state
    change lower.2.tables.eval (row[head.val]?.getD 0) tail =
      ((!reset || head.val == (if depth = 0 then 1 else 0)) && seedMeaning reset depth tail)
    rw [read head]
    cases accept : (!reset || head.val == (if depth = 0 then 1 else 0)) with
    | true => simpa only [accept, if_true, Bool.true_and] using previous.eval tail
    | false =>
      simp only [Bool.false_eq_true, if_false, Bool.false_and]
      exact Tables.eval_zero _ _ tail

def verifyStart (reachable : ℕ) : StateM Store (Option ℕ) := fun store =>
  let allStates := (seed false 10).run store
  let reset := (seed true 10).run allStates.2
  let missing := (apply .difference reset.1 reachable).run reset.2
  if missing.1 = 0 then
    let outside := (apply .difference allStates.1 reachable).run missing.2
    let previous := (pre outside.1).run outside.2
    let escape := (apply .intersection reachable previous.1).run previous.2
    if escape.1 = 0 then (some reset.1, escape.2) else (none, escape.2)
  else (none, missing.2)

/-- Zero output from a difference proves pointwise inclusion. -/
theorem difference_zero_imp {old : Store} {n a b : ℕ} {result : ℕ × Store}
    (sound : ResultSound old SetOp.difference.memoSpec n
      (combineMeaning .difference old.tables n a b) result)
    (empty : result.1 = 0) (state : Fields digitWidth n)
    (member : old.tables.eval a state = true) : old.tables.eval b state = true := by
  have meaning := sound.eval state
  rw [empty, Tables.eval_zero] at meaning
  simpa [combineMeaning, SetOp.eval, member] using meaning.symm

/-- Zero output from an intersection rules out simultaneous membership. -/
theorem intersection_zero_imp {old : Store} {n a b : ℕ} {result : ℕ × Store}
    (sound : ResultSound old SetOp.intersection.memoSpec n
      (combineMeaning .intersection old.tables n a b) result)
    (empty : result.1 = 0) (state : Fields digitWidth n)
    (member : old.tables.eval a state = true) : old.tables.eval b state = false := by
  have meaning := sound.eval state
  rw [empty, Tables.eval_zero] at meaning
  simpa [combineMeaning, SetOp.eval, member] using meaning.symm

theorem pre_accepts_move (target : ℕ) (store : Store)
    (layers : 10 ≤ store.tables.size) (indices : 10 ≤ store.ids.size)
    (index : store.IndexSound) (closed : store.tables.Closed digitWidth)
    (valid : target ≤ store.tables.maxRef 10)
    (chosen : Fin 10) (source dest : Fields digitWidth 10)
    (step : move (digitFieldMap chosen) source = some dest)
    (member : store.tables.eval target dest = true) :
    let result := (pre target).run store
    result.2.tables.eval result.1 source = true := by
  refine ((pre_sound target store layers indices index closed valid).eval source).trans ?_
  apply List.any_eq_true.mpr
  refine ⟨chosen, List.mem_finRange chosen, ?_⟩
  unfold pullMeaning
  rw [step]
  exact member

theorem reset_member_of_empty_difference {initial current : Store}
    (root resetId : ℕ) {result : ℕ × Store}
    (difference : ResultSound current SetOp.difference.memoSpec 10
      (combineMeaning .difference current.tables 10 resetId root) result)
    (empty : result.1 = 0)
    (resetMeaning : ∀ state : Fields digitWidth 10,
      current.tables.eval resetId state = seedMeaning true 10 state)
    (growth : TablesGrow initial.tables current.tables)
    (closed : initial.tables.Closed digitWidth) (valid : root ≤ initial.tables.maxRef 10) :
    initial.tables.eval root (zeroFields 10) = true := by
  have resetTrue := (resetMeaning (zeroFields 10)).trans ((seedMeaning_reset 10 _).mpr rfl)
  exact (growth.eval closed 10 root valid _).symm.trans
    (difference_zero_imp difference empty _ resetTrue)

theorem closure_of_empty_escape (base outsideStore previousStore escapeStore : Store)
    (allId rootId outsideId previousId escapeId : ℕ)
    (outside : ResultSound base SetOp.difference.memoSpec 10
      (combineMeaning .difference base.tables 10 allId rootId) (outsideId, outsideStore))
    (previous : ResultSound outsideStore SetOp.union.memoSpec 10
      (fun state => (List.finRange 10).any
        (fun chosen => pullMeaning chosen outsideStore.tables 10 outsideId state))
      (previousId, previousStore))
    (escape : ResultSound previousStore SetOp.intersection.memoSpec 10
      (combineMeaning .intersection previousStore.tables 10 rootId previousId) (escapeId, escapeStore))
    (empty : escapeId = 0)
    (allTrue : ∀ state : Fields digitWidth 10, base.tables.eval allId state = true)
    (closedBase : base.tables.Closed digitWidth)
    (rootValid : rootId ≤ base.tables.maxRef 10)
    (chosen : Fin 10) (source dest : Fields digitWidth 10)
    (step : move (digitFieldMap chosen) source = some dest)
    (member : base.tables.eval rootId source = true) :
    base.tables.eval rootId dest = true := by
  cases destIn : base.tables.eval rootId dest with
  | true => rfl
  | false =>
    have outsideTrue := (outside.eval dest).trans (show combineMeaning .difference base.tables 10 allId rootId dest = true by
      simp [combineMeaning, SetOp.eval, allTrue dest, destIn])
    have preTrue : previousStore.tables.eval previousId source = true := by
      refine (previous.eval source).trans (List.any_eq_true.mpr ⟨chosen, List.mem_finRange chosen, ?_⟩)
      change pullMeaning chosen outsideStore.tables 10 outsideId source = true
      unfold pullMeaning
      rw [step]
      exact outsideTrue
    have rootInPre := ((outside.growth.trans previous.growth).eval closedBase 10 rootId rootValid source).trans member
    have preFalse := intersection_zero_imp escape empty source rootInPre
    exact False.elim (Bool.noConfusion (preTrue.symm.trans preFalse))

def predecessorMeaning (tables : Tables) (domain target : ℕ)
    (state : Fields digitWidth 10) : Bool :=
  tables.eval domain state &&
    (List.finRange 10).any (fun chosen => pullMeaning chosen tables 10 target state)

attribute [local irreducible] move

theorem pullMeaning_true_iff (chosen : Fin 10) (tables : Tables) (n target : ℕ)
    (state : Fields digitWidth n) :
    pullMeaning chosen tables n target state = true ↔
      ∃ dest, move (digitFieldMap chosen) state = some dest ∧ tables.eval target dest = true := by
  unfold pullMeaning
  cases step : move (digitFieldMap chosen) state <;> simp

theorem predecessorMeaning_iff (tables : Tables) (domain target : ℕ)
    (state : Fields digitWidth 10) :
    predecessorMeaning tables domain target state = true ↔
      tables.eval domain state = true ∧ ∃ (chosen : Fin 10) (dest : Fields digitWidth 10),
        move (digitFieldMap chosen) state = some dest ∧ tables.eval target dest = true := by
  unfold predecessorMeaning
  rw [Bool.and_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨member, chosen, _, path⟩
    exact ⟨member, chosen, (pullMeaning_true_iff chosen tables 10 target state).mp path⟩
  · rintro ⟨member, chosen, path⟩
    exact ⟨member, chosen, List.mem_finRange chosen,
      (pullMeaning_true_iff chosen tables 10 target state).mpr path⟩

theorem preRestrictedList_sound (domain target : ℕ) (digits : List (Fin 10)) (initial : ℕ) (store : Store)
    (ready : store.Ready SetOp.union.memoSpec)
    (domainValid : domain ≤ store.tables.maxRef 10)
    (targetValid : target ≤ store.tables.maxRef 10)
    (initialValid : initial ≤ store.tables.maxRef 10) :
    ResultSound store SetOp.union.memoSpec 10
      (fun state => store.tables.eval initial state ||
        digits.any (fun chosen => restrictedPullMeaning chosen store.tables 10 domain target state))
      ((preRestrictedList domain target digits initial).run store) := by
  induction digits generalizing store initial with
  | nil =>
    exact ⟨ready, TablesGrow.refl _, initialValid, fun state => (Bool.or_false _).symm⟩
  | cons chosen rest ih =>
    let cleared : Store := { store with memo := {} }
    let single := (pullRestricted chosen 10 domain target).run cleared
    have singleSound := pullRestricted_sound chosen 10 domain target cleared (Nat.le_refl _)
      ⟨ready.layers, ready.indices, ready.indexSound, ready.closed,
        Store.memo_empty store (restrictedPullMemoSpec chosen)⟩ domainValid targetValid
    let united := (apply .union initial single.1).run single.2
    have initialInSingle := Nat.le_trans initialValid (singleSound.growth.bounds 10)
    have unionSound := apply_sound .union initial single.1 single.2 singleSound.ready.layers
      singleSound.ready.indices singleSound.ready.indexSound singleSound.ready.closed
      initialInSingle singleSound.valid
    have growth : TablesGrow store.tables united.2.tables := singleSound.growth.trans unionSound.growth
    have final := ih united.1 united.2 unionSound.ready
      (Nat.le_trans domainValid (growth.bounds 10))
      (Nat.le_trans targetValid (growth.bounds 10)) unionSound.valid
    refine ⟨final.ready, growth.trans final.growth, final.valid, fun state => ?_⟩
    refine (final.eval state).trans ?_
    have unionEval : united.2.tables.eval united.1 state =
        (store.tables.eval initial state || restrictedPullMeaning chosen store.tables 10 domain target state) := by
      refine (unionSound.eval state).trans ?_
      unfold combineMeaning SetOp.eval
      rw [singleSound.growth.eval ready.closed _ initial initialValid state, singleSound.eval state]
    have preserved (digit : Fin 10) :
        restrictedPullMeaning digit united.2.tables 10 domain target state =
          restrictedPullMeaning digit store.tables 10 domain target state := by
      unfold restrictedPullMeaning
      rw [growth.eval ready.closed 10 domain domainValid state,
        growth.pullMeaning ready.closed 10 target targetValid digit state]
    exact (congrArg (fun x => x || rest.any (fun digit =>
      restrictedPullMeaning digit united.2.tables 10 domain target state)) unionEval).trans
      ((congrArg (fun x => (store.tables.eval initial state ||
        restrictedPullMeaning chosen store.tables 10 domain target state) || x)
        (List.any_congr rfl preserved)).trans (Bool.or_assoc _ _ _))

private theorem any_and_left {α : Type} (xs : List α) (a : Bool) (p : α → Bool) :
    (xs.any fun x => a && p x) = (a && xs.any p) := by
  cases a <;> induction xs <;> simp_all

attribute [local irreducible] preRestrictedList

theorem preRestricted_sound (domain target : ℕ) (store : Store)
    (ready : store.Ready SetOp.union.memoSpec)
    (domainValid : domain ≤ store.tables.maxRef 10)
    (targetValid : target ≤ store.tables.maxRef 10) :
    ResultSound store SetOp.union.memoSpec 10 (predecessorMeaning store.tables domain target)
      ((preRestricted domain target).run store) := by
  have sound := preRestrictedList_sound domain target (List.finRange 10) 0 store
    ready domainValid targetValid (Nat.zero_le _)
  refine ⟨sound.ready, sound.growth, sound.valid, fun state => (sound.eval state).trans ?_⟩
  simp only [Tables.eval_zero, Bool.false_or, predecessorMeaning, restrictedPullMeaning,
    any_and_left]

theorem closed_of_restricted_escape (store : Store) (domain outside : ℕ)
    (complement : ∀ state : Fields digitWidth 10,
      store.tables.eval outside state = !store.tables.eval domain state)
    (ready : store.Ready SetOp.union.memoSpec)
    (domainValid : domain ≤ store.tables.maxRef 10)
    (outsideValid : outside ≤ store.tables.maxRef 10)
    (empty : ((preRestricted domain outside).run store).1 = 0)
    (chosen : Fin 10) (source dest : Fields digitWidth 10)
    (step : move (digitFieldMap chosen) source = some dest)
    (member : store.tables.eval domain source = true) :
    store.tables.eval domain dest = true := by
  cases destIn : store.tables.eval domain dest with
  | true => rfl
  | false =>
    let result := (preRestricted domain outside).run store
    have sound := preRestricted_sound domain outside store ready domainValid outsideValid
    have outsideTrue : store.tables.eval outside dest = true := by
      simp only [complement dest, destIn, Bool.not_false]
    have escape := (predecessorMeaning_iff store.tables domain outside source).mpr
      ⟨member, chosen, dest, step, outsideTrue⟩
    have accepts : result.2.tables.eval result.1 source = true :=
      (sound.eval source).trans escape
    change result.1 = 0 at empty
    rw [empty, Tables.eval_zero] at accepts
    contradiction

/-- Test closure directly using the explicitly supplied universe rows. -/
def suppliedClosure (tables : Tables) (root : ℕ) : Bool :=
  let store := Store.ofTables (appendUniverse tables)
  let outside := (apply .difference (universeRef tables 10) root).run store
  let clean : Store := { outside.2 with memo := {} }
  ((preRestricted root outside.1).run clean).1 == 0

theorem suppliedClosure_sound (tables : Tables) (root : ℕ)
    (layers : 10 ≤ tables.size) (closed : tables.Closed digitWidth)
    (valid : root ≤ tables.maxRef 10) (pass : suppliedClosure tables root = true)
    (chosen : Fin 10) (source dest : Fields digitWidth 10)
    (step : move (digitFieldMap chosen) source = some dest)
    (member : tables.eval root source = true) : tables.eval root dest = true := by
  let expanded := appendUniverse tables
  let store := Store.ofTables expanded
  let allRef := universeRef tables 10
  have top : expanded.maxRef 10 = allRef := appendUniverse_maxRef tables 10 layers
  have shape : 10 ≤ store.tables.size := by simpa [store, expanded, Store.ofTables, appendUniverse] using layers
  have indices : 10 ≤ store.ids.size := by simpa [store, Store.ofTables] using shape
  have rootValid := Nat.le_trans valid ((appendUniverse_grow tables).bounds 10)
  have diff := apply_sound .difference allRef root store shape indices (Store.ofTables_index_sound _)
    (appendUniverse_closed tables closed) (by exact Nat.le_of_eq top.symm) rootValid
  let outside := (apply .difference allRef root).run store
  let clean : Store := { outside.2 with memo := {} }
  have ready : clean.Ready SetOp.union.memoSpec :=
    ⟨diff.ready.layers, diff.ready.indices, diff.ready.indexSound, diff.ready.closed,
      Store.memo_empty outside.2 SetOp.union.memoSpec⟩
  have complement (s : Fields digitWidth 10) : clean.tables.eval outside.1 s = !clean.tables.eval root s := by
    change outside.2.tables.eval outside.1 s = !outside.2.tables.eval root s
    rw [diff.eval s, diff.growth.eval (appendUniverse_closed tables closed) 10 root rootValid s]
    simp [combineMeaning, SetOp.eval, show store.tables.eval allRef s = true from
      appendUniverse_eval tables 10 layers s]
  have keep (s : Fields digitWidth 10) : clean.tables.eval root s = tables.eval root s :=
    ((appendUniverse_grow tables).trans diff.growth).eval closed 10 root valid s
  change (((preRestricted root outside.1).run clean).1 == 0) = true at pass
  have result := closed_of_restricted_escape clean root outside.1 complement ready
    (Nat.le_trans rootValid (diff.growth.bounds 10)) diff.valid (beq_iff_eq.mp pass)
    chosen source dest step ((keep source).trans member)
  exact (keep dest).symm.trans result

def advance (domain target : ℕ) : StateM Store ℕ := fun store =>
  let previous := (pre target).run store
  (apply .intersection domain previous.1).run previous.2

theorem predecessor_intersection_eval (old current : Store) (domain previous : ℕ)
    (growth : TablesGrow old.tables current.tables)
    (closed : old.tables.Closed digitWidth) (valid : domain ≤ old.tables.maxRef 10)
    (meaning : Fields digitWidth 10 → Bool)
    (priorEval : ∀ state, current.tables.eval previous state = meaning state)
    (state : Fields digitWidth 10) :
    combineMeaning .intersection current.tables 10 domain previous state =
      (old.tables.eval domain state && meaning state) := by
  exact (congrArg (fun x => x && current.tables.eval previous state)
    (growth.eval closed 10 domain valid state)).trans
    (congrArg (fun x => old.tables.eval domain state && x) (priorEval state))

theorem advance_result_sound (store : Store) (domain target : ℕ)
    (previous result : ℕ × Store)
    (closed : store.tables.Closed digitWidth)
    (domainValid : domain ≤ store.tables.maxRef 10)
    (predecessors : ResultSound store SetOp.union.memoSpec 10
      (fun state => (List.finRange 10).any
        (fun chosen => pullMeaning chosen store.tables 10 target state)) previous)
    (intersect : ResultSound previous.2 SetOp.intersection.memoSpec 10
      (combineMeaning .intersection previous.2.tables 10 domain previous.1) result) :
    ResultSound store SetOp.intersection.memoSpec 10 (predecessorMeaning store.tables domain target)
      result := by
  exact ⟨intersect.ready, predecessors.growth.trans intersect.growth, intersect.valid, fun state =>
    (intersect.eval state).trans (predecessor_intersection_eval store previous.2 domain previous.1
      predecessors.growth closed domainValid _ predecessors.eval state)⟩

attribute [local irreducible] pre

theorem advance_sound (store : Store) (domain target : ℕ)
    (layers : 10 ≤ store.tables.size) (indices : 10 ≤ store.ids.size)
    (index : store.IndexSound) (closed : store.tables.Closed digitWidth)
    (domainValid : domain ≤ store.tables.maxRef 10)
    (targetValid : target ≤ store.tables.maxRef 10) :
    ResultSound store SetOp.intersection.memoSpec 10 (predecessorMeaning store.tables domain target)
      ((advance domain target).run store) := by
  have predecessors := pre_sound target store layers indices index closed targetValid
  change ResultSound store SetOp.intersection.memoSpec 10 (predecessorMeaning store.tables domain target)
    ((apply .intersection domain ((pre target).run store).1).run ((pre target).run store).2)
  generalize (pre target).run store = previous at predecessors ⊢
  have intersection := apply_sound .intersection domain previous.1 previous.2
    predecessors.ready.layers predecessors.ready.indices predecessors.ready.indexSound
    predecessors.ready.closed (Nat.le_trans domainValid (predecessors.growth.bounds 10))
    predecessors.valid
  exact advance_result_sound store domain target previous _ closed domainValid predecessors intersection

attribute [local irreducible] seed

theorem verifyStart_sound (store : Store) (reachable resetId : ℕ)
    (ready : store.Ready SetOp.union.memoSpec) (rootValid : reachable ≤ store.tables.maxRef 10)
    (pass : ((verifyStart reachable).run store).1 = some resetId) :
    let next := ((verifyStart reachable).run store).2
    next.Ready SetOp.intersection.memoSpec ∧ TablesGrow store.tables next.tables ∧
    reachable ≤ next.tables.maxRef 10 ∧ resetId ≤ next.tables.maxRef 10 ∧
    (∀ state, next.tables.eval resetId state = seedMeaning true 10 state) ∧
    store.tables.eval reachable (zeroFields 10) = true ∧
    ∀ chosen (source dest : Fields digitWidth 10), move (digitFieldMap chosen) source = some dest →
      store.tables.eval reachable source = true → store.tables.eval reachable dest = true := by
  have equation : (verifyStart reachable).run store =
      (let allStates := (seed false 10).run store
       let reset := (seed true 10).run allStates.2
       let missing := (apply .difference reset.1 reachable).run reset.2
       let outside := (apply .difference allStates.1 reachable).run missing.2
       let previous := (pre outside.1).run outside.2
       let escape := (apply .intersection reachable previous.1).run previous.2
       if missing.1 = 0 then
         if escape.1 = 0 then (some reset.1, escape.2) else (none, escape.2)
       else (none, missing.2)) := rfl
  dsimp only at equation
  have allSpec := seed_sound false 10 store (Nat.le_refl _) ready
  generalize (seed false 10).run store = allStates at equation allSpec
  have resetSpec := seed_sound true 10 allStates.2 (Nat.le_refl _) allSpec.ready
  generalize (seed true 10).run allStates.2 = reset at equation resetSpec
  have throughReset := allSpec.growth.trans resetSpec.growth
  have rootInReset := Nat.le_trans rootValid (throughReset.bounds 10)
  have missSpec := apply_sound .difference reset.1 reachable reset.2 resetSpec.ready.layers
    resetSpec.ready.indices resetSpec.ready.indexSound resetSpec.ready.closed resetSpec.valid rootInReset
  generalize (apply .difference reset.1 reachable).run reset.2 = missing at equation missSpec
  have throughMissing := throughReset.trans missSpec.growth
  have allToMissing := resetSpec.growth.trans missSpec.growth
  have outSpec := apply_sound .difference allStates.1 reachable missing.2 missSpec.ready.layers
    missSpec.ready.indices missSpec.ready.indexSound missSpec.ready.closed
    (Nat.le_trans allSpec.valid (allToMissing.bounds 10))
    (Nat.le_trans rootValid (throughMissing.bounds 10))
  generalize (apply .difference allStates.1 reachable).run missing.2 = outside at equation outSpec
  have preSpec := pre_sound outside.1 outside.2 outSpec.ready.layers outSpec.ready.indices
    outSpec.ready.indexSound outSpec.ready.closed outSpec.valid
  generalize (pre outside.1).run outside.2 = previous at equation preSpec
  have throughPre := (throughMissing.trans outSpec.growth).trans preSpec.growth
  have escSpec := apply_sound .intersection reachable previous.1 previous.2 preSpec.ready.layers
    preSpec.ready.indices preSpec.ready.indexSound preSpec.ready.closed
    (Nat.le_trans rootValid (throughPre.bounds 10)) preSpec.valid
  generalize (apply .intersection reachable previous.1).run previous.2 = escape at equation escSpec
  have noneMissing : missing.1 = 0 := by
    by_cases h : missing.1 = 0
    · exact h
    · rw [equation, if_neg h] at pass
      contradiction
  have noneEscape : escape.1 = 0 := by
    by_cases h : escape.1 = 0
    · exact h
    · rw [equation, if_pos noneMissing, if_neg h] at pass
      contradiction
  rw [equation, if_pos noneMissing, if_pos noneEscape] at pass
  have resetEq : reset.1 = resetId := Option.some.inj pass
  subst resetId
  have throughEscape := throughPre.trans escSpec.growth
  have resetToEscape := ((missSpec.growth.trans outSpec.growth).trans preSpec.growth).trans escSpec.growth
  dsimp only
  rw [equation, if_pos noneMissing, if_pos noneEscape]
  refine ⟨escSpec.ready, throughEscape, Nat.le_trans rootValid (throughEscape.bounds 10),
    Nat.le_trans resetSpec.valid (resetToEscape.bounds 10), ?_, ?_, ?_⟩
  · intro state
    exact (resetToEscape.eval resetSpec.ready.closed 10 reset.1 resetSpec.valid state).trans (resetSpec.eval state)
  · exact reset_member_of_empty_difference reachable reset.1 missSpec noneMissing
      resetSpec.eval throughReset ready.closed rootValid
  · intro chosen source dest step member
    have closed := closure_of_empty_escape missing.2 outside.2 previous.2 escape.2
      allStates.1 reachable outside.1 previous.1 escape.1
      outSpec preSpec escSpec noneEscape (fun state =>
        (allToMissing.eval allSpec.ready.closed _ _ allSpec.valid state).trans
          ((allSpec.eval state).trans (seedMeaning_all _ state)))
      missSpec.ready.closed (Nat.le_trans rootValid (throughMissing.bounds 10))
    exact (throughMissing.eval ready.closed _ _ rootValid dest).symm.trans
      (closed chosen source dest step
        ((throughMissing.eval ready.closed _ _ rootValid source).trans member))

def resetStep (domain target : ℕ) : StateM Store ℕ := fun store =>
  let closer := (advance domain target).run store
  (apply .union target closer.1).run closer.2

def resetStepMeaning (tables : Tables) (domain target : ℕ) (state : Fields digitWidth 10) : Bool :=
  tables.eval target state || predecessorMeaning tables domain target state

theorem resetStep_result_sound (store : Store) (domain target : ℕ)
    (closer result : ℕ × Store) (closed : store.tables.Closed digitWidth)
    (targetValid : target ≤ store.tables.maxRef 10)
    {spec : MemoSpec} (advanceResult : ResultSound store spec 10
      (predecessorMeaning store.tables domain target) closer)
    (unionResult : ResultSound closer.2 SetOp.union.memoSpec 10
      (combineMeaning .union closer.2.tables 10 target closer.1) result) :
    ResultSound store SetOp.union.memoSpec 10 (resetStepMeaning store.tables domain target) result := by
  refine ⟨unionResult.ready, advanceResult.growth.trans unionResult.growth, unionResult.valid,
    fun state => (unionResult.eval state).trans ?_⟩
  unfold combineMeaning SetOp.eval resetStepMeaning
  exact (congrArg (fun x => x || closer.2.tables.eval closer.1 state)
    (advanceResult.growth.eval closed 10 target targetValid state)).trans
    (congrArg (fun x => store.tables.eval target state || x) (advanceResult.eval state))

theorem resetStep_sound (store : Store) (domain target : ℕ)
    (layers : 10 ≤ store.tables.size) (indices : 10 ≤ store.ids.size)
    (index : store.IndexSound) (closed : store.tables.Closed digitWidth)
    (domainValid : domain ≤ store.tables.maxRef 10) (targetValid : target ≤ store.tables.maxRef 10) :
    ResultSound store SetOp.union.memoSpec 10 (resetStepMeaning store.tables domain target)
      ((resetStep domain target).run store) := by
  have moved := advance_sound store domain target layers indices index closed domainValid targetValid
  change ResultSound store SetOp.union.memoSpec 10 (resetStepMeaning store.tables domain target)
    ((apply .union target ((advance domain target).run store).1).run
      ((advance domain target).run store).2)
  generalize (advance domain target).run store = closer at moved ⊢
  have union := apply_sound .union target closer.1 closer.2
    moved.ready.layers moved.ready.indices moved.ready.indexSound moved.ready.closed
    (Nat.le_trans targetValid (moved.growth.bounds 10)) moved.valid
  exact resetStep_result_sound store domain target closer _ closed targetValid moved union

theorem resetStepMeaning_iff (tables : Tables) (domain target : ℕ)
    (state : Fields digitWidth 10) :
    resetStepMeaning tables domain target state = true ↔ tables.eval target state = true ∨
      (tables.eval domain state = true ∧ ∃ (chosen : Fin 10) (dest : Fields digitWidth 10),
        move (digitFieldMap chosen) state = some dest ∧ tables.eval target dest = true) := by
  unfold resetStepMeaning
  rw [Bool.or_eq_true, predecessorMeaning_iff]

abbrev Context := Fields digitWidth 10

def levelMeaning (reset : Bool) (domain base : Context → Prop) : ℕ → Context → Prop
  | 0, state => base state
  | n + 1, state =>
    (reset = true ∧ levelMeaning reset domain base n state) ∨
      (domain state ∧ ∃ (chosen : Fin 10) (dest : Context),
        move (digitFieldMap chosen) state = some dest ∧ levelMeaning reset domain base n dest)

def levels (reset : Bool) (domain base : ℕ) : ℕ → StateM Store ℕ
  | 0 => pure base
  | n + 1 => do
    let target ← levels reset domain base n
    if reset then resetStep domain target else advance domain target

structure LevelsSound (store : Store) (meaning : Context → Prop) (result : ℕ × Store) : Prop where
  layers : 10 ≤ result.2.tables.size
  indices : 10 ≤ result.2.ids.size
  indexSound : result.2.IndexSound
  closed : result.2.tables.Closed digitWidth
  growth : TablesGrow store.tables result.2.tables
  valid : result.1 ≤ result.2.tables.maxRef 10
  eval : ∀ state, result.2.tables.eval result.1 state = true ↔ meaning state

attribute [local irreducible] advance resetStep

theorem levels_sound (store : Store) (reset : Bool) (domain base : ℕ) (n : ℕ)
    (layers : 10 ≤ store.tables.size) (indices : 10 ≤ store.ids.size)
    (index : store.IndexSound) (closed : store.tables.Closed digitWidth)
    (domainValid : domain ≤ store.tables.maxRef 10) (baseValid : base ≤ store.tables.maxRef 10) :
    LevelsSound store
      (levelMeaning reset (fun state => store.tables.eval domain state = true)
        (fun state => store.tables.eval base state = true) n)
      ((levels reset domain base n).run store) := by
  induction n with
  | zero =>
    exact ⟨layers, indices, index, closed, TablesGrow.refl _, baseValid, fun _ => Iff.rfl⟩
  | succ n ih =>
    change LevelsSound store _ ((if reset then
      resetStep domain ((levels reset domain base n).run store).1
      else advance domain ((levels reset domain base n).run store).1).run
      ((levels reset domain base n).run store).2)
    generalize (levels reset domain base n).run store = prior at ih ⊢
    have inBounds := Nat.le_trans domainValid (ih.growth.bounds 10)
    have agree (state : Context) := ih.growth.eval closed 10 domain domainValid state
    cases reset with
    | false =>
      have next := advance_sound prior.2 domain prior.1 ih.layers ih.indices ih.indexSound
        ih.closed inBounds ih.valid
      change LevelsSound store _ ((advance domain prior.1).run prior.2)
      generalize (advance domain prior.1).run prior.2 = result at next ⊢
      refine ⟨next.ready.layers, next.ready.indices, next.ready.indexSound, next.ready.closed,
        ih.growth.trans next.growth, next.valid, fun state => ?_⟩
      have meaning := (Iff.of_eq (congrArg (· = true) (next.eval state))).trans
        (predecessorMeaning_iff prior.2.tables domain prior.1 state)
      exact meaning.trans (by simp only [levelMeaning, Bool.false_eq_true, false_and,
        false_or, agree, ih.eval])
    | true =>
      have next := resetStep_sound prior.2 domain prior.1 ih.layers ih.indices ih.indexSound
        ih.closed inBounds ih.valid
      change LevelsSound store _ ((resetStep domain prior.1).run prior.2)
      generalize (resetStep domain prior.1).run prior.2 = result at next ⊢
      refine ⟨next.ready.layers, next.ready.indices, next.ready.indexSound, next.ready.closed,
        ih.growth.trans next.growth, next.valid, fun state => ?_⟩
      have meaning := (Iff.of_eq (congrArg (· = true) (next.eval state))).trans
        (resetStepMeaning_iff prior.2.tables domain prior.1 state)
      exact meaning.trans (by simp only [levelMeaning, true_and, agree, ih.eval])

def verify (reachable : ℕ) : StateM Store Bool := fun store =>
  let start := (verifyStart reachable).run store
  match start.1 with
  | none => (false, start.2)
  | some initialReset =>
    let live := (levels false reachable reachable 10).run start.2
    let reset := (levels true reachable initialReset 25).run live.2
    let remainder := (apply .difference live.1 reset.1).run reset.2
    (remainder.1 == 0, remainder.2)

theorem levelMeaning_congr (reset : Bool) {d e a b : Context → Prop}
    (domain : ∀ s, d s ↔ e s) (base : ∀ s, a s ↔ b s) (n : ℕ) (s : Context) :
    levelMeaning reset d a n s ↔ levelMeaning reset e b n s := by
  induction n generalizing s with
  | zero => exact base s
  | succ n ih =>
    simp only [levelMeaning, domain, ih]

def VerifiedReset (domain : Context → Prop) : Prop :=
  domain (zeroFields 10) ∧
  (∀ chosen (source dest : Context), move (digitFieldMap chosen) source = some dest →
    domain source → domain dest) ∧
  ∀ state, levelMeaning false domain domain 10 state →
    levelMeaning true domain (· = zeroFields 10) 25 state

attribute [local irreducible] verifyStart levels

theorem verify_sound (store : Store) (reachable : ℕ)
    (ready : store.Ready SetOp.union.memoSpec) (valid : reachable ≤ store.tables.maxRef 10)
    (pass : ((verify reachable).run store).1 = true) :
    VerifiedReset (fun state => store.tables.eval reachable state = true) := by
  simp only [StateT.run, verify] at pass
  have startSound (initialReset : ℕ) :=
    verifyStart_sound store reachable initialReset ready valid
  simp only [StateT.run] at startSound
  generalize verifyStart reachable store = start at pass startSound
  obtain ⟨startId, nextStore⟩ := start
  cases startId with
  | none => contradiction
  | some initialReset =>
    obtain ⟨readyNext, growth, domainValid, initialValid, initialEval, zeroMember, closed⟩ :=
      startSound initialReset rfl
    have liveSound := levels_sound nextStore false reachable reachable 10
      readyNext.layers readyNext.indices readyNext.indexSound readyNext.closed domainValid domainValid
    change (((apply .difference ((levels false reachable reachable 10).run nextStore).1
      ((levels true reachable initialReset 25).run ((levels false reachable reachable 10).run nextStore).2).1).run
      ((levels true reachable initialReset 25).run ((levels false reachable reachable 10).run nextStore).2).2).1 == 0) = true at pass
    generalize (levels false reachable reachable 10).run nextStore = live at pass liveSound
    have resetSound := levels_sound live.2 true reachable initialReset 25 liveSound.layers
      liveSound.indices liveSound.indexSound liveSound.closed
      (Nat.le_trans domainValid (liveSound.growth.bounds 10))
      (Nat.le_trans initialValid (liveSound.growth.bounds 10))
    generalize (levels true reachable initialReset 25).run live.2 = reset at pass resetSound
    have difference := apply_sound .difference live.1 reset.1 reset.2 resetSound.layers
      resetSound.indices resetSound.indexSound resetSound.closed
      (Nat.le_trans liveSound.valid (resetSound.growth.bounds 10)) resetSound.valid
    generalize ((apply .difference live.1 reset.1).run reset.2) = remainder at pass difference
    have empty : remainder.1 = 0 := beq_iff_eq.mp pass
    refine ⟨zeroMember, closed, fun state liveMember => ?_⟩
    have nextDomain (s : Context) : nextStore.tables.eval reachable s = true ↔
        store.tables.eval reachable s = true :=
      Iff.of_eq (congrArg (· = true) (growth.eval ready.closed 10 reachable valid s))
    have liveMemberNext := (levelMeaning_congr false nextDomain nextDomain 10 state).mpr liveMember
    have liveTrue := (liveSound.eval state).mpr liveMemberNext
    have liveTrueAtEnd :=
      (resetSound.growth.eval liveSound.closed 10 live.1 liveSound.valid state).trans liveTrue
    have resetTrue := difference_zero_imp difference empty state liveTrueAtEnd
    have liveDomain (s : Context) : live.2.tables.eval reachable s = true ↔
        store.tables.eval reachable s = true :=
      (Iff.of_eq (congrArg (· = true)
        (liveSound.growth.eval readyNext.closed 10 reachable domainValid s))).trans (nextDomain s)
    have liveBase (s : Context) : live.2.tables.eval initialReset s = true ↔ s = zeroFields 10 :=
      (Iff.of_eq (congrArg (· = true)
        ((liveSound.growth.eval readyNext.closed 10 initialReset initialValid s).trans
          (initialEval s)))).trans (seedMeaning_reset 10 s)
    exact (levelMeaning_congr true liveDomain liveBase 25 state).mp ((resetSound.eval state).mp resetTrue)

/-- Bound every child reference by the size of its destination layer. -/
def boundRows (tables : Tables) : Tables :=
  Array.ofFn fun layer : Fin tables.size =>
    tables[layer].map fun row => row.map fun ref => min ref (tables.maxRef layer.val)

theorem boundRows_size (tables : Tables) : (boundRows tables).size = tables.size := by
  simp [boundRows]

theorem boundRows_maxRef (tables : Tables) (depth : Nat) :
    (boundRows tables).maxRef depth = tables.maxRef depth := by
  cases depth with
  | zero => rfl
  | succ depth =>
    rw [Tables.maxRef, Tables.maxRef]
    simp only [boundRows, Array.getElem?_ofFn]
    split <;> rename_i inside
    · simp [Array.getElem?_eq_getElem inside]
    · simp [Array.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt inside)]

theorem boundRows_closed (tables : Tables) : (boundRows tables).Closed digitWidth := by
  intro depth id field _
  rw [boundRows_maxRef]
  unfold Tables.child
  by_cases zero : id = 0
  · simp [zero]
  simp only [zero, if_false, boundRows, Array.getElem?_ofFn]
  split <;> rename_i inside
  · simp only [Option.getD_some, Array.getElem?_map]
    cases rowLookup : tables[depth][id - 1]? with
    | none => simp
    | some row =>
      simp only [Option.map_some, Option.getD_some, Array.getElem?_map]
      cases childLookup : row[field.val]? with
      | none => simp
      | some ref => exact Nat.min_le_right _ _
  · simp

/-- Verify child bounds by scanning each stored row once. -/
def closedCheck (tables : Tables) : Bool :=
  (List.finRange tables.size).all fun layer =>
    let bound := tables.maxRef layer.val
    tables[layer].all fun row => row.all fun child => decide (child ≤ bound)

theorem closedCheck_sound (tables : Tables) (pass : closedCheck tables = true) :
    tables.Closed digitWidth := by
  intro depth id field valid
  by_cases zero : id = 0
  · simp [Tables.child, zero]
  · have inTable : depth < tables.size := by
      by_cases inside : depth < tables.size
      · exact inside
      · have missing := Array.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt inside)
        simp [Tables.maxRef, missing] at valid
        contradiction
    let layer : Fin tables.size := ⟨depth, inTable⟩
    have inRows : id - 1 < tables[depth].size := by
      simp only [Tables.maxRef, Array.getElem?_eq_getElem inTable, Option.getD_some] at valid
      omega
    let row := tables[depth][id - 1]
    have rowsCheck := (List.all_eq_true.mp pass) layer (List.mem_finRange layer)
    have rowCheck : row.all (fun child => decide (child ≤ tables.maxRef depth)) = true :=
      (Array.all_eq_true.mp rowsCheck) (id - 1) inRows
    simp only [Tables.child, if_neg zero, Array.getElem?_eq_getElem inTable,
      Array.getElem?_eq_getElem inRows, Option.getD_some]
    change row[field.val]?.getD 0 ≤ tables.maxRef depth
    by_cases inRow : field.val < row.size
    · rw [Array.getElem?_eq_getElem inRow, Option.getD_some]
      exact of_decide_eq_true ((Array.all_eq_true.mp rowCheck) field.val inRow)
    · rw [Array.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt inRow)]
      exact Nat.zero_le _

/-- Compact the store around the given roots and return the checked old-to-new map. -/
def compactRoots (roots : List ℕ) :
    StateM Store (Option (Array (Array (Option ℕ)))) := fun old =>
  let (_, pack) := old.tables.compact digitWidth 10 roots
  if pack.tables.size = 10 ∧ closedCheck pack.tables = true ∧
      old.tables.checkRemap digitWidth pack.tables pack.maps 10 = true then
    (some pack.maps, Store.ofTables pack.tables)
  else (none, old)

theorem compactRoots_sound (old : Store) (roots : List ℕ)
    (maps : Array (Array (Option ℕ))) (closed : old.tables.Closed digitWidth)
    (pass : ((compactRoots roots).run old).1 = some maps) :
    let next := ((compactRoots roots).run old).2
    next.Ready SetOp.union.memoSpec ∧
      ∀ root mapped, root ≤ old.tables.maxRef 10 →
        Tables.remapRef maps 10 root = some mapped →
        mapped ≤ next.tables.maxRef 10 ∧
          ∀ state : Context, next.tables.eval mapped state = old.tables.eval root state := by
  let pack := (old.tables.compact digitWidth 10 roots).2
  have shape : pack.tables.size = 10 ∧ closedCheck pack.tables = true ∧
      old.tables.checkRemap digitWidth pack.tables pack.maps 10 = true := by
    by_cases check : pack.tables.size = 10 ∧ closedCheck pack.tables = true ∧
        old.tables.checkRemap digitWidth pack.tables pack.maps 10 = true
    · exact check
    · simp [compactRoots, StateT.run, ← show pack =
          (old.tables.compact digitWidth 10 roots).2 from rfl, check] at pass
  simp only [compactRoots, StateT.run, ← show pack =
    (old.tables.compact digitWidth 10 roots).2 from rfl, if_pos shape,
    Option.some.injEq] at pass ⊢
  subst maps
  refine ⟨⟨by simp [shape.1, Store.ofTables], by simp [shape.1, Store.ofTables],
    Store.ofTables_index_sound _, closedCheck_sound _ shape.2.1, ?_⟩, ?_⟩
  · intro depth left right result hit
    simp [Store.ofTables] at hit
  · intro root mapped valid remap
    exact ⟨old.tables.checkRemap_top_bound _ _ 9 _ _ valid remap shape.2.2,
      old.tables.checkRemap_sound _ _ 10 _ _ closed valid remap shape.2.2⟩

def compactRound (domain live reset : Nat) : StateM Store (Option (Nat × Nat × Nat)) := fun old =>
  let compact := (compactRoots [domain, live, reset]).run old
  match compact.1 with
  | none => (none, old)
  | some maps =>
    match Tables.remapRef maps 10 domain, Tables.remapRef maps 10 live,
        Tables.remapRef maps 10 reset with
    | some d, some l, some r => (some (d, l, r), compact.2)
    | _, _, _ => (none, old)

theorem compactRound_sound (old : Store) (domain live reset d l r : ℕ)
    (closed : old.tables.Closed digitWidth)
    (domainValid : domain ≤ old.tables.maxRef 10)
    (liveValid : live ≤ old.tables.maxRef 10)
    (resetValid : reset ≤ old.tables.maxRef 10)
    (pass : ((compactRound domain live reset).run old).1 = some (d, l, r)) :
    let next := ((compactRound domain live reset).run old).2
    next.Ready SetOp.union.memoSpec ∧
      d ≤ next.tables.maxRef 10 ∧ l ≤ next.tables.maxRef 10 ∧ r ≤ next.tables.maxRef 10 ∧
      (∀ state : Context, next.tables.eval d state = old.tables.eval domain state) ∧
      (∀ state : Context, next.tables.eval l state = old.tables.eval live state) ∧
      (∀ state : Context, next.tables.eval r state = old.tables.eval reset state) := by
  simp only [compactRound, StateT.run] at pass ⊢
  cases h : ((compactRoots [domain, live, reset]).run old).1 with
  | none => simp [StateT.run] at h; simp_all
  | some maps =>
    have sound := compactRoots_sound old [domain, live, reset] maps closed h
    simp only [StateT.run] at h sound
    rw [h] at pass ⊢
    cases hd : Tables.remapRef maps 10 domain <;>
      cases hl : Tables.remapRef maps 10 live <;>
      cases hr : Tables.remapRef maps 10 reset <;>
      simp [hd, hl, hr] at pass ⊢
    obtain ⟨rfl, rfl, rfl⟩ := pass
    obtain ⟨dv, de⟩ := sound.2 _ _ domainValid hd
    obtain ⟨lv, le⟩ := sound.2 _ _ liveValid hl
    obtain ⟨rv, re⟩ := sound.2 _ _ resetValid hr
    exact ⟨sound.1, dv, lv, rv, de, le, re⟩

def restrictedResetStep (domain reset : ℕ) : StateM Store ℕ := fun store =>
  let closer := (preRestricted domain reset).run store
  (apply .union reset closer.1).run closer.2

theorem restrictedResetStep_sound (store : Store) (domain reset : ℕ)
    (ready : store.Ready SetOp.union.memoSpec)
    (domainValid : domain ≤ store.tables.maxRef 10)
    (resetValid : reset ≤ store.tables.maxRef 10) :
    ResultSound store SetOp.union.memoSpec 10 (resetStepMeaning store.tables domain reset)
      ((restrictedResetStep domain reset).run store) := by
  let closer := (preRestricted domain reset).run store
  have move := preRestricted_sound domain reset store ready domainValid resetValid
  have union := apply_sound .union reset closer.1 closer.2 move.ready.layers move.ready.indices
    move.ready.indexSound move.ready.closed (Nat.le_trans resetValid (move.growth.bounds 10))
    move.valid
  exact resetStep_result_sound store domain reset closer _ ready.closed resetValid move union

def restrictedRound (advanceLive : Bool) (domain live reset : ℕ) :
    StateM Store (Option (ℕ × ℕ × ℕ)) := fun store =>
  let liveStep := if advanceLive then (preRestricted domain live).run store else (live, store)
  let resetStep := (restrictedResetStep domain reset).run liveStep.2
  (compactRound domain liveStep.1 resetStep.1).run resetStep.2

attribute [local irreducible] preRestricted restrictedResetStep compactRound

set_option maxRecDepth 4096 in
theorem restrictedRound_sound (store : Store) (advanceLive : Bool)
    (domain live reset d l r : ℕ)
    (ready : store.Ready SetOp.union.memoSpec)
    (domainValid : domain ≤ store.tables.maxRef 10)
    (liveValid : live ≤ store.tables.maxRef 10)
    (resetValid : reset ≤ store.tables.maxRef 10)
    (pass : ((restrictedRound advanceLive domain live reset).run store).1 = some (d, l, r)) :
    let next := ((restrictedRound advanceLive domain live reset).run store).2
    next.Ready SetOp.union.memoSpec ∧
      d ≤ next.tables.maxRef 10 ∧ l ≤ next.tables.maxRef 10 ∧ r ≤ next.tables.maxRef 10 ∧
      (∀ s : Context, next.tables.eval d s = store.tables.eval domain s) ∧
      (∀ s : Context, next.tables.eval l s =
        if advanceLive then predecessorMeaning store.tables domain live s else store.tables.eval live s) ∧
      (∀ s : Context, next.tables.eval r s = resetStepMeaning store.tables domain reset s) := by
  generalize equation : (restrictedRound advanceLive domain live reset).run store =
    outcome at pass ⊢
  change (let liveStep := if advanceLive then (preRestricted domain live).run store else (live, store)
    let resetStep := (restrictedResetStep domain reset).run liveStep.2
    (compactRound domain liveStep.1 resetStep.1).run resetStep.2) = outcome at equation
  generalize eqLive : (if advanceLive then (preRestricted domain live).run store else (live, store)) =
    liveStep at equation
  have liveSound : ResultSound store SetOp.union.memoSpec 10 (fun s : Context =>
      if advanceLive then predecessorMeaning store.tables domain live s else store.tables.eval live s)
      liveStep := by
    rw [← eqLive]
    cases advanceLive
    · exact ⟨ready, TablesGrow.refl _, liveValid, fun _ => rfl⟩
    · exact preRestricted_sound domain live store ready domainValid liveValid
  have domainHere := Nat.le_trans domainValid (liveSound.growth.bounds 10)
  have resetHere := Nat.le_trans resetValid (liveSound.growth.bounds 10)
  dsimp only at equation
  generalize eqReset : (restrictedResetStep domain reset).run liveStep.2 = resetStep at equation
  have resetSound := restrictedResetStep_sound liveStep.2 domain reset liveSound.ready
    domainHere resetHere
  rw [eqReset] at resetSound
  have accepted : ((compactRound domain liveStep.1 resetStep.1).run resetStep.2).1 =
      some (d, l, r) := by rw [equation]; exact pass
  have compact := compactRound_sound resetStep.2 domain liveStep.1 resetStep.1 d l r
    resetSound.ready.closed (Nat.le_trans domainHere (resetSound.growth.bounds 10))
    (Nat.le_trans liveSound.valid (resetSound.growth.bounds 10)) resetSound.valid accepted
  rw [equation] at compact
  obtain ⟨readyNext, dValid, lValid, rValid, dEval, lEval, rEval⟩ := compact
  refine ⟨readyNext, dValid, lValid, rValid, fun s => (dEval s).trans ?_,
    fun s => (lEval s).trans ?_, fun s => (rEval s).trans ((resetSound.eval s).trans ?_)⟩
  · exact (liveSound.growth.trans resetSound.growth).eval ready.closed 10 domain domainValid s
  · exact (resetSound.growth.eval liveSound.ready.closed 10 liveStep.1 liveSound.valid s).trans
      (liveSound.eval s)
  · unfold resetStepMeaning predecessorMeaning
    rw [liveSound.growth.eval ready.closed 10 reset resetValid s,
      liveSound.growth.eval ready.closed 10 domain domainValid s]
    exact congrArg (fun x => store.tables.eval reset s || (store.tables.eval domain s && x))
      (List.any_congr rfl fun chosen =>
        liveSound.growth.pullMeaning ready.closed 10 reset resetValid chosen s)

/-- Replay a schedule using any round implementation with the prescribed semantics. -/
def restrictedRoundsWith (step : Bool → ℕ → ℕ → ℕ →
    StateM Store (Option (ℕ × ℕ × ℕ))) : List Bool → ℕ → ℕ → ℕ →
    StateM Store (Option (ℕ × ℕ × ℕ))
  | [], domain, live, reset => pure (some (domain, live, reset))
  | advanceLive :: rest, domain, live, reset => fun store =>
    let result := (step advanceLive domain live reset).run store
    match result.1 with
    | none => (none, result.2)
    | some (d, l, r) => (restrictedRoundsWith step rest d l r).run result.2

def restrictedRounds := restrictedRoundsWith restrictedRound

structure LevelsAt (store : Store) (domain live reset : ℕ)
    (reachable liveSet resetSet : Context → Prop) : Prop where
  ready : store.Ready SetOp.union.memoSpec
  domainValid : domain ≤ store.tables.maxRef 10
  liveValid : live ≤ store.tables.maxRef 10
  resetValid : reset ≤ store.tables.maxRef 10
  domainEval : ∀ s : Context, store.tables.eval domain s = true ↔ reachable s
  liveEval : ∀ s : Context, store.tables.eval live s = true ↔ liveSet s
  resetEval : ∀ s : Context, store.tables.eval reset s = true ↔ resetSet s

def RestrictedRoundSound
    (step : Bool → ℕ → ℕ → ℕ → StateM Store (Option (ℕ × ℕ × ℕ))) : Prop :=
  ∀ (store : Store) (advanceLive : Bool) (domain live reset d l r : ℕ),
    store.Ready SetOp.union.memoSpec →
    domain ≤ store.tables.maxRef 10 → live ≤ store.tables.maxRef 10 →
    reset ≤ store.tables.maxRef 10 →
    ((step advanceLive domain live reset).run store).1 = some (d, l, r) →
    let next := ((step advanceLive domain live reset).run store).2
    next.Ready SetOp.union.memoSpec ∧
      d ≤ next.tables.maxRef 10 ∧ l ≤ next.tables.maxRef 10 ∧ r ≤ next.tables.maxRef 10 ∧
      (∀ s : Context, next.tables.eval d s = store.tables.eval domain s) ∧
      (∀ s : Context, next.tables.eval l s =
        if advanceLive then predecessorMeaning store.tables domain live s else store.tables.eval live s) ∧
      (∀ s : Context, next.tables.eval r s = resetStepMeaning store.tables domain reset s)

theorem restrictedRoundsWith_sound
    (roundStep : Bool → ℕ → ℕ → ℕ → StateM Store (Option (ℕ × ℕ × ℕ)))
    (stepSound : RestrictedRoundSound roundStep) (rounds : List Bool) (store : Store)
    (domain live reset d l r : ℕ) {reachable liveBase resetBase : Context → Prop}
    (m n : ℕ)
    (start : LevelsAt store domain live reset reachable
      (levelMeaning false reachable liveBase m) (levelMeaning true reachable resetBase n))
    (pass : ((restrictedRoundsWith roundStep rounds domain live reset).run store).1 = some (d, l, r)) :
    LevelsAt ((restrictedRoundsWith roundStep rounds domain live reset).run store).2 d l r reachable
      (levelMeaning false reachable liveBase (m + rounds.count true))
      (levelMeaning true reachable resetBase (n + rounds.length)) := by
  induction rounds generalizing store domain live reset m n with
  | nil =>
    change some (domain, live, reset) = some (d, l, r) at pass
    simp only [Option.some.injEq, Prod.mk.injEq] at pass
    obtain ⟨rfl, rfl, rfl⟩ := pass
    have same : ((restrictedRoundsWith roundStep [] domain live reset).run store).2 = store := rfl
    rw [same]
    simpa only [List.count_nil, List.length_nil, Nat.add_zero] using start
  | cons advanceLive rest ih =>
    simp only [restrictedRoundsWith, StateT.run] at pass ⊢
    have sound := stepSound store advanceLive domain live reset
    simp only [StateT.run] at sound
    generalize (roundStep advanceLive domain live reset) store = step at pass ⊢ sound
    obtain ⟨outcome, next⟩ := step
    cases outcome with
    | none => contradiction
    | some roots =>
      obtain ⟨d', l', r'⟩ := roots
      obtain ⟨ready, dValid, lValid, rValid, dEval, lEval, rEval⟩ :=
        sound d' l' r' start.ready start.domainValid start.liveValid start.resetValid rfl
      let m' := if advanceLive then m + 1 else m
      have middle : LevelsAt next d' l' r' reachable
          (levelMeaning false reachable liveBase m') (levelMeaning true reachable resetBase (n + 1)) := by
        refine ⟨ready, dValid, lValid, rValid, fun s => ?_, fun s => ?_, fun s => ?_⟩
        · rw [dEval s]; exact start.domainEval s
        · rw [lEval s]
          cases advanceLive
          · exact start.liveEval s
          · rw [if_pos rfl, predecessorMeaning_iff]
            simp only [m', if_pos rfl, levelMeaning, Bool.false_eq_true, false_and, false_or,
              start.domainEval, start.liveEval]
        · rw [rEval s, resetStepMeaning_iff]
          simp only [levelMeaning, true_and, start.domainEval, start.resetEval]
      have result := ih next d' l' r' m' (n + 1) middle pass
      have liveLength : m' + rest.count true = m + (advanceLive :: rest).count true := by
        cases advanceLive <;> simp [m'] <;> omega
      have resetLength : n + 1 + rest.length = n + (advanceLive :: rest).length := by simp; omega
      simp only [liveLength, resetLength] at result
      exact result

theorem restrictedRoundsWith_inclusion
    (roundStep : Bool → ℕ → ℕ → ℕ → StateM Store (Option (ℕ × ℕ × ℕ)))
    (stepSound : RestrictedRoundSound roundStep) (store : Store) (domain live reset d l r : ℕ)
    {reachable : Context → Prop}
    (start : LevelsAt store domain live reset reachable reachable (· = zeroFields 10))
    (pass : ((restrictedRoundsWith roundStep (List.replicate 10 true ++ List.replicate 15 false)
      domain live reset).run store).1 = some (d, l, r))
    (empty : ((apply .difference l r).run
      ((restrictedRoundsWith roundStep (List.replicate 10 true ++ List.replicate 15 false)
        domain live reset).run store).2).1 = 0) :
    ∀ state, levelMeaning false reachable reachable 10 state →
      levelMeaning true reachable (· = zeroFields 10) 25 state := by
  let schedule := List.replicate 10 true ++ List.replicate 15 false
  let result := (restrictedRoundsWith roundStep schedule domain live reset).run store
  have final := restrictedRoundsWith_sound roundStep stepSound schedule store domain live reset d l r 0 0 start pass
  have count : 0 + schedule.count true = 10 := by decide
  have length : 0 + schedule.length = 25 := by decide
  rw [count, length] at final
  have diff := apply_sound .difference l r result.2 final.ready.layers final.ready.indices
    final.ready.indexSound final.ready.closed final.liveValid final.resetValid
  intro state member
  exact (final.resetEval state).mp (difference_zero_imp diff empty state
    ((final.liveEval state).mpr member))

theorem restrictedRounds_sound (rounds : List Bool) (store : Store)
    (domain live reset d l r : ℕ) {reachable liveBase resetBase : Context → Prop}
    (m n : ℕ)
    (start : LevelsAt store domain live reset reachable
      (levelMeaning false reachable liveBase m) (levelMeaning true reachable resetBase n))
    (pass : ((restrictedRounds rounds domain live reset).run store).1 = some (d, l, r)) :
    LevelsAt ((restrictedRounds rounds domain live reset).run store).2 d l r reachable
      (levelMeaning false reachable liveBase (m + rounds.count true))
      (levelMeaning true reachable resetBase (n + rounds.length)) :=
  restrictedRoundsWith_sound restrictedRound restrictedRound_sound rounds store domain live reset d l r m n start pass

theorem restrictedRounds_inclusion (store : Store) (domain live reset d l r : ℕ)
    {reachable : Context → Prop}
    (start : LevelsAt store domain live reset reachable reachable (· = zeroFields 10))
    (pass : ((restrictedRounds (List.replicate 10 true ++ List.replicate 15 false)
      domain live reset).run store).1 = some (d, l, r))
    (empty : ((apply .difference l r).run
      ((restrictedRounds (List.replicate 10 true ++ List.replicate 15 false)
        domain live reset).run store).2).1 = 0) :
    ∀ state, levelMeaning false reachable reachable 10 state →
      levelMeaning true reachable (· = zeroFields 10) 25 state :=
  restrictedRoundsWith_inclusion restrictedRound restrictedRound_sound store domain live reset d l r start pass empty

attribute [local irreducible] restrictedRound restrictedRounds

def verifyRestrictedStart (reachable : ℕ) : StateM Store (Option ℕ) := fun store =>
  let allStates := (seed false 10).run store
  let reset := (seed true 10).run allStates.2
  let missing := (apply .difference reset.1 reachable).run reset.2
  if missing.1 = 0 then
    let outside := (apply .difference allStates.1 reachable).run missing.2
    let escape := (preRestricted reachable outside.1).run { outside.2 with memo := {} }
    if escape.1 = 0 then (some reset.1, escape.2) else (none, escape.2)
  else (none, missing.2)

theorem verifyRestrictedStart_sound (store : Store) (reachable resetId : ℕ)
    (ready : store.Ready SetOp.union.memoSpec) (rootValid : reachable ≤ store.tables.maxRef 10)
    (pass : ((verifyRestrictedStart reachable).run store).1 = some resetId) :
    let next := ((verifyRestrictedStart reachable).run store).2
    next.Ready SetOp.union.memoSpec ∧ TablesGrow store.tables next.tables ∧
    reachable ≤ next.tables.maxRef 10 ∧ resetId ≤ next.tables.maxRef 10 ∧
    (∀ state, next.tables.eval resetId state = seedMeaning true 10 state) ∧
    store.tables.eval reachable (zeroFields 10) = true ∧
    ∀ chosen (source dest : Fields digitWidth 10), move (digitFieldMap chosen) source = some dest →
      store.tables.eval reachable source = true → store.tables.eval reachable dest = true := by
  have equation : (verifyRestrictedStart reachable).run store =
      (let allStates := (seed false 10).run store
       let reset := (seed true 10).run allStates.2
       let missing := (apply .difference reset.1 reachable).run reset.2
       let outside := (apply .difference allStates.1 reachable).run missing.2
       let escape := (preRestricted reachable outside.1).run { outside.2 with memo := {} }
       if missing.1 = 0 then
         if escape.1 = 0 then (some reset.1, escape.2) else (none, escape.2)
       else (none, missing.2)) := rfl
  dsimp only at equation
  have allSpec := seed_sound false 10 store (Nat.le_refl _) ready
  generalize (seed false 10).run store = allStates at equation allSpec
  have resetSpec := seed_sound true 10 allStates.2 (Nat.le_refl _) allSpec.ready
  generalize (seed true 10).run allStates.2 = reset at equation resetSpec
  have throughReset := allSpec.growth.trans resetSpec.growth
  have rootInReset := Nat.le_trans rootValid (throughReset.bounds 10)
  have missSpec := apply_sound .difference reset.1 reachable reset.2 resetSpec.ready.layers
    resetSpec.ready.indices resetSpec.ready.indexSound resetSpec.ready.closed resetSpec.valid rootInReset
  generalize (apply .difference reset.1 reachable).run reset.2 = missing at equation missSpec
  have throughMissing := throughReset.trans missSpec.growth
  have allToMissing := resetSpec.growth.trans missSpec.growth
  have outSpec := apply_sound .difference allStates.1 reachable missing.2 missSpec.ready.layers
    missSpec.ready.indices missSpec.ready.indexSound missSpec.ready.closed
    (Nat.le_trans allSpec.valid (allToMissing.bounds 10))
    (Nat.le_trans rootValid (throughMissing.bounds 10))
  generalize (apply .difference allStates.1 reachable).run missing.2 = outside at equation outSpec
  have throughOutside := throughMissing.trans outSpec.growth
  have rootInOutside := Nat.le_trans rootValid (throughOutside.bounds 10)
  let clean : Store := { outside.2 with memo := {} }
  have cleanReady : clean.Ready SetOp.union.memoSpec :=
    ⟨outSpec.ready.layers, outSpec.ready.indices, outSpec.ready.indexSound, outSpec.ready.closed,
      Store.memo_empty outside.2 SetOp.union.memoSpec⟩
  have escSpec := preRestricted_sound reachable outside.1 clean cleanReady rootInOutside outSpec.valid
  generalize he : (preRestricted reachable outside.1).run clean = escape at equation escSpec
  have noneMissing : missing.1 = 0 := by
    by_cases h : missing.1 = 0
    · exact h
    · rw [equation, if_neg h] at pass
      contradiction
  have noneEscape : escape.1 = 0 := by
    by_cases h : escape.1 = 0
    · exact h
    · rw [equation, if_pos noneMissing, if_neg h] at pass
      contradiction
  rw [equation, if_pos noneMissing, if_pos noneEscape] at pass
  have resetEq : reset.1 = resetId := Option.some.inj pass
  subst resetId
  have throughEscape := throughOutside.trans escSpec.growth
  have resetToEscape := (missSpec.growth.trans outSpec.growth).trans escSpec.growth
  dsimp only
  rw [equation, if_pos noneMissing, if_pos noneEscape]
  refine ⟨escSpec.ready, throughEscape, Nat.le_trans rootValid (throughEscape.bounds 10),
    Nat.le_trans resetSpec.valid (resetToEscape.bounds 10), ?_, ?_, ?_⟩
  · intro state
    exact (resetToEscape.eval resetSpec.ready.closed 10 reset.1 resetSpec.valid state).trans (resetSpec.eval state)
  · exact reset_member_of_empty_difference reachable reset.1 missSpec noneMissing
      resetSpec.eval throughReset ready.closed rootValid
  · intro chosen source dest step member
    have complement (s : Context) :
        clean.tables.eval outside.1 s = !clean.tables.eval reachable s := by
      have allTrue := (allToMissing.eval allSpec.ready.closed 10 allStates.1 allSpec.valid s).trans
        ((allSpec.eval s).trans (seedMeaning_all 10 s))
      have keep := outSpec.growth.eval missSpec.ready.closed 10 reachable
        (Nat.le_trans rootValid (throughMissing.bounds 10)) s
      change outside.2.tables.eval outside.1 s = !outside.2.tables.eval reachable s
      rw [outSpec.eval s, keep]
      simp [combineMeaning, SetOp.eval, allTrue]
    have empty : ((preRestricted reachable outside.1).run clean).1 = 0 := by
      rw [he]; exact noneEscape
    have result := closed_of_restricted_escape clean reachable outside.1 complement cleanReady
      rootInOutside outSpec.valid empty chosen source dest step
      ((throughOutside.eval ready.closed 10 reachable rootValid source).trans member)
    exact (throughOutside.eval ready.closed 10 reachable rootValid dest).symm.trans result

def finishRestrictedWith
    (roundStep : Bool → ℕ → ℕ → ℕ → StateM Store (Option (ℕ × ℕ × ℕ))) (domain initialReset : ℕ) : StateM Store Bool := fun store =>
  let compact := (compactRound domain domain initialReset).run store
  match compact.1 with
  | none => (false, compact.2)
  | some (d, l, r) =>
    let rounds := (restrictedRoundsWith roundStep (List.replicate 10 true ++ List.replicate 15 false)
      d l r).run compact.2
    match rounds.1 with
    | none => (false, rounds.2)
    | some (_, l', r') =>
      let diff := (apply .difference l' r').run rounds.2
      (diff.1 == 0, diff.2)

/-- Replay the bounded reset certificate with restricted preimages and compaction. -/
def verifyRestrictedWith
    (roundStep : Bool → ℕ → ℕ → ℕ → StateM Store (Option (ℕ × ℕ × ℕ))) (domain : ℕ) : StateM Store Bool := fun store =>
  let start := (verifyRestrictedStart domain).run store
  match start.1 with
  | none => (false, start.2)
  | some initialReset => (finishRestrictedWith roundStep domain initialReset).run start.2

private theorem finishRestrictedWith_sound
    (roundStep : Bool → ℕ → ℕ → ℕ → StateM Store (Option (ℕ × ℕ × ℕ)))
    (stepSound : RestrictedRoundSound roundStep) (store : Store) (domain initialReset : ℕ)
    (ready : store.Ready SetOp.union.memoSpec)
    (domainValid : domain ≤ store.tables.maxRef 10)
    (resetValid : initialReset ≤ store.tables.maxRef 10)
    (resetEval : ∀ s : Context, store.tables.eval initialReset s = seedMeaning true 10 s)
    (accepted : ((finishRestrictedWith roundStep domain initialReset).run store).1 = true) :
    ∀ state, levelMeaning false (fun s => store.tables.eval domain s = true)
      (fun s => store.tables.eval domain s = true) 10 state →
      levelMeaning true (fun s => store.tables.eval domain s = true) (· = zeroFields 10) 25 state := by
  simp only [finishRestrictedWith, StateT.run] at accepted
  have sound := fun d l r => compactRound_sound store domain domain initialReset d l r
    ready.closed domainValid domainValid resetValid
  simp only [StateT.run] at sound
  generalize (compactRound domain domain initialReset) store = compact at accepted sound
  obtain ⟨roots, small⟩ := compact
  cases roots with
  | none => contradiction
  | some roots =>
    obtain ⟨d, l, r⟩ := roots
    dsimp only at accepted
    obtain ⟨smallReady, dv, lv, rv, de, le, re⟩ := sound d l r rfl
    have atStart : LevelsAt small d l r (fun s => store.tables.eval domain s = true)
        (fun s => store.tables.eval domain s = true) (· = zeroFields 10) := by
      refine ⟨smallReady, dv, lv, rv, fun s => ?_, fun s => ?_, fun s => ?_⟩
      · rw [de s]
      · rw [le s]
      · rw [re s, resetEval s]; exact seedMeaning_reset 10 s
    have inclusion := fun d' l' r' => restrictedRoundsWith_inclusion roundStep stepSound small d l r d' l' r' atStart
    simp only [StateT.run] at inclusion
    generalize (restrictedRoundsWith roundStep (List.replicate 10 true ++ List.replicate 15 false)
      d l r) small = final at accepted inclusion
    obtain ⟨roots, finalStore⟩ := final
    cases roots with
    | none => contradiction
    | some roots =>
      obtain ⟨d', l', r'⟩ := roots
      dsimp only at accepted
      exact inclusion d' l' r' rfl (beq_iff_eq.mp accepted)

attribute [local irreducible] verifyRestrictedStart finishRestrictedWith

theorem verifyRestrictedWith_sound
    (roundStep : Bool → ℕ → ℕ → ℕ → StateM Store (Option (ℕ × ℕ × ℕ)))
    (stepSound : RestrictedRoundSound roundStep) (store : Store) (domain : ℕ)
    (ready : store.Ready SetOp.union.memoSpec) (valid : domain ≤ store.tables.maxRef 10)
    (accepted : ((verifyRestrictedWith roundStep domain).run store).1 = true) :
    VerifiedReset (fun s => store.tables.eval domain s = true) := by
  simp only [verifyRestrictedWith, StateT.run] at accepted
  have initialized := fun reset => verifyRestrictedStart_sound store domain reset ready valid
  simp only [StateT.run] at initialized
  generalize (verifyRestrictedStart domain) store = start at accepted initialized
  obtain ⟨root, next⟩ := start
  cases root with
  | none => contradiction
  | some initialReset =>
    obtain ⟨nextReady, growth, domainValid, resetValid, resetEval, member, closed⟩ :=
      initialized initialReset rfl
    have finish := finishRestrictedWith_sound roundStep stepSound next domain initialReset nextReady domainValid
      resetValid resetEval accepted
    have agrees (s : Context) :
        next.tables.eval domain s = true ↔ store.tables.eval domain s = true := by
      rw [growth.eval ready.closed 10 domain valid s]
    exact ⟨member, closed, fun state live =>
      (levelMeaning_congr true agrees (fun _ => Iff.rfl) 25 state).mp
        (finish state ((levelMeaning_congr false agrees agrees 10 state).mpr live))⟩

def finishRestricted := finishRestrictedWith restrictedRound

def verifyRestricted := verifyRestrictedWith restrictedRound

theorem verifyRestricted_sound (store : Store) (domain : ℕ)
    (ready : store.Ready SetOp.union.memoSpec) (valid : domain ≤ store.tables.maxRef 10)
    (accepted : ((verifyRestricted domain).run store).1 = true) :
    VerifiedReset (fun s => store.tables.eval domain s = true) :=
  verifyRestrictedWith_sound restrictedRound restrictedRound_sound store domain ready valid accepted

def checkTables (tables : Tables) (root : ℕ) : Bool :=
  if tables.size = 10 ∧ root ≤ tables.maxRef 10 then
    closedCheck tables && ((verify root).run (Store.ofTables tables)).1
  else false

theorem checkTables_sound (tables : Tables) (root : ℕ) (pass : checkTables tables root = true) :
    VerifiedReset (fun state => tables.eval root state = true) := by
  unfold checkTables at pass
  by_cases valid : tables.size = 10 ∧ root ≤ tables.maxRef 10
  · simp only [if_pos valid, Bool.and_eq_true] at pass
    let store := Store.ofTables tables
    have ready : store.Ready SetOp.union.memoSpec := by
      refine ⟨?_, ?_, Store.ofTables_index_sound tables, closedCheck_sound tables pass.1, ?_⟩
      · exact Nat.le_of_eq valid.1.symm
      · simp [store, Store.ofTables, valid.1]
      · intro depth left right result hit
        simp [store, Store.ofTables] at hit
    exact verify_sound store root ready valid.2 pass.2
  · simp [valid] at pass

def checkTablesRestrictedWith
    (roundStep : Bool → ℕ → ℕ → ℕ → StateM Store (Option (ℕ × ℕ × ℕ))) (tables : Tables) (root : ℕ) : Bool :=
  if tables.size = 10 ∧ root ≤ tables.maxRef 10 then
    closedCheck tables && ((verifyRestrictedWith roundStep root).run (Store.ofTables tables)).1
  else false

theorem checkTablesRestrictedWith_sound
    (roundStep : Bool → ℕ → ℕ → ℕ → StateM Store (Option (ℕ × ℕ × ℕ)))
    (stepSound : RestrictedRoundSound roundStep) (tables : Tables) (root : ℕ) (pass : checkTablesRestrictedWith roundStep tables root = true) :
    VerifiedReset (fun state => tables.eval root state = true) := by
  unfold checkTablesRestrictedWith at pass
  by_cases valid : tables.size = 10 ∧ root ≤ tables.maxRef 10
  · simp only [if_pos valid, Bool.and_eq_true] at pass
    let store := Store.ofTables tables
    have ready : store.Ready SetOp.union.memoSpec := by
      refine ⟨?_, ?_, Store.ofTables_index_sound tables, closedCheck_sound tables pass.1, ?_⟩
      · exact Nat.le_of_eq valid.1.symm
      · simp [store, Store.ofTables, valid.1]
      · intro depth left right result hit
        simp [store, Store.ofTables] at hit
    exact verifyRestrictedWith_sound roundStep stepSound store root ready valid.2 pass.2
  · simp [valid] at pass

def checkTablesRestricted := checkTablesRestrictedWith restrictedRound

theorem checkTablesRestricted_sound (tables : Tables) (root : ℕ) (pass : checkTablesRestricted tables root = true) :
    VerifiedReset (fun state => tables.eval root state = true) :=
  checkTablesRestrictedWith_sound restrictedRound restrictedRound_sound tables root pass

def check (bytes : ByteArray) : Bool :=
  match decodeCertificate bytes with
  | none => false
  | some (tables, root) => checkTables tables root

theorem check_sound (bytes : ByteArray) (pass : check bytes = true) :
    ∃ tables root, decodeCertificate bytes = some (tables, root) ∧
      VerifiedReset (fun state => tables.eval root state = true) := by
  unfold check at pass
  cases decoded : decodeCertificate bytes with
  | none => simp [decoded] at pass
  | some pair =>
    obtain ⟨tables, root⟩ := pair
    rw [decoded] at pass
    exact ⟨tables, root, rfl, checkTables_sound tables root pass⟩

end Replay
end DiagramPreimage
