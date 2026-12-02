import CertificateReset

namespace ResetBoxes

open DiagramPreimage DiagramPreimage.Replay

abbrev Box := ∀ n, Fin (digitWidth n) → Bool

def accepts (box : Box) : {n : Nat} → Fields digitWidth n → Bool
  | 0, _ => true
  | n + 1, state => box n state.1 && accepts box state.2

def pull (digit : Fin 10) (box : Box) : Box := fun n input =>
  ((digitFieldMap digit n input).map (box n)).getD false

theorem accepts_pull (digit : Fin 10) (box : Box) {n : Nat} (state : Fields digitWidth n) :
    accepts (pull digit box) state =
      ((move (digitFieldMap digit) state).map (accepts box)).getD false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨head, tail⟩ := state
    simp only [accepts, pull, move]
    cases transition : digitFieldMap digit n head with
    | none => simp
    | some next =>
      rw [ih]
      cases move (digitFieldMap digit) tail <;> first | rfl | simp

def zeroBox : Box := fun n input => input.val == (if n = 0 then 1 else 0)

theorem accepts_zero (n : Nat) (state : Fields digitWidth n) :
    accepts zeroBox state = true ↔ state = zeroFields n := by
  have meaning : accepts zeroBox state = seedMeaning true n state := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨head, tail⟩ := state
      simp only [accepts, zeroBox, seedMeaning, Bool.not_true, Bool.false_or, ih]
  rw [meaning]
  exact seedMeaning_reset n state

def forWord : List (Fin 10) → Box
  | [] => zeroBox
  | digit :: tail => pull digit (forWord tail)

/-- One word's reset preimage is a product of independent constraints on its fields. -/
theorem accepts_forWord (word : List (Fin 10)) (state : Context) :
    accepts (forWord word) state = true ↔
      CertificateReset.follow word state = some (zeroFields 10) := by
  induction word generalizing state with
  | nil => simpa [forWord, CertificateReset.follow] using accepts_zero 10 state
  | cons digit rest ih =>
    rw [forWord, accepts_pull]
    cases step : move (digitFieldMap digit) state with
    | none => simp [CertificateReset.follow, step]
    | some next => simpa [CertificateReset.follow, step] using ih next

theorem accepts_congr_below (left right : Box) (n : Nat)
    (agree : ∀ i < n, ∀ field, left i field = right i field)
    (state : Fields digitWidth n) :
    accepts left state = accepts right state := by
  induction n with
  | zero => rfl
  | succ depth ih =>
    obtain ⟨head, tail⟩ := state
    simp only [accepts]
    rw [agree depth (Nat.lt_succ_self _) head, ih (fun i hi => agree i (by omega)) tail]

/-- Merge products that agree away from a single coordinate. -/
def mergeAt (coordinate : Nat) (left right : Box) : Box := fun n field =>
  if n = coordinate then left n field || right n field else left n field

theorem accepts_mergeAt (coordinate : Nat) (left right : Box) (n : Nat)
    (agree : ∀ i < n, i ≠ coordinate → ∀ field, left i field = right i field)
    (state : Fields digitWidth n) :
    accepts (mergeAt coordinate left right) state =
      (accepts left state || accepts right state) := by
  induction n with
  | zero => rfl
  | succ depth ih =>
    obtain ⟨head, tail⟩ := state
    simp only [accepts]
    by_cases atCoordinate : depth = coordinate
    · have children := accepts_congr_below left right depth
        (fun i hi => agree i (by omega) (by omega)) tail
      have merged := accepts_congr_below (mergeAt coordinate left right) left depth
        (fun i hi field => if_neg (by omega)) tail
      simp only [mergeAt, if_pos atCoordinate, merged, ← children]
      exact Bool.and_or_distrib_right _ _ _
    · have same := agree depth (Nat.lt_succ_self _) atCoordinate head
      simp only [mergeAt, if_neg atCoordinate, ← same, ih (fun i hi => agree i (by omega)) tail]
      exact Bool.and_or_distrib_left _ _ _

def checkMerge (coordinate : Nat) (left right : Box) (n : Nat) : Bool :=
  (List.range n).all fun i => i == coordinate ||
    (List.finRange (digitWidth i)).all fun field => left i field == right i field

theorem checkMerge_sound (coordinate : Nat) (left right : Box) (n : Nat)
    (pass : checkMerge coordinate left right n = true) (state : Fields digitWidth n) :
    accepts (mergeAt coordinate left right) state =
      (accepts left state || accepts right state) := by
  apply accepts_mergeAt
  intro i within other field
  have layer := (List.all_eq_true.mp pass) i (List.mem_range.mpr within)
  simp only [Bool.or_eq_true, beq_iff_eq, other, false_or] at layer
  exact beq_iff_eq.mp ((List.all_eq_true.mp layer) field (List.mem_finRange field))

structure MergeStep where
  coordinate : Nat
  left : Nat
  right : Nat

/-- Decode triples starting at the index of the first new box. -/
def decodeMergeSteps (next : Nat) (tokens : List Nat) : Option (List MergeStep) :=
  go next tokens []
where
  go (next : Nat) (tokens : List Nat) (steps : List MergeStep) : Option (List MergeStep) :=
    match tokens with
    | [] => some steps.reverse
    | coordinate :: left :: right :: rest =>
      if coordinate < 10 && 0 < left && left ≤ next && 0 < right && right ≤ next then
        go (next + 1) rest (⟨coordinate, next - left, next - right⟩ :: steps)
      else none
    | _ => none

abbrev BoxRows := Array (Array Bool)

def BoxRows.row (rows : BoxRows) (index : Nat) : Array Bool := rows[index]?.getD #[]

def BoxRows.view (rows : BoxRows) : Box := fun i field =>
  ((rows.row i)[field.val]?).getD false

/-- Forget coordinates already read by a cover traversal. -/
def BoxRows.project (rows : BoxRows) (depth : Nat) : BoxRows :=
  rows.extract 0 depth

theorem BoxRows.project_accepts (rows : BoxRows) (depth : Nat)
    (state : Fields digitWidth depth) :
    accepts (rows.project depth).view state = accepts rows.view state := by
  apply accepts_congr_below
  intro i within field
  by_cases inRows : i < rows.size <;>
    simp [BoxRows.project, BoxRows.view, BoxRows.row, within, inRows]

theorem project_cover_iff (boxes : List BoxRows) (depth : Nat) (state : Fields digitWidth depth) :
    (∃ box ∈ boxes.map (·.project depth), accepts box.view state = true) ↔
      ∃ box ∈ boxes, accepts box.view state = true := by
  constructor
  · rintro ⟨projected, member, accepted⟩
    obtain ⟨box, recorded, rfl⟩ := List.mem_map.mp member
    exact ⟨box, recorded, (box.project_accepts depth state) ▸ accepted⟩
  · rintro ⟨box, recorded, accepted⟩
    exact ⟨box.project depth, List.mem_map.mpr ⟨box, recorded, rfl⟩,
      (box.project_accepts depth state).trans accepted⟩

def materialize (box : Box) : BoxRows :=
  Array.ofFn fun i : Fin 10 => Array.ofFn fun field => box i field

theorem materialize_eq (box : Box) (i : Nat) (within : i < 10) (field : Fin (digitWidth i)) :
    (materialize box).view i field = box i field := by
  simp [materialize, BoxRows.view, BoxRows.row, getElem?_pos, within, field.isLt]

def mergeRows (coordinate : Nat) (left right : BoxRows) : BoxRows :=
  Array.ofFn fun i : Fin 10 =>
    if i.val = coordinate then Array.ofFn fun field => left.view i field || right.view i field
    else left.row i

theorem mergeRows_eq (coordinate : Nat) (left right : BoxRows) (i : Nat) (within : i < 10)
    (field : Fin (digitWidth i)) :
    (mergeRows coordinate left right).view i field = mergeAt coordinate left.view right.view i field := by
  by_cases atCoordinate : i = coordinate
  · subst coordinate
    simp [mergeRows, BoxRows.view, BoxRows.row, mergeAt, getElem?_pos, within, field.isLt]
  · simp [mergeRows, BoxRows.view, BoxRows.row, mergeAt, getElem?_pos, within, atCoordinate]

def checkMergeRows (coordinate : Nat) (left right : BoxRows) : Bool :=
  (List.range 10).all fun i => i == coordinate || left.row i == right.row i

def MergeStep.run (step : MergeStep) (boxes : Array BoxRows) : Option (Array BoxRows) := do
  let left ← boxes[step.left]?
  let right ← boxes[step.right]?
  if checkMergeRows step.coordinate left right then
    some (boxes.push (mergeRows step.coordinate left right))
  else none

def HasWitness (words : List (List (Fin 10))) (box : Box) : Prop :=
  ∀ state : Context, accepts box state = true →
    ∃ word ∈ words, accepts (forWord word) state = true

private theorem MergeStep.run_sound (step : MergeStep) (boxes result : Array BoxRows)
    (words : List (List (Fin 10)))
    (initial : ∀ box ∈ boxes, HasWitness words box.view)
    (pass : step.run boxes = some result) :
    ∀ box ∈ result, HasWitness words box.view := by
  unfold MergeStep.run at pass
  cases hl : boxes[step.left]? with
  | none => simp [hl] at pass
  | some left =>
    cases hr : boxes[step.right]? with
    | none => simp [hl, hr] at pass
    | some right =>
      simp only [hl, hr] at pass
      by_cases good : checkMergeRows step.coordinate left right = true
      · have resultEq :
            some (boxes.push (mergeRows step.coordinate left right)) = some result := by
          simpa [good] using pass
        cases resultEq
        intro box member
        rw [Array.mem_push] at member
        rcases member with old | rfl
        · exact initial box old
        · intro state accepted
          rw [accepts_congr_below _ _ 10 (mergeRows_eq _ _ _) state] at accepted
          have agree (i : Nat) (within : i < 10) (other : i ≠ step.coordinate) (field : Fin (digitWidth i)) :
              left.view i field = right.view i field := by
            have row := List.all_eq_true.mp good i (List.mem_range.mpr within)
            change (i == step.coordinate || left.row i == right.row i) = true at row
            rw [Bool.or_eq_true] at row
            rcases row with atCoordinate | equalRows
            · exact (other (beq_iff_eq.mp atCoordinate)).elim
            · simp [BoxRows.view, beq_iff_eq.mp equalRows]
          rw [accepts_mergeAt _ _ _ 10 agree state, Bool.or_eq_true] at accepted
          rcases accepted with acceptsLeft | acceptsRight
          · exact initial left (Array.mem_iff_getElem?.mpr ⟨step.left, hl⟩) state acceptsLeft
          · exact initial right (Array.mem_iff_getElem?.mpr ⟨step.right, hr⟩) state acceptsRight
      · simp [good] at pass

private def runMerges (steps : List MergeStep) (boxes : Array BoxRows) : Option (Array BoxRows) :=
  steps.foldlM (fun current step => step.run current) boxes

def initialBoxes (words : List (List (Fin 10))) : Array BoxRows :=
  words.toArray.map fun word => materialize (forWord word)

theorem initialBoxes_sound (words : List (List (Fin 10))) :
    ∀ box ∈ initialBoxes words, HasWitness words box.view := by
  intro box member state accepted
  obtain ⟨word, present, rfl⟩ := Array.mem_map.mp member
  rw [accepts_congr_below _ _ 10 (materialize_eq _) state] at accepted
  exact ⟨word, List.mem_toArray.mp present, accepted⟩

private theorem runMerges_sound (words : List (List (Fin 10))) (steps : List MergeStep)
    (start result : Array BoxRows) (witnesses : ∀ box ∈ start, HasWitness words box.view)
    (pass : runMerges steps start = some result) :
    ∀ box ∈ result, HasWitness words box.view := by
  induction steps generalizing start with
  | nil =>
    change some start = some result at pass
    cases pass
    exact witnesses
  | cons step rest ih =>
    change (step.run start >>= runMerges rest) = some result at pass
    cases transition : step.run start with
    | none => simp [transition] at pass
    | some next =>
      rw [transition] at pass
      exact ih next (step.run_sound start next words witnesses transition) pass

def replayMerges (words : List (List (Fin 10))) (steps : List MergeStep) : Option (Array BoxRows) :=
  runMerges steps (initialBoxes words)

theorem replayMerges_sound (words : List (List (Fin 10))) (steps : List MergeStep)
    (result : Array BoxRows) (pass : replayMerges words steps = some result) :
    ∀ box ∈ result, HasWitness words box.view :=
  runMerges_sound words steps _ result (initialBoxes_sound words) pass

/-- Each reference is relative to the actual size of the preceding checkpoint. -/
def replayMergeChunk (start : Array BoxRows) (tokens : List Nat) : Option (Array BoxRows) := do
  let steps ← decodeMergeSteps start.size tokens
  runMerges steps start

theorem replayMergeChunk_sound (words : List (List (Fin 10))) (start result : Array BoxRows)
    (tokens : List Nat) (witnesses : ∀ box ∈ start, HasWitness words box.view)
    (pass : replayMergeChunk start tokens = some result) :
    ∀ box ∈ result, HasWitness words box.view := by
  unfold replayMergeChunk at pass
  cases decoded : decodeMergeSteps start.size tokens with
  | none => simp [decoded] at pass
  | some steps =>
    exact runMerges_sound words steps start result witnesses (by simpa [decoded] using pass)

structure MergeChunk where
  firstIndex : Nat
  tokens : Unit → Option (List Nat)

def MergeChunk.run (chunk : MergeChunk) (start : Array BoxRows) : Option (Array BoxRows) := do
  if start.size != chunk.firstIndex then none
  else
    let tokens ← chunk.tokens ()
    replayMergeChunk start tokens

theorem MergeChunk.run_sound (chunk : MergeChunk) (words : List (List (Fin 10)))
    (start result : Array BoxRows) (witnesses : ∀ box ∈ start, HasWitness words box.view)
    (pass : chunk.run start = some result) :
    ∀ box ∈ result, HasWitness words box.view := by
  unfold MergeChunk.run at pass
  split at pass
  · contradiction
  cases decoded : chunk.tokens () with
  | none => simp [decoded] at pass
  | some tokens =>
    exact replayMergeChunk_sound words start result tokens witnesses (by simpa [decoded] using pass)

/-- Retrieve the boxes used by the final cover, rejecting any invalid index. -/
def selectBoxes (boxes : Array BoxRows) (indices : List Nat) : Option (List BoxRows) :=
  indices.mapM fun index => boxes[index]?

theorem selectBoxes_mem (boxes : Array BoxRows) (indices : List Nat) (selected : List BoxRows)
    (pass : selectBoxes boxes indices = some selected) : ∀ box ∈ selected, box ∈ boxes := by
  induction indices generalizing selected with
  | nil =>
    change some [] = some selected at pass
    cases pass
    simp
  | cons index rest ih =>
    simp only [selectBoxes, List.mapM_cons] at pass
    change (do
      let first ← boxes[index]?
      let tail ← selectBoxes boxes rest
      pure (first :: tail)) = some selected at pass
    cases found : boxes[index]? with
    | none => simp [found] at pass
    | some first =>
      cases tail : selectBoxes boxes rest with
      | none => simp [found, tail] at pass
      | some kept =>
        simp only [found, tail] at pass
        change some (first :: kept) = some selected at pass
        cases pass
        intro box member
        rcases List.mem_cons.mp member with rfl | inTail
        · exact Array.mem_iff_getElem?.mpr ⟨index, found⟩
        · exact ih kept tail box inTail

/-- At each live diagram edge, keep only boxes that accept its field. -/
def checkDiagramCover (tables : Tables) : Nat → Nat → List BoxRows → Bool
  | 0, root, boxes => root != 1 || !boxes.isEmpty
  | depth + 1, root, boxes =>
    root == 0 || (List.finRange (digitWidth depth)).all fun field =>
      let next := tables.child depth root field.val
      if next = 0 then true
      else checkDiagramCover tables depth next (boxes.filter fun box => box.view depth field)

theorem checkDiagramCover_sound (tables : Tables) (depth root : Nat) (boxes : List BoxRows)
    (pass : checkDiagramCover tables depth root boxes = true)
    (state : Fields digitWidth depth) (live : tables.eval root state = true) :
    ∃ box ∈ boxes, accepts box.view state = true := by
  induction depth generalizing root boxes with
  | zero =>
    have terminal : root = 1 := beq_iff_eq.mp live
    subst root
    cases boxes with
    | nil => simp [checkDiagramCover] at pass
    | cons box rest => exact ⟨box, by simp, rfl⟩
  | succ depth ih =>
    obtain ⟨head, tail⟩ := state
    have nonempty : root ≠ 0 := by
      intro empty
      rw [empty, tables.eval_zero (depth + 1) (head, tail)] at live
      contradiction
    rw [checkDiagramCover, Bool.or_eq_true] at pass
    have allFields := pass.resolve_left fun empty => nonempty (beq_iff_eq.mp empty)
    have tested := List.all_eq_true.mp allFields head (List.mem_finRange head)
    let next := tables.child depth root head.val
    change tables.eval next tail = true at live
    have childNonempty : next ≠ 0 := by
      intro empty
      rw [empty, tables.eval_zero depth tail] at live
      contradiction
    change (if next = 0 then true else
      checkDiagramCover tables depth next (boxes.filter fun box => box.view depth head)) = true at tested
    rw [if_neg childNonempty] at tested
    obtain ⟨box, member, lower⟩ := ih _ _ tested tail live
    have accepted := List.mem_filter.mp member
    refine ⟨box, accepted.1, ?_⟩
    change (box.view depth head && accepts box.view tail) = true
    rw [Bool.and_eq_true]
    exact ⟨accepted.2, lower⟩

/-- Check a diagram built by intersecting a domain with one reset box. -/
def checkRestrictedBox (tables : Tables) (box : BoxRows) : Nat → Nat → Nat → Bool
  | 0, domain, result => (domain == 1) == (result == 1)
  | depth + 1, domain, result =>
    if domain = 0 then result == 0 else
    (List.finRange (digitWidth depth)).all fun field =>
      let next := tables.child depth result field.val
      if box.view depth field then
        checkRestrictedBox tables box depth (tables.child depth domain field.val) next
      else next == 0

theorem checkRestrictedBox_sound (tables : Tables) (box : BoxRows) (depth domain result : Nat)
    (pass : checkRestrictedBox tables box depth domain result = true)
    (state : Fields digitWidth depth) :
    tables.eval result state = (tables.eval domain state && accepts box.view state) := by
  induction depth generalizing domain result with
  | zero =>
    change ((domain == 1) == (result == 1)) = true at pass
    change (result == 1) = ((domain == 1) && true)
    simpa using (beq_iff_eq.mp pass).symm
  | succ depth ih =>
    rw [checkRestrictedBox] at pass
    by_cases domainEmpty : domain = 0
    · have resultEmpty : result = 0 := beq_iff_eq.mp (by simpa [domainEmpty] using pass)
      simp [domainEmpty, resultEmpty, tables.eval_zero (depth + 1) state]
    rw [if_neg domainEmpty] at pass
    obtain ⟨head, tail⟩ := state
    let next := tables.child depth result head.val
    let source := tables.child depth domain head.val
    have child := List.all_eq_true.mp pass head (List.mem_finRange head)
    change (if box.view depth head then checkRestrictedBox tables box depth source next
      else next == 0) = true at child
    change tables.eval next tail = (tables.eval source tail &&
      (box.view depth head && accepts box.view tail))
    cases accepted : box.view depth head with
    | false =>
      have empty : next = 0 := beq_iff_eq.mp (by simpa [accepted] using child)
      simp [empty, tables.eval_zero depth tail]
    | true =>
      have checked : checkRestrictedBox tables box depth source next = true := by
        simpa [accepted] using child
      simpa [accepted] using ih source next checked tail

/-- Check one union row using a table of previously checked child unions. -/
def checkUnionRow (tables : Tables) (depth left right result : Nat)
    (lower : Nat → Nat → Nat → Bool) : Bool :=
  match SetOp.union.shortcut left right with
  | some expected => result == expected
  | none => (List.finRange (digitWidth depth)).all fun field =>
      lower (tables.child depth left field.val) (tables.child depth right field.val)
        (tables.child depth result field.val)

theorem checkUnionRow_sound (tables : Tables) (depth left right result : Nat)
    (lower : Nat → Nat → Nat → Bool)
    (verified : ∀ a b c, lower a b c = true → ∀ state : Fields digitWidth depth,
      tables.eval c state = (tables.eval a state || tables.eval b state))
    (pass : checkUnionRow tables depth left right result lower = true)
    (state : Fields digitWidth (depth + 1)) :
    tables.eval result state = (tables.eval left state || tables.eval right state) := by
  unfold checkUnionRow at pass
  cases shortcut : SetOp.union.shortcut left right with
  | some expected =>
    have same : result = expected := beq_iff_eq.mp (by simpa [shortcut] using pass)
    subst result
    exact SetOp.shortcut_sound .union left right expected (fun id => tables.eval id state)
      (tables.eval_zero (depth + 1) state) shortcut
  | none =>
    simp only [shortcut] at pass
    obtain ⟨head, tail⟩ := state
    have child := List.all_eq_true.mp pass head (List.mem_finRange head)
    exact verified _ _ _ child tail

abbrev UnionEntry := Nat × Nat × Nat

def unionKey (entry : UnionEntry) : List Nat :=
  [entry.1, entry.2.1, entry.2.2]

abbrev UnionIndex := Std.TreeSet (List Nat)

def unionIndex (entries : List UnionEntry) : UnionIndex :=
  Std.TreeSet.ofList (entries.map unionKey)

theorem mem_unionIndex (a b c : Nat) (entries : List UnionEntry) :
    unionKey (a, b, c) ∈ unionIndex entries → (a, b, c) ∈ entries := by
  intro member
  have present : unionKey (a, b, c) ∈ entries.map unionKey := by
    simpa [unionIndex, Std.TreeSet.mem_ofList] using member
  obtain ⟨entry, recorded, same⟩ := List.mem_map.mp present
  obtain ⟨x, y, z⟩ := entry
  simp [unionKey] at same
  obtain ⟨rfl, rfl, rfl⟩ := same
  exact recorded

def checkChildUnion (previous : UnionIndex) (depth left right result : Nat) : Bool :=
  if depth = 0 then (result == 1) == ((left == 1) || (right == 1))
  else match SetOp.union.shortcut left right with
    | some expected => result == expected
    | none => previous.contains (unionKey (left, right, result))

theorem checkChildUnion_sound (tables : Tables) (previous : UnionIndex)
    (depth left right result : Nat)
    (verified : ∀ a b c, unionKey (a, b, c) ∈ previous → ∀ state : Fields digitWidth depth,
      tables.eval c state = (tables.eval a state || tables.eval b state))
    (pass : checkChildUnion previous depth left right result = true)
    (state : Fields digitWidth depth) :
    tables.eval result state = (tables.eval left state || tables.eval right state) := by
  unfold checkChildUnion at pass
  by_cases terminal : depth = 0
  · subst depth
    exact beq_iff_eq.mp pass
  rw [if_neg terminal] at pass
  cases shortcut : SetOp.union.shortcut left right with
  | some expected =>
    have same : result = expected := beq_iff_eq.mp (by simpa [shortcut] using pass)
    subst result
    exact SetOp.shortcut_sound .union left right expected (fun id => tables.eval id state)
      (tables.eval_zero depth state) shortcut
  | none =>
    have present : unionKey (left, right, result) ∈ previous := by
      apply Std.TreeSet.contains_iff_mem.mp
      simpa [shortcut] using pass
    exact verified left right result present state

def checkUnionLayer (tables : Tables) (depth : Nat) (previous : UnionIndex)
    (entries : List UnionEntry) : Bool :=
  entries.all fun (left, right, result) =>
    checkUnionRow tables depth left right result (checkChildUnion previous depth)

theorem checkUnionLayer_sound (tables : Tables) (depth : Nat)
    (previous : UnionIndex) (entries : List UnionEntry)
    (verified : ∀ a b c, unionKey (a, b, c) ∈ previous → ∀ state : Fields digitWidth depth,
      tables.eval c state = (tables.eval a state || tables.eval b state))
    (pass : checkUnionLayer tables depth previous entries = true)
    (left right result : Nat) (present : (left, right, result) ∈ entries)
    (state : Fields digitWidth (depth + 1)) :
    tables.eval result state = (tables.eval left state || tables.eval right state) := by
  have checked := List.all_eq_true.mp pass (left, right, result) present
  exact checkUnionRow_sound tables depth left right result _ (fun a b c ok s =>
    checkChildUnion_sound tables previous depth a b c verified ok s) checked state

/-- Layers are stored highest first and checked from the terminals upward. -/
def checkUnionLayers (tables : Tables) : Nat → List (List UnionEntry) → Bool
  | 0, [entries] => checkUnionLayer tables 0 {} entries
  | depth + 1, entries :: previous :: lower =>
    checkUnionLayers tables depth (previous :: lower) &&
      checkUnionLayer tables (depth + 1) (unionIndex previous) entries
  | _, _ => false

theorem checkUnionLayers_sound (tables : Tables) (depth : Nat)
    (entries : List UnionEntry) (lower : List (List UnionEntry))
    (pass : checkUnionLayers tables depth (entries :: lower) = true)
    (left right result : Nat) (present : (left, right, result) ∈ entries)
    (state : Fields digitWidth (depth + 1)) :
    tables.eval result state = (tables.eval left state || tables.eval right state) := by
  induction depth generalizing entries lower left right result with
  | zero =>
    cases lower with
    | nil =>
      refine checkUnionLayer_sound tables 0 {} entries ?_ pass left right result present state
      intro a b c impossible
      simp at impossible
    | cons previous rest => simp [checkUnionLayers] at pass
  | succ depth ih =>
    cases lower with
    | nil => simp [checkUnionLayers] at pass
    | cons previous rest =>
      rw [checkUnionLayers, Bool.and_eq_true] at pass
      refine checkUnionLayer_sound tables (depth + 1) _ entries ?_ pass.2 left right result present state
      intro a b c recorded child
      exact ih previous rest pass.1 a b c (mem_unionIndex a b c previous recorded) child

/-- Test product containment one field at a time. -/
def contains (outer inner : Box) : Nat → Bool
  | 0 => true
  | n + 1 => contains outer inner n &&
    (List.finRange (digitWidth n)).all fun field => !inner n field || outer n field

theorem accepts_of_contains (outer inner : Box) (n : Nat)
    (contained : contains outer inner n = true) (state : Fields digitWidth n)
    (accepted : accepts inner state = true) : accepts outer state = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨head, tail⟩ := state
    simp only [contains, Bool.and_eq_true] at contained
    simp only [accepts, Bool.and_eq_true] at accepted ⊢
    have field := (List.all_eq_true.mp contained.2) head (List.mem_finRange head)
    simp only [accepted.1, Bool.not_true, Bool.false_or] at field
    exact ⟨field, ih contained.1 tail accepted.2⟩

theorem cover_of_contains (states : Context → Prop) (words kept : List (List (Fin 10)))
    (cover : ∀ s, states s → ∃ word ∈ words, accepts (forWord word) s = true)
    (subsumed : ∀ word ∈ words, ∃ replacement ∈ kept,
      contains (forWord replacement) (forWord word) 10 = true) :
    ∀ s, states s → ∃ word ∈ kept, accepts (forWord word) s = true := by
  intro state member
  obtain ⟨word, present, acceptsWord⟩ := cover state member
  obtain ⟨replacement, retained, contained⟩ := subsumed word present
  exact ⟨replacement, retained, accepts_of_contains _ _ 10 contained state acceptsWord⟩

/-- A cover of the live set by bounded reset words suffices for greedy coverage. -/
theorem resetWords_of_cover (domain : Set Context) (words : List (List (Fin 10)))
    (initial : zeroFields 10 ∈ domain)
    (closed : ∀ s t, s ∈ domain → CertificateReset.Step s t → t ∈ domain)
    (bounds : ∀ word ∈ words, word.length ≤ 25)
    (cover : ∀ s ∈ ResetCriterion.exactLevels CertificateReset.Step domain 10,
      ∃ word ∈ words, accepts (forWord word) s = true) :
    CertificateReset.ResetWords := by
  intro walk start legal i
  have membership (j : Nat) : walk j ∈ domain := by
    induction j with
    | zero => rw [start]; exact initial
    | succ j ih => exact closed _ _ ih (legal j)
  have path := ResetCriterion.path_of_walk CertificateReset.Step walk legal i 10
  have live := (ResetCriterion.exactLevels_iff CertificateReset.Step domain closed 10
    (walk i) (membership i)).mpr ⟨_, path⟩
  obtain ⟨word, present, accepted⟩ := cover _ live
  exact ⟨word, bounds word present, (accepts_forWord word _).mp accepted⟩

/-- The final inclusion check can use any boxes with verified word witnesses. -/
theorem resetWords_of_witness_cover (domain : Set Context) (words : List (List (Fin 10)))
    (boxes : Array BoxRows)
    (initial : zeroFields 10 ∈ domain)
    (closed : ∀ s t, s ∈ domain → CertificateReset.Step s t → t ∈ domain)
    (bounds : ∀ word ∈ words, word.length ≤ 25)
    (witnesses : ∀ box ∈ boxes, HasWitness words box.view)
    (cover : ∀ s ∈ ResetCriterion.exactLevels CertificateReset.Step domain 10,
      ∃ box ∈ boxes, accepts box.view s = true) :
    CertificateReset.ResetWords := by
  apply resetWords_of_cover domain words initial closed bounds
  intro state live
  obtain ⟨box, recorded, accepted⟩ := cover state live
  exact witnesses box recorded state accepted

theorem resetWords_of_merge_cover (domain : Set Context) (words : List (List (Fin 10)))
    (steps : List MergeStep) (boxes : Array BoxRows)
    (initial : zeroFields 10 ∈ domain)
    (closed : ∀ s t, s ∈ domain → CertificateReset.Step s t → t ∈ domain)
    (bounds : ∀ word ∈ words, word.length ≤ 25)
    (replay : replayMerges words steps = some boxes)
    (cover : ∀ s ∈ ResetCriterion.exactLevels CertificateReset.Step domain 10,
      ∃ box ∈ boxes, accepts box.view s = true) :
    CertificateReset.ResetWords :=
  resetWords_of_witness_cover domain words boxes initial closed bounds
    (replayMerges_sound words steps boxes replay) cover

/-- A token gives the number of suffix levels to pop, a digit to prepend,
and whether to retain the resulting word. -/
private def decodeSuffixes : List Nat → List (Fin 10) → Option (List (List (Fin 10)))
  | [], _ => some []
  | token :: rest, current =>
    let pops := token / 20
    let digit : Fin 10 := ⟨token / 2 % 10, Nat.mod_lt _ (by decide)⟩
    let next := digit :: current.drop pops
    if pops ≤ current.length ∧ next.length ≤ 25 then do
      let words ← decodeSuffixes rest next
      return if token % 2 = 1 then next :: words else words
    else none

def decodeSuffixTree (keepEmpty : Bool) (tokens : List Nat) : Option (List (List (Fin 10))) := do
  let words ← decodeSuffixes tokens []
  return if keepEmpty then [] :: words else words

private theorem decodeSuffixes_bounded (tokens : List Nat) (current : List (Fin 10))
    (words : List (List (Fin 10))) (pass : decodeSuffixes tokens current = some words) :
    ∀ word ∈ words, word.length ≤ 25 := by
  induction tokens generalizing current words with
  | nil =>
    change some [] = some words at pass
    cases pass
    simp
  | cons token rest ih =>
    let pops := token / 20
    let digit : Fin 10 := ⟨token / 2 % 10, Nat.mod_lt _ (by decide)⟩
    let next := digit :: current.drop pops
    change (if pops ≤ current.length ∧ next.length ≤ 25 then
      (do
        let tail ← decodeSuffixes rest next
        pure (if token % 2 = 1 then next :: tail else tail))
      else none) = some words at pass
    split at pass
    · rename_i valid
      cases lower : decodeSuffixes rest next with
      | none => simp [lower] at pass
      | some kept =>
        have bounded := ih next kept lower
        simp only [lower] at pass
        split at pass
        · change some (next :: kept) = some words at pass
          cases pass
          intro word member
          rcases List.mem_cons.mp member with rfl | inTail
          · exact valid.2
          · exact bounded word inTail
        · change some kept = some words at pass
          exact Option.some.inj pass ▸ bounded
    · contradiction

theorem decodeSuffixTree_bounded (keepEmpty : Bool) (tokens : List Nat)
    (words : List (List (Fin 10))) (pass : decodeSuffixTree keepEmpty tokens = some words) :
    ∀ word ∈ words, word.length ≤ 25 := by
  unfold decodeSuffixTree at pass
  cases decoded : decodeSuffixes tokens [] with
  | none => simp [decoded] at pass
  | some kept =>
    have bounded := decodeSuffixes_bounded tokens [] kept decoded
    cases keepEmpty
    · simp [decoded] at pass
      exact pass ▸ bounded
    · simp [decoded] at pass
      rw [← pass]
      intro word member
      rcases List.mem_cons.mp member with rfl | inTail
      · decide
      · exact bounded word inTail

/-- The checkpoint is only a starting suffix. Every emitted word is checked
against the length bound even if the checkpoint was supplied externally. -/
def decodeSuffixChunk (checkpoint : List (Fin 10)) (tokens : List Nat) :
    Option (List (List (Fin 10))) :=
  decodeSuffixes tokens checkpoint

theorem decodeSuffixChunk_bounded (checkpoint : List (Fin 10)) (tokens : List Nat)
    (words : List (List (Fin 10))) (pass : decodeSuffixChunk checkpoint tokens = some words) :
    ∀ word ∈ words, word.length ≤ 25 :=
  decodeSuffixes_bounded tokens checkpoint words pass

end ResetBoxes
