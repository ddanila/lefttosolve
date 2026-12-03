import DiagramPreimage
import PackedClosureIndexes

namespace DiagramPreimage

/-- Check the children of one preimage row against a lower-layer query. -/
def checkPullChildren {width : Nat → Nat} (fields : FieldMap width)
    (source target output : Nat → Nat → Nat → Nat)
    (lower : Nat → Nat → Nat → Bool) (n a b r : Nat) : Bool :=
  if a == 0 || b == 0 then r == 0 else
    (List.finRange (width n)).all fun x =>
      let next := output n r x.val
      match fields n x with
      | none => next == 0
      | some y => lower (source n a x.val) (target n b y.val) next

/-- Check an exact preimage against independently supplied row readers.
The readers can load just the rows reached by this query. -/
def checkPullQuery {width : Nat → Nat} (fields : FieldMap width)
    (source target output : Nat → Nat → Nat → Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, a, b, r => (r == 1) == ((a == 1) && (b == 1))
  | n + 1, a, b, r => checkPullChildren fields source target output
      (checkPullQuery fields source target output n) n a b r

/-- A row may use a checked lower-layer index in place of recursive queries. -/
theorem checkPullChildren_checked {width : Nat → Nat} (fields : FieldMap width)
    (source target output : Nat → Nat → Nat → Nat)
    (lower : Nat → Nat → Nat → Bool) (n a b r : Nat)
    (lowerChecked : ∀ a b r, lower a b r = true →
      checkPullQuery fields source target output n a b r = true)
    (pass : checkPullChildren fields source target output lower n a b r = true) :
    checkPullQuery fields source target output (n + 1) a b r = true := by
  by_cases empty : (a == 0 || b == 0) = true
  · simpa only [checkPullQuery, checkPullChildren, if_pos empty] using pass
  · simp only [checkPullQuery, checkPullChildren, if_neg empty, List.all_eq_true] at pass ⊢
    intro x member
    have test := pass x member
    cases h : fields n x
    · simpa [h] using test
    · exact lowerChecked _ _ _ (by simpa [h] using test)

/-- Check a batch of reference triples against the same lower-layer index. -/
def checkPullBatch {width : Nat → Nat} (fields : FieldMap width)
    (source target output : Nat → Nat → Nat → Nat)
    (lower : Nat → Nat → Nat → Bool) (n : Nat) (entries : List (Nat × Nat × Nat)) : Bool :=
  entries.all fun (a, b, r) => checkPullChildren fields source target output lower n a b r

theorem checkPullBatch_checked {width : Nat → Nat} (fields : FieldMap width)
    (source target output : Nat → Nat → Nat → Nat)
    (lower : Nat → Nat → Nat → Bool) (n : Nat) (entries : List (Nat × Nat × Nat))
    (lowerChecked : ∀ a b r, lower a b r = true →
      checkPullQuery fields source target output n a b r = true)
    (pass : checkPullBatch fields source target output lower n entries = true)
    (a b r : Nat) (member : (a, b, r) ∈ entries) :
    checkPullQuery fields source target output (n + 1) a b r = true :=
  checkPullChildren_checked fields source target output lower n a b r lowerChecked
    (List.all_eq_true.mp pass _ member)

theorem checkPullQuery_sound {width : Nat → Nat} (fields : FieldMap width)
    (source target output : Tables) (sourceRead targetRead outputRead : Nat → Nat → Nat → Nat)
    (readSource : sourceRead = source.child) (readTarget : targetRead = target.child)
    (readOutput : outputRead = output.child) (n a b r : Nat)
    (pass : checkPullQuery fields sourceRead targetRead outputRead n a b r = true)
    (state : Fields width n) :
    output.eval r state = (source.eval a state &&
      ((move fields state).map (fun dest => target.eval b dest)).getD false) := by
  subst sourceRead targetRead outputRead
  induction n generalizing a b r with
  | zero =>
    simpa [checkPullQuery, Tables.eval, move] using pass
  | succ n ih =>
    by_cases empty : a = 0 ∨ b = 0
    · have zero : r = 0 := by
        simpa [checkPullQuery, checkPullChildren, empty] using pass
      subst r
      rw [output.eval_zero]
      rcases empty with eq | eq
      · simp [eq, source.eval_zero]
      · cases move fields state <;> simp [eq, target.eval_zero]
    · simp only [checkPullQuery, checkPullChildren, Bool.or_eq_true, beq_iff_eq, if_neg empty] at pass
      obtain ⟨head, tail⟩ := state
      have child := List.all_eq_true.mp pass head (List.mem_finRange head)
      cases h : fields n head with
      | none =>
        have zero : output.child n r head.val = 0 := by simpa [h] using child
        simp [Tables.eval, move, h, zero, output.eval_zero]
      | some dest =>
        have next : checkPullQuery fields source.child target.child output.child n
            (source.child n a head.val) (target.child n b dest.val)
            (output.child n r head.val) = true := by simpa [h] using child
        simp only [Tables.eval, move, h]
        rw [ih _ _ _ tail next]
        cases move fields tail <;> rfl

/-- Resolve references through fixed-size blocks, loading only the selected block. -/
def pullQueryChild (blockSize : Nat)
    (layers : Array (List (Unit → Array (Array Nat)))) (depth ref field : Nat) : Nat :=
  if ref = 0 then 0 else
    ((PackedClosureIndexes.fixedRead blockSize (layers[depth]?.getD []) (ref - 1)).getD #[])[field]?.getD 0

def pullQueryTables (layers : Array (List (Unit → Array (Array Nat)))) : Tables :=
  layers.map fun blocks => (blocks.map fun block => block ()).foldl (· ++ ·) #[]

theorem pullQueryChild_eq (blockSize : Nat) (positive : 0 < blockSize)
    (layers : Array (List (Unit → Array (Array Nat))))
    (layout : ∀ (depth : Nat) (blocks : List (Unit → Array (Array Nat))), layers[depth]? = some blocks →
      PackedClosureIndexes.fixedLayout blockSize blocks) :
    pullQueryChild blockSize layers = (pullQueryTables layers).child := by
  funext depth ref field
  cases h : layers[depth]? with
  | none => simp [pullQueryChild, pullQueryTables, Tables.child, h, PackedClosureIndexes.fixedRead]
  | some blocks =>
    by_cases zero : ref = 0
    · simp [pullQueryChild, Tables.child, zero]
    · have eq := PackedClosureIndexes.fixedRead_eq blockSize positive blocks
        (layout depth blocks h) (ref - 1)
      simp [pullQueryChild, pullQueryTables, Tables.child, h, zero, eq,
        chunkedRow_eq_foldl]

end DiagramPreimage
