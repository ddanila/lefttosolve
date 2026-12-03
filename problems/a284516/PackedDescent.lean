import DeadlineCollision
import PullQuery

namespace PackedDescent

open DiagramPreimage DiagramPreimage.Replay DeadlineCollision

/-- A context with the highest digit field in the lowest five bits. -/
def encode : {depth : Nat} → Fields digitWidth depth → Nat
  | 0, _ => 0
  | _ + 1, (head, tail) => head.val + 32 * encode tail

private theorem encode_digit {depth : Nat} (head : Fin (digitWidth depth))
    (tail : Fields digitWidth depth) (bound : depth < 10) :
    encode (depth := depth + 1) (head, tail) % 32 = head.val := by
  have inside := head.isLt
  unfold digitWidth at inside
  change (head.val + 32 * encode tail) % 32 = head.val
  omega

private theorem encode_rest {depth : Nat} (head : Fin (digitWidth depth))
    (tail : Fields digitWidth depth) (bound : depth < 10) :
    encode (depth := depth + 1) (head, tail) / 32 = encode tail := by
  have inside := head.isLt
  unfold digitWidth at inside
  change (head.val + 32 * encode tail) / 32 = encode tail
  omega

private def fieldMove (chosen digit field : Nat) : Option Nat :=
  let radius := digit + 1
  let age := if radius < field then field - radius else field
  if digit = chosen then
    if age = 0 then some (radius + 1) else if age = radius then some 1 else none
  else if field = 2 * radius then none
  else if 0 < age ∧ age < radius then some (field + 1)
  else some 0

private theorem fieldMove_eq (chosen : Fin 10) (digit : Nat) (field : Fin (digitWidth digit)) :
    fieldMove chosen.val digit field.val = (digitFieldMap chosen digit field).map Fin.val := by
  let age := if digit + 1 < field.val then field.val - (digit + 1) else field.val
  have ageEq : (if digit + 1 < field.val then field.val - (digit + 1) else field.val) = age := rfl
  unfold fieldMove digitFieldMap
  dsimp only
  rw [ageEq]
  by_cases picked : digit = chosen.val
  · by_cases absent : age = 0
    · simp only [if_pos picked, if_pos absent, Option.map_some]
    · by_cases due : age = digit + 1
      · simp only [if_pos picked, if_neg absent, if_pos due, Option.map_some]
      · simp only [if_pos picked, if_neg absent, if_neg due, Option.map_none]
  · by_cases overdue : field.val = 2 * (digit + 1)
    · simp only [if_neg picked, if_pos overdue, dif_pos overdue, Option.map_none]
    · by_cases young : 0 < age ∧ age < digit + 1
      · simp only [if_neg picked, if_neg overdue, dif_neg overdue, if_pos young,
          Option.map_some]
      · simp only [if_neg picked, if_neg overdue, dif_neg overdue, if_neg young,
          Option.map_some]

/-- Apply a digit move using only the packed fields. -/
def moveKey (chosen : Nat) : Nat → Nat → Option Nat
  | 0, _ => some 0
  | depth + 1, key => do
    let head ← fieldMove chosen depth (key % 32)
    let rest ← moveKey chosen depth (key / 32)
    return head + 32 * rest

theorem moveKey_eq (chosen : Fin 10) (depth : Nat) (bound : depth ≤ 10)
    (state : Fields digitWidth depth) :
    moveKey chosen.val depth (encode state) = (move (digitFieldMap chosen) state).map encode := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    obtain ⟨head, tail⟩ := state
    simp only [moveKey, move, encode_digit head tail (by omega), encode_rest head tail (by omega),
      fieldMove_eq, ih (by omega)]
    cases digitFieldMap chosen depth head <;> cases move (digitFieldMap chosen) tail <;> rfl

/-- Follow one decision-diagram path without unpacking the context tuple. -/
def evalKey (read : Nat → Nat → Nat → Nat) : Nat → Nat → Nat → Bool
  | 0, ref, _ => ref == 1
  | depth + 1, ref, key => evalKey read depth (read depth ref (key % 32)) (key / 32)

theorem evalKey_eq (read : Nat → Nat → Nat → Nat) (depth ref : Nat) (bound : depth ≤ 10)
    (state : Fields digitWidth depth) :
    evalKey read depth ref (encode state) = evalWithReader read ref state := by
  induction depth generalizing ref with
  | zero => rfl
  | succ depth ih =>
    obtain ⟨head, tail⟩ := state
    simp only [evalKey, evalWithReader, encode_digit head tail (by omega), encode_rest head tail (by omega)]
    exact ih _ (by omega) tail

theorem encode_injective (depth : Nat) (bound : depth ≤ 10) :
    Function.Injective (encode (depth := depth)) := by
  induction depth with
  | zero =>
    intro a b _
    cases a
    cases b
    rfl
  | succ depth ih =>
    rintro ⟨a, lower⟩ ⟨b, upper⟩ same
    have low := congrArg (· % 32) same
    rw [encode_digit a lower (by omega), encode_digit b upper (by omega)] at low
    have high := congrArg (· / 32) same
    rw [encode_rest a lower (by omega), encode_rest b upper (by omega)] at high
    rw [Fin.ext low, ih (by omega) high]

private def deadlinesKey : Nat → Nat → List Nat → List Nat
  | 0, _, deadlines => deadlines
  | depth + 1, key, deadlines =>
    let field := key % 32
    deadlinesKey depth (key / 32)
      (if depth + 1 < field then (2 * (depth + 1) - field) :: deadlines else deadlines)

private theorem deadlinesKey_eq (depth : Nat) (bound : depth ≤ 10)
    (state : Fields digitWidth depth) (deadlines : List Nat) :
    deadlinesKey depth (encode state) deadlines = pendingDeadlines state deadlines := by
  induction depth generalizing deadlines with
  | zero => rfl
  | succ depth ih =>
    obtain ⟨head, tail⟩ := state
    simp only [deadlinesKey, pendingDeadlines, encode_digit head tail (by omega), encode_rest head tail (by omega)]
    exact ih (by omega) tail _

def collisionFreeKey (key : Nat) : Bool := decide (deadlinesKey 10 key []).Nodup

theorem collisionFreeKey_eq (state : Context) :
    collisionFreeKey (encode state) = collisionFree state := by
  unfold collisionFreeKey collisionFree
  rw [deadlinesKey_eq 10 (by decide)]

private def potentialParts : Nat → Nat → Nat × Nat × Nat
  | 0, _ => (0, 0, 0)
  | digit + 1, key => pendingPotentialStep digit (key % 32) (potentialParts digit (key / 32))

private theorem potentialParts_eq (depth : Nat) (bound : depth ≤ 10)
    (state : Fields digitWidth depth) :
    potentialParts depth (encode state) = (List.finRange depth).foldl
      (fun parts digit => pendingPotentialStep digit.val (fieldAt state digit).val parts) (0, 0, 0) := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    obtain ⟨head, tail⟩ := state
    simp only [potentialParts, encode_digit head tail (by omega), encode_rest head tail (by omega)]
    rw [ih (by omega) tail, List.finRange_succ_last, List.foldl_append, List.foldl_map]
    simp [fieldAt]

/-- The pending-obligation potential, evaluated directly on the packed key. -/
def potentialKey (key : Nat) : Nat :=
  let (count, debt, residual) := potentialParts 10 key
  ((count <<< 16) ||| (debt <<< 8)) ||| residual

theorem potentialKey_eq (state : Context) : potentialKey (encode state) = pendingPotential state := by
  unfold potentialKey pendingPotential
  rw [potentialParts_eq 10 (by decide)]

def descendsKey (eligible : Nat → Bool) (rank : Nat → Nat) (bound : Nat) : Nat → Nat → Bool
  | 0, key => decide (rank key < bound) && eligible key
  | hops + 1, key =>
    (decide (rank key < bound) && eligible key) ||
      (List.finRange 10).any fun digit =>
        (moveKey digit.val 10 key).any (descendsKey eligible rank bound hops)

theorem descendsKey_eq (eligible : Nat → Bool) (rank : Nat → Nat) (bound hops : Nat)
    (state : Context) :
    descendsKey eligible rank bound hops (encode state) =
      descendsWithinUsing (fun s => eligible (encode s)) (fun s => rank (encode s)) bound hops state := by
  induction hops generalizing state with
  | zero => rfl
  | succ hops ih =>
    simp only [descendsKey, descendsWithinUsing]
    refine congrArg (fun moves => (decide (rank (encode state) < bound) && eligible (encode state)) || moves) ?_
    apply List.any_congr rfl
    intro digit
    rw [moveKey_eq digit 10 (by decide)]
    cases move (digitFieldMap digit) state
    · rfl
    · exact ih _

def checkDescentKey (eligible : Nat → Bool) (rank : Nat → Nat) (hops key : Nat) : Bool :=
  !eligible key || (key == encode (zeroFields 10)) ||
    (List.range hops).any fun depth => descendsKey eligible rank (rank key) (depth + 1) key

theorem checkDescentKey_eq (eligible : Nat → Bool) (rank : Nat → Nat) (hops : Nat) (state : Context) :
    checkDescentKey eligible rank hops (encode state) =
      checkDescentState (fun s => eligible (encode s)) (fun s => rank (encode s)) hops state := by
  have zero : ((encode state) == encode (zeroFields 10)) = seedMeaning true 10 state := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, seedMeaning_reset]
    exact ⟨fun eq => encode_injective 10 (by decide) eq, congrArg encode⟩
  simp only [checkDescentKey, checkDescentState, zero]
  refine congrArg (fun test => !eligible (encode state) || seedMeaning true 10 state || test) ?_
  exact List.any_congr rfl (fun depth => descendsKey_eq _ _ _ (depth + 1) state)

/-- Traverse a decision diagram while accumulating the packed prefix. -/
def checkDomainKeys (read : Nat → Nat → Nat → Nat) (check : Nat → Bool) :
    Nat → Nat → Nat → Nat → Bool
  | 0, root, acc, _ => root != 1 || check acc
  | depth + 1, root, acc, place =>
    root == 0 || (List.finRange (digitWidth depth)).all fun field =>
      checkDomainKeys read check depth (read depth root field.val)
        (acc + place * field.val) (place * 32)

theorem checkDomainKeys_eq (tables : Tables) (read : Nat → Nat → Nat → Nat)
    (reader : read = tables.child) (check : Nat → Bool) (depth root acc place : Nat) :
    checkDomainKeys read check depth root acc place =
      CertificateReset.checkDiagramStates tables depth root
        (fun state => check (acc + place * encode state)) := by
  subst read
  induction depth generalizing root acc place with
  | zero => simp [checkDomainKeys, CertificateReset.checkDiagramStates, encode]
  | succ depth ih =>
    simp only [checkDomainKeys, CertificateReset.checkDiagramStates]
    refine congrArg (fun fields => (root == 0) || fields) ?_
    refine congrArg (fun readField : Fin (digitWidth depth) → Bool =>
      (List.finRange (digitWidth depth)).all readField) (funext fun field => ?_)
    rw [ih]
    simp only [encode, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- The excluded diagram is consulted directly on the packed key. -/
def checkExclusionKey (read : Nat → Nat → Nat → Nat) (exclusionRoot hops : Nat) (key : Nat) : Bool :=
  checkDescentKey (fun key => collisionFreeKey key && !evalKey read 10 exclusionRoot key)
    potentialKey hops key

def checkPackedExclusion (read : Nat → Nat → Nat → Nat) (exclusionRoot hops : Nat)
    (state : Context) : Bool :=
  checkExclusionKey read exclusionRoot hops (encode state)

theorem resetReachability_of_packed_exclusion (tables excluded : Tables)
    (read : Nat → Nat → Nat → Nat) (reader : read = excluded.child)
    (root exclusionRoot fuel hops : Nat)
    (initial : tables.eval root (zeroFields 10) = true)
    (closed : ∀ s t : Context, tables.eval root s = true → CertificateReset.Step s t →
      tables.eval root t = true)
    (rejected : CertificateReset.checkDiagramStates excluded 10 exclusionRoot (fun s => !viable fuel s) = true)
    (accepted : CertificateReset.checkDiagramStates tables 10 root
      (checkPackedExclusion read exclusionRoot hops) = true) : CertificateReset.ResetReachability := by
  have same : checkPackedExclusion read exclusionRoot hops =
      checkDescentState (exclusionEligible (excluded.eval exclusionRoot)) pendingPotential hops := by
    funext state
    unfold checkPackedExclusion checkExclusionKey
    rw [checkDescentKey_eq]
    have agrees : (fun state : Context => collisionFreeKey (encode state) &&
        !evalKey read 10 exclusionRoot (encode state)) = exclusionEligible (excluded.eval exclusionRoot) := by
      funext state
      rw [collisionFreeKey_eq, evalKey_eq _ _ _ (by decide), evalWithReader_eq excluded read reader]
      rfl
    rw [agrees, show (fun state => potentialKey (encode state)) = pendingPotential from funext potentialKey_eq]
  rw [same] at accepted
  exact resetReachability_of_exclusion_descent tables excluded root exclusionRoot fuel hops
    pendingPotential initial closed rejected accepted

theorem resetReachability_of_packed_domain (tables excluded : Tables)
    (read excludedRead : Nat → Nat → Nat → Nat)
    (reader : read = tables.child) (excludedReader : excludedRead = excluded.child)
    (root exclusionRoot fuel hops : Nat)
    (initial : tables.eval root (zeroFields 10) = true)
    (closed : ∀ s t : Context, tables.eval root s = true → CertificateReset.Step s t →
      tables.eval root t = true)
    (rejected : CertificateReset.checkDiagramStates excluded 10 exclusionRoot (fun s => !viable fuel s) = true)
    (accepted : checkDomainKeys read (checkExclusionKey excludedRead exclusionRoot hops) 10 root 0 1 = true) :
    CertificateReset.ResetReachability := by
  rw [checkDomainKeys_eq tables read reader] at accepted
  apply resetReachability_of_packed_exclusion tables excluded excludedRead excludedReader
    root exclusionRoot fuel hops initial closed rejected
  change CertificateReset.checkDiagramStates tables 10 root
    (fun s => checkExclusionKey excludedRead exclusionRoot hops (encode s)) = true
  simpa only [Nat.one_mul, Nat.zero_add] using accepted

/-- Execute a supplied descent word without decoding the packed context. -/
def followKey : List (Fin 10) → Nat → Option Nat
  | [], key => some key
  | digit :: tail, key => (moveKey digit.val 10 key).bind (followKey tail)

theorem followKey_eq (word : List (Fin 10)) (state : Context) :
    followKey word (encode state) = (CertificateReset.follow word state).map encode := by
  induction word generalizing state with
  | nil => rfl
  | cons digit tail ih =>
    simp only [followKey, CertificateReset.follow, moveKey_eq digit 10 (by decide)]
    cases move (digitFieldMap digit) state
    · rfl
    · exact ih _

/-- A compressed choice diagram with one-based word references at its leaves. -/
structure DescentWords where
  words : Array (List (Fin 10))
  rows : Array (Unit → Array (Nat × Nat))
  width : Nat
  root : Nat

private def countLowBits : Nat → Nat → Nat
  | 0, _ => 0
  | bits + 1, code => code % 2 + countLowBits bits (code / 2)

private def DescentWords.read (data : DescentWords) (key : Nat) : Nat → Nat → Option (List (Fin 10))
  | fuel, ref =>
    if ref = 0 then none
    else if ref ≤ data.words.size then data.words[ref - 1]?
    else match fuel with
      | 0 => none
      | left + 1 => do
        let row := ref - data.words.size - 1
        let block ← data.rows[row / 64]?
        let (tag, slots) ← (block ())[row % 64]?
        let digit := tag % 16
        let mask := tag / 16
        let field := (key >>> (5 * (9 - digit))) &&& 31
        if mask.testBit field then
          let slot := countLowBits field mask
          let child := (slots >>> (data.width * slot)) &&& ((1 <<< data.width) - 1)
          data.read key left child
        else none

def DescentWords.choose (data : DescentWords) (key : Nat) : Option (List (Fin 10)) :=
  data.read key 10 data.root

/-- Try short computed descents first, then verify the supplied word if needed. -/
def checkWordDescentKey (eligible : Nat → Bool) (rank : Nat → Nat) (fallback : Nat)
    (choose : Nat → Option (List (Fin 10))) (key : Nat) : Bool :=
  checkDescentKey eligible rank fallback key || (choose key).any fun word =>
    (followKey word key).any fun next => decide (rank next < rank key) && eligible next

theorem checkWordDescentKey_sound (eligible : Nat → Bool) (rank : Nat → Nat) (fallback : Nat)
    (choose : Nat → Option (List (Fin 10))) (state : Context)
    (allowed : eligible (encode state) = true)
    (checked : checkWordDescentKey eligible rank fallback choose (encode state) = true) :
    state = zeroFields 10 ∨ ∃ word next, CertificateReset.follow word state = some next ∧
      eligible (encode next) = true ∧ rank (encode next) < rank (encode state) := by
  rw [checkWordDescentKey, Bool.or_eq_true] at checked
  rcases checked with short | supplied
  · rw [checkDescentKey_eq] at short
    exact checkDescentState_sound _ _ _ _ allowed short
  · cases pick : choose (encode state) with
    | none => simp [pick] at supplied
    | some word =>
      simp only [pick, Option.any_some, followKey_eq] at supplied
      cases path : CertificateReset.follow word state with
      | none => simp [path] at supplied
      | some next =>
        simp only [path, Option.map_some, Option.any_some, Bool.and_eq_true] at supplied
        exact Or.inr ⟨word, next, path, supplied.2, of_decide_eq_true supplied.1⟩

/-- Verify a supplied word diagram using the packed domain traversal and exclusion reader. -/
theorem resetReachability_of_packed_words (tables excluded : Tables)
    (read excludedRead : Nat → Nat → Nat → Nat)
    (reader : read = tables.child) (excludedReader : excludedRead = excluded.child)
    (root exclusionRoot fuel fallback : Nat) (choose : Nat → Option (List (Fin 10)))
    (initial : tables.eval root (zeroFields 10) = true)
    (closed : ∀ s t : Context, tables.eval root s = true → CertificateReset.Step s t →
      tables.eval root t = true)
    (rejected : CertificateReset.checkDiagramStates excluded 10 exclusionRoot (fun s => !viable fuel s) = true)
    (accepted : checkDomainKeys read
      (checkWordDescentKey (fun key => collisionFreeKey key && !evalKey excludedRead 10 exclusionRoot key)
        potentialKey fallback choose) 10 root 0 1 = true) : CertificateReset.ResetReachability := by
  let eligible := fun key => collisionFreeKey key && !evalKey excludedRead 10 exclusionRoot key
  have agrees (state : Context) :
      eligible (encode state) = exclusionEligible (excluded.eval exclusionRoot) state := by
    unfold eligible
    rw [collisionFreeKey_eq, evalKey_eq _ _ _ (by decide),
      evalWithReader_eq excluded excludedRead excludedReader]
    rfl
  apply resetReachability_of_descent {s | tables.eval root s = true}
    (fun s => eligible (encode s)) (fun s => potentialKey (encode s)) fuel initial closed
  · intro state _ viableState
    rw [agrees]
    exact exclusionEligible_of_viable excluded exclusionRoot fuel rejected state viableState
  · intro state member allowed
    have result := (checkDomainKeys_eq tables read reader
      (checkWordDescentKey eligible potentialKey fallback choose) 10 root 0 1) ▸ accepted
    have checked := CertificateReset.checkDiagramStates_sound tables 10 root _ result state member
    have checkedKey : checkWordDescentKey eligible potentialKey fallback choose (encode state) = true :=
      by simpa only [Nat.one_mul, Nat.zero_add] using checked
    exact checkWordDescentKey_sound eligible potentialKey fallback choose state allowed checkedKey

end PackedDescent
