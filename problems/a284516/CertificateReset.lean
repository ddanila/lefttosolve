import DiagramPreimage
import ResetCriterion

namespace CertificateReset

open DiagramPreimage DiagramPreimage.Replay

def Step (source dest : Context) : Prop :=
  ∃ chosen : Fin 10, move (digitFieldMap chosen) source = some dest

theorem live_iff (domain : Set Context) (n : ℕ) (state : Context) :
    levelMeaning false domain domain n state ↔
      state ∈ ResetCriterion.exactLevels Step domain n := by
  induction n generalizing state with
  | zero => rfl
  | succ n ih =>
    simp only [levelMeaning, Bool.false_eq_true, false_and, false_or, ih]
    change (_ ∧ ∃ (chosen : Fin 10) (dest : Context), _ ∧ _) ↔
      (_ ∧ ∃ dest : Context, Step state dest ∧ _)
    constructor
    · rintro ⟨member, chosen, dest, edge, live⟩
      exact ⟨member, dest, ⟨chosen, edge⟩, live⟩
    · rintro ⟨member, dest, ⟨chosen, edge⟩, live⟩
      exact ⟨member, chosen, dest, edge, live⟩

theorem reset_iff (domain : Set Context) (n : ℕ) (state : Context) :
    levelMeaning true domain (· = zeroFields 10) n state ↔
      state ∈ ResetCriterion.resetLevels Step domain (zeroFields 10) n := by
  induction n generalizing state with
  | zero => rfl
  | succ n ih =>
    simp only [levelMeaning, true_and, ih]
    change (_ ∨ (_ ∧ ∃ (chosen : Fin 10) (dest : Context), _ ∧ _)) ↔
      (_ ∨ (_ ∧ ∃ dest : Context, Step state dest ∧ _))
    exact or_congr Iff.rfl (and_congr Iff.rfl ⟨
      fun ⟨chosen, dest, edge, reset⟩ => ⟨dest, ⟨chosen, edge⟩, reset⟩,
      fun ⟨dest, ⟨chosen, edge⟩, reset⟩ => ⟨chosen, dest, edge, reset⟩⟩)

theorem verified_of_ranks (domain : Set Context) (winning : Context → Prop)
    (rank : Context → ℕ) (zero_mem : zeroFields 10 ∈ domain)
    (closed : ∀ s t, s ∈ domain → Step s t → t ∈ domain)
    (dead_bound : ∀ s, s ∈ domain → ¬winning s → rank s < 10)
    (dead_step : ∀ s t, s ∈ domain → ¬winning s → Step s t →
      ¬winning t ∧ rank t < rank s)
    (win_bound : ∀ s, s ∈ domain → winning s → rank s ≤ 25)
    (win_step : ∀ s, s ∈ domain → winning s →
      s = zeroFields 10 ∨ ∃ t, t ∈ domain ∧ winning t ∧ Step s t ∧ rank t < rank s) :
    VerifiedReset domain := by
  refine ⟨zero_mem, fun digit s t edge member => closed s t member ⟨digit, edge⟩, ?_⟩
  intro state live
  exact (reset_iff domain 25 state).mpr
    (ResetCriterion.inclusion_of_ranks Step domain (zeroFields 10) winning rank 10 25
      dead_bound dead_step win_bound win_step ((live_iff domain 10 state).mp live))

theorem reset_of_verified (domain : Set Context) (verified : VerifiedReset domain)
    (walk : ℕ → Context) (initial : walk 0 = zeroFields 10)
    (legal : ∀ i, Step (walk i) (walk (i + 1))) (i : ℕ) :
    ∃ length ≤ 25, ResetCriterion.Path Step length (walk i) (zeroFields 10) := by
  apply ResetCriterion.reset_of_inclusion Step domain (zeroFields 10) verified.1
    (fun s t member ⟨chosen, move⟩ => verified.2.1 chosen s t move member) 10 25 _ walk initial legal i
  intro state live
  exact (reset_iff domain 25 state).mp (verified.2.2 state ((live_iff domain 10 state).mpr live))

theorem reset_of_check (bytes : ByteArray) (accepted : check bytes = true)
    (walk : ℕ → Context) (initial : walk 0 = zeroFields 10)
    (legal : ∀ i, Step (walk i) (walk (i + 1))) (i : ℕ) :
    ∃ length ≤ 25, ResetCriterion.Path Step length (walk i) (zeroFields 10) := by
  obtain ⟨tables, root, _, verified⟩ := check_sound bytes accepted
  exact reset_of_verified {state | tables.eval root state = true} verified walk initial legal i

/-- Execute a word of decimal digits from an existing context. -/
def follow : List (Fin 10) → Context → Option Context
  | [], source => some source
  | digit :: rest, source => do
    let next ← move (digitFieldMap digit) source
    follow rest next

theorem follow_append (first second : List (Fin 10)) (source : Context) :
    follow (first ++ second) source =
      (follow first source).bind (follow second) := by
  induction first generalizing source with
  | nil => rfl
  | cons digit rest ih =>
    cases h : move (digitFieldMap digit) source with
    | none => simp [follow, h]
    | some next => simpa [follow, h] using ih next

theorem path_iff_word (n : ℕ) (source target : Context) :
    ResetCriterion.Path Step n source target ↔
      ∃ word, word.length = n ∧ follow word source = some target := by
  induction n generalizing source with
  | zero =>
    constructor
    · intro same
      exact ⟨[], rfl, congrArg some same⟩
    · rintro ⟨word, length, result⟩
      cases word with
      | nil => exact Option.some.inj result
      | cons digit rest => simp at length
  | succ n ih =>
    constructor
    · rintro ⟨next, ⟨digit, edge⟩, path⟩
      obtain ⟨rest, length, result⟩ := (ih next).mp path
      exact ⟨digit :: rest, congrArg Nat.succ length, by simpa [follow, edge] using result⟩
    · rintro ⟨word, length, result⟩
      cases word with
      | nil => simp at length
      | cons digit rest =>
        cases edge : move (digitFieldMap digit) source with
        | none => simp [follow, edge] at result
        | some next =>
          exact ⟨next, ⟨digit, edge⟩, (ih next).mpr
            ⟨rest, Nat.succ.inj length, by simpa [follow, edge] using result⟩⟩

theorem reset_word_of_check (bytes : ByteArray) (accepted : check bytes = true)
    (walk : ℕ → Context) (initial : walk 0 = zeroFields 10)
    (legal : ∀ i, Step (walk i) (walk (i + 1))) (i : ℕ) :
    ∃ word, word.length ≤ 25 ∧ follow word (walk i) = some (zeroFields 10) := by
  obtain ⟨n, bound, path⟩ := reset_of_check bytes accepted walk initial legal i
  obtain ⟨word, length, result⟩ := (path_iff_word n _ _).mp path
  exact ⟨word, length ▸ bound, result⟩

/-- The reset property used by the coverage proof. -/
def ResetWords : Prop :=
  ∀ (walk : ℕ → Context), walk 0 = zeroFields 10 →
    (∀ i, Step (walk i) (walk (i + 1))) → ∀ i,
      ∃ word, word.length ≤ 25 ∧ follow word (walk i) = some (zeroFields 10)

/-- Every context on a legal infinite walk from reset can return to reset. -/
def ResetReachability : Prop :=
  ∀ (walk : ℕ → Context), walk 0 = zeroFields 10 →
    (∀ i, Step (walk i) (walk (i + 1))) → ∀ i,
      ∃ word, follow word (walk i) = some (zeroFields 10)

theorem ResetWords.reachability (bounded : ResetWords) : ResetReachability := by
  intro walk initial legal i
  obtain ⟨word, _, reset⟩ := bounded walk initial legal i
  exact ⟨word, reset⟩

structure PolicyRow where
  digit : Fin 10
  children : Array Nat

structure PolicyDiagram where
  root : Nat
  rows : Array PolicyRow
  smallestFirst : Bool := false
  hasDefault : Bool := false

private def readPolicyChildren (bound : Nat) :
    Nat → Nat → List Nat → Array Nat → Option (Array Nat × List Nat)
  | 0, mask, tokens, children =>
    if mask = 0 then some (children, tokens) else none
  | width + 1, mask, tokens, children =>
    if mask % 2 = 0 then
      readPolicyChildren bound width (mask / 2) tokens (children.push 0)
    else match tokens with
      | [] => none
      | child :: rest =>
        if 0 < child && child ≤ bound then
          readPolicyChildren bound width (mask / 2) rest (children.push child)
        else none

private def readPolicyRows (bound : Nat) :
    Nat → List Nat → Array PolicyRow → Option (Array PolicyRow)
  | 0, tokens, rows => if tokens.isEmpty then some rows else none
  | remaining + 1, code :: rest, rows => do
    let digit := code % 16
    let mask := code / 16
    if h : digit < 10 then
      if mask = 0 then none
      else
        let (children, tail) ← readPolicyChildren bound (digitWidth digit) mask rest #[]
        readPolicyRows bound remaining tail (rows.push ⟨⟨digit, h⟩, children⟩)
    else none
  | _ + 1, [], _ => none

/-- Decode a block whose references use the full diagram's numbering. -/
def decodePolicyRows (bound count : Nat) (tokens : List Nat) : Option (Array PolicyRow) :=
  readPolicyRows bound count tokens #[]

/-- Read the native sparse policy format after unsigned-varint decoding. -/
def decodePolicy (tokens : List Nat) (smallestFirst : Bool := false)
    (hasDefault : Bool := false) : Option PolicyDiagram :=
  match tokens with
  | 11 :: root :: count :: tokens => do
    let bound := 11 + count
    if 0 < root && root ≤ bound then
      let rows ← decodePolicyRows bound count tokens
      return ⟨root, rows, smallestFirst, hasDefault⟩
    else none
  | _ => none

/-- Evaluate by decreasing field depth, even when node IDs are not topological. -/
def PolicyDiagram.labelFrom (policy : PolicyDiagram) :
    {depth : Nat} → Nat → Fields digitWidth depth → Nat
  | 0, ref, _ => if ref ≤ 11 then ref else 0
  | depth + 1, ref, state =>
    if ref ≤ 11 then ref
    else match policy.rows[ref - 12]? with
      | none => 0
      | some row =>
        if row.digit.val = depth then
          policy.labelFrom (row.children[state.1.val]?.getD 0) state.2
        else if row.digit.val < depth then
          policy.labelFrom ref state.2
        else 0

private def policyFields : {depth : Nat} → Fields digitWidth depth → Array Nat
  | 0, _ => #[]
  | _ + 1, state => (policyFields state.2).push state.1.val

private def labelAscendingFrom (read : Nat → Option PolicyRow) (fields : Array Nat) :
    Nat → Nat → Nat → Nat
  | 0, _, ref => if ref ≤ 11 then ref else 0
  | fuel + 1, minimum, ref =>
    if ref ≤ 11 then ref
    else match read (ref - 12) with
      | none => 0
      | some row =>
        if minimum ≤ row.digit.val then
          match fields[row.digit.val]? with
          | none => 0
          | some field => labelAscendingFrom read fields fuel (row.digit.val + 1)
              (row.children[field]?.getD 0)
        else 0

def PolicyDiagram.label (policy : PolicyDiagram) (state : Context) : Nat :=
  if policy.smallestFirst then labelAscendingFrom (fun index => policy.rows[index]?)
    (policyFields state) 10 0 policy.root
  else policy.labelFrom policy.root state

/-- Prefer the least legal digit that is already present in the context. -/
def defaultPolicyDigit (state : Context) : Option (Fin 10) :=
  let fields := policyFields state
  let field := fun digit : Fin 10 => fields[digit.val]?.getD 0
  let digits := List.finRange 10
  -- An overdue pending copy forces its digit. Two such copies conflict.
  match digits.filter (fun digit => field digit == 2 * (digit.val + 1)) with
  | [digit] => some digit
  | [] =>
    (digits.find? fun digit => field digit == digit.val + 1).orElse fun _ =>
      digits.find? fun digit => field digit == 0
  | _ => none

private def chooseLabel (hasDefault : Bool) (state : Context) (label : Nat) : Option (Fin 10) :=
  if hasDefault && label == 1 then defaultPolicyDigit state
  else if lower : 2 ≤ label then
    if upper : label ≤ 11 then some ⟨label - 2, by omega⟩ else none
  else none

def PolicyDiagram.choose (policy : PolicyDiagram) (state : Context) : Option (Fin 10) :=
  chooseLabel policy.hasDefault state (policy.label state)

/-- Evaluate an ascending policy using a zero-based row lookup. -/
def chooseIndexed (read : Nat → Option PolicyRow) (root : Nat) (hasDefault : Bool)
    (state : Context) : Option (Fin 10) :=
  chooseLabel hasDefault state (labelAscendingFrom read (policyFields state) 10 0 root)

theorem chooseIndexed_eq (policy : PolicyDiagram) (read : Nat → Option PolicyRow)
    (ascending : policy.smallestFirst = true)
    (agrees : ∀ index, read index = policy.rows[index]?) (state : Context) :
    chooseIndexed read policy.root policy.hasDefault state = policy.choose state := by
  rw [show read = fun index => policy.rows[index]? from funext agrees]
  simp [chooseIndexed, PolicyDiagram.choose, PolicyDiagram.label, ascending]

/-- Follow a deterministic digit policy for at most the given number of moves. -/
def policySucceeds (choose : Context → Option (Fin 10)) : Nat → Context → Bool
  | 0, state => seedMeaning true 10 state
  | fuel + 1, state =>
    if seedMeaning true 10 state then true
    else match choose state with
      | none => false
      | some digit => match move (digitFieldMap digit) state with
        | none => false
        | some next => policySucceeds choose fuel next

theorem policySucceeds_of_step (choose : Context → Option (Fin 10)) (fuel : Nat)
    (source next : Context) (digit : Fin 10)
    (picked : choose source = some digit) (edge : move (digitFieldMap digit) source = some next)
    (rest : policySucceeds choose fuel next = true) :
    policySucceeds choose (fuel + 1) source = true := by
  by_cases reset : seedMeaning true 10 source = true
  · simp [policySucceeds, reset]
  · simpa [policySucceeds, reset, picked, edge] using rest

theorem policySucceeds_sound (choose : Context → Option (Fin 10)) (fuel : Nat)
    (state : Context) (pass : policySucceeds choose fuel state = true) :
    ∃ word, word.length ≤ fuel ∧ follow word state = some (zeroFields 10) := by
  induction fuel generalizing state with
  | zero =>
    exact ⟨[], Nat.le_refl 0, congrArg some ((seedMeaning_reset 10 state).mp pass)⟩
  | succ fuel ih =>
    rw [policySucceeds] at pass
    split at pass
    · rename_i reset
      exact ⟨[], Nat.zero_le _, congrArg some ((seedMeaning_reset 10 state).mp reset)⟩
    cases picked : choose state with
    | none => simp [picked] at pass
    | some digit =>
      cases edge : move (digitFieldMap digit) state with
      | none => simp [picked, edge] at pass
      | some next =>
        have accepted : policySucceeds choose fuel next = true := by
          simpa [picked, edge] using pass
        obtain ⟨tail, bound, resets⟩ := ih next accepted
        exact ⟨digit :: tail, Nat.succ_le_succ bound, by simpa [follow, edge] using resets⟩

theorem policySucceeds_more (choose : Context → Option (Fin 10)) (fuel : Nat)
    (state : Context) (pass : policySucceeds choose fuel state = true) :
    policySucceeds choose (fuel + 1) state = true := by
  induction fuel generalizing state with
  | zero =>
    change seedMeaning true 10 state = true at pass
    simp [policySucceeds, pass]
  | succ fuel ih =>
    by_cases atZero : seedMeaning true 10 state = true
    · simp [policySucceeds, atZero]
    · cases picked : choose state with
      | none => simp [policySucceeds, atZero, picked] at pass
      | some digit =>
        cases edge : move (digitFieldMap digit) state with
        | none => simp [policySucceeds, atZero, picked, edge] at pass
        | some next =>
          have lower : policySucceeds choose fuel next = true := by
            simpa [policySucceeds, atZero, picked, edge] using pass
          simpa [policySucceeds, atZero, picked, edge] using ih next lower

theorem policySucceeds_mono (choose : Context → Option (Fin 10)) (state : Context)
    {fuel bound : Nat} (within : fuel ≤ bound) (pass : policySucceeds choose fuel state = true) :
    policySucceeds choose bound state = true := by
  induction within with
  | refl => exact pass
  | step _ ih => exact policySucceeds_more choose _ state ih

/-- Check one chosen move using a previously verified distance at its destination. -/
def policyDistanceStep (choose : Context → Option (Fin 10)) (cached : Context → Option Nat)
    (state : Context) : Option Nat := do
  if seedMeaning true 10 state then return 0
  let digit ← choose state
  let next ← move (digitFieldMap digit) state
  let distance ← cached next
  return distance + 1

theorem policyDistanceStep_sound (choose : Context → Option (Fin 10))
    (cached : Context → Option Nat)
    (verified : ∀ s n, cached s = some n → policySucceeds choose n s = true)
    (state : Context) (distance : Nat)
    (pass : policyDistanceStep choose cached state = some distance) :
    policySucceeds choose distance state = true := by
  by_cases atZero : seedMeaning true 10 state = true
  · have zero : distance = 0 := (Option.some.inj (by
      simpa [policyDistanceStep, atZero] using pass : some 0 = some distance)).symm
    subst distance
    exact atZero
  · cases picked : choose state with
    | none => simp [policyDistanceStep, atZero, picked] at pass
    | some digit =>
      cases edge : move (digitFieldMap digit) state with
      | none => simp [policyDistanceStep, atZero, picked, edge] at pass
      | some next =>
        cases previous : cached next with
        | none => simp [policyDistanceStep, atZero, picked, edge, previous] at pass
        | some lower =>
          have same : distance = lower + 1 := (Option.some.inj (by
            simpa [policyDistanceStep, atZero, picked, edge, previous] using pass :
              some (lower + 1) = some distance)).symm
          subst distance
          simpa [policySucceeds, atZero, picked, edge] using verified next lower previous

private def contextKey : {depth : Nat} → Fields digitWidth depth → Nat
  | 0, _ => 0
  | depth + 1, state => state.1.val + digitWidth depth * contextKey state.2

private theorem contextKey_injective (depth : Nat) :
    Function.Injective (contextKey (depth := depth)) := by
  induction depth with
  | zero =>
    intro a b _
    cases a
    cases b
    rfl
  | succ depth ih =>
    rintro ⟨a, lower⟩ ⟨b, upper⟩ same
    change a.val + digitWidth depth * contextKey lower =
      b.val + digitWidth depth * contextKey upper at same
    have widthPositive : 0 < digitWidth depth := Nat.zero_lt_of_lt a.isLt
    have head : a.val = b.val := by
      simpa [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using
        congrArg (· % digitWidth depth) same
    have tail : contextKey lower = contextKey upper := by
      simpa [Nat.add_mul_div_left _ _ widthPositive, Nat.div_eq_of_lt a.isLt,
        Nat.div_eq_of_lt b.isLt] using congrArg (· / digitWidth depth) same
    exact Prod.ext (Fin.ext head) (ih tail)

abbrev PolicyCache := Std.TreeMap Nat Nat

def PolicyCache.lookup (cache : PolicyCache) (state : Context) : Option Nat :=
  cache[contextKey state]?

def PolicyCache.record (cache : PolicyCache) (state : Context) (distance : Nat) : PolicyCache :=
  cache.insert (contextKey state) distance

def PolicyCache.Verified (cache : PolicyCache) (choose : Context → Option (Fin 10)) : Prop :=
  ∀ state n, cache.lookup state = some n → policySucceeds choose n state = true

theorem PolicyCache.record_verified (cache : PolicyCache) (choose : Context → Option (Fin 10))
    (verified : cache.Verified choose) (state : Context) (distance : Nat)
    (successful : policySucceeds choose distance state = true) :
    (cache.record state distance).Verified choose := by
  intro source n found
  unfold PolicyCache.record PolicyCache.lookup at found
  rw [Std.TreeMap.getElem?_insert] at found
  split at found
  · rename_i same
    have equal : state = source := contextKey_injective 10 (Std.LawfulEqCmp.eq_of_compare same)
    subst source
    exact Option.some.inj found ▸ successful
  · exact verified source n found

/-- Compute a distance on demand and share every checked suffix with later starts. -/
def cachedPolicyRun (choose : Context → Option (Fin 10)) :
    Nat → Context → PolicyCache → Option (Nat × PolicyCache)
  | fuel, state, cache => do
    match cache.lookup state with
    | some distance => if distance ≤ fuel then some (distance, cache) else none
    | none =>
      if seedMeaning true 10 state then some (0, cache.record state 0)
      else match fuel with
        | 0 => none
        | remaining + 1 => do
          let digit ← choose state
          let next ← move (digitFieldMap digit) state
          let (distance, updated) ← cachedPolicyRun choose remaining next cache
          return (distance + 1, updated.record state (distance + 1))

theorem cachedPolicyRun_sound (choose : Context → Option (Fin 10)) (fuel : Nat)
    (state : Context) (cache updated : PolicyCache) (distance : Nat)
    (verified : cache.Verified choose)
    (pass : cachedPolicyRun choose fuel state cache = some (distance, updated)) :
    distance ≤ fuel ∧ policySucceeds choose distance state = true ∧ updated.Verified choose := by
  induction fuel generalizing state cache updated distance
  all_goals rw [cachedPolicyRun] at pass
  all_goals
    cases hit : cache.lookup state with
    | some known =>
      rw [hit] at pass
      change (if known ≤ _ then some (known, cache) else none) = some (distance, updated) at pass
      split at pass
      · rename_i within
        cases pass
        exact ⟨within, verified state _ hit, verified⟩
      · contradiction
    | none =>
      rw [hit] at pass
      change (if seedMeaning true 10 state then some (0, cache.record state 0) else _) =
        some (distance, updated) at pass
      split at pass
      · rename_i reset
        cases pass
        exact ⟨Nat.zero_le _, reset, cache.record_verified choose verified state 0 reset⟩
      · first
        | contradiction
        | rename_i remaining ih notZero
          cases picked : choose state with
          | none => simp [picked] at pass
          | some digit =>
            cases edge : move (digitFieldMap digit) state with
            | none => simp [picked, edge] at pass
            | some next =>
              cases lower : cachedPolicyRun choose remaining next cache with
              | none => simp [picked, edge, lower] at pass
              | some found =>
                obtain ⟨steps, nextCache⟩ := found
                have same : some (steps + 1, nextCache.record state (steps + 1)) =
                    some (distance, updated) := by
                  simpa [picked, edge, lower] using pass
                cases same
                obtain ⟨within, success, nextVerified⟩ := ih next cache nextCache steps verified lower
                have successHere : policySucceeds choose (steps + 1) state = true := by
                  simpa [policySucceeds, notZero, picked, edge] using success
                exact ⟨Nat.succ_le_succ within, successHere,
                  nextCache.record_verified choose nextVerified state (steps + 1) successHere⟩

/-- States admitted by a backward replay that only starts moves inside the domain. -/
def policyLevel (domain : Set Context) (choose : Context → Option (Fin 10)) :
    Nat → Context → Prop
  | 0, state => state = zeroFields 10
  | fuel + 1, state =>
    state = zeroFields 10 ∨
      (state ∈ domain ∧ ∃ digit next, choose state = some digit ∧
        move (digitFieldMap digit) state = some next ∧ policyLevel domain choose fuel next)

theorem policyLevel_succeeds (domain : Set Context) (choose : Context → Option (Fin 10))
    (fuel : Nat) (state : Context) (member : policyLevel domain choose fuel state) :
    policySucceeds choose fuel state = true := by
  induction fuel generalizing state with
  | zero => exact (seedMeaning_reset 10 state).mpr member
  | succ fuel ih =>
    rcases member with reset | ⟨_, digit, next, picked, edge, lower⟩
    · have atZero := (seedMeaning_reset 10 state).mpr reset
      simp [policySucceeds, atZero]
    · by_cases atZero : seedMeaning true 10 state = true
      · simp [policySucceeds, atZero]
      · simpa [policySucceeds, atZero, picked, edge] using ih next lower

theorem policyLevel_next (domain : Set Context) (choose : Context → Option (Fin 10))
    (fuel : Nat) (state : Context) :
    policyLevel domain choose fuel state → policyLevel domain choose (fuel + 1) state := by
  induction fuel generalizing state with
  | zero => exact Or.inl
  | succ fuel ih =>
    rintro (reset | ⟨member, digit, next, picked, edge, lower⟩)
    · exact Or.inl reset
    · exact Or.inr ⟨member, digit, next, picked, edge, ih next lower⟩

theorem policyLevel_succ_iff (domain : Set Context) (choose : Context → Option (Fin 10))
    (fuel : Nat) (state : Context) :
    policyLevel domain choose (fuel + 1) state ↔
      policyLevel domain choose fuel state ∨
        (state ∈ domain ∧ ∃ digit next, choose state = some digit ∧
          move (digitFieldMap digit) state = some next ∧ policyLevel domain choose fuel next) := by
  constructor
  · rintro (reset | edge)
    · left
      cases fuel with
      | zero => exact reset
      | succ fuel => exact Or.inl reset
    · exact Or.inr edge
  · rintro (previous | edge)
    · exact policyLevel_next domain choose fuel state previous
    · exact Or.inr edge

theorem resetWords_of_policy (domain : Set Context) (choose : Context → Option (Fin 10))
    (initial : zeroFields 10 ∈ domain)
    (closed : ∀ s t, s ∈ domain → Step s t → t ∈ domain)
    (verified : ∀ s ∈ ResetCriterion.exactLevels Step domain 10, policySucceeds choose 25 s = true) :
    ResetWords := by
  intro walk start legal i
  have member (j : Nat) : walk j ∈ domain := by
    induction j with
    | zero => rw [start]; exact initial
    | succ j ih => exact closed _ _ ih (legal j)
  have live := (ResetCriterion.exactLevels_iff Step domain closed 10 (walk i) (member i)).mpr
    ⟨_, ResetCriterion.path_of_walk Step walk legal i 10⟩
  exact policySucceeds_sound choose 25 (walk i) (verified _ live)

/-- Visit accepted contexts without materializing the list of diagram paths. -/
def checkDiagramStates (tables : Tables) :
    (depth : Nat) → Nat → (Fields digitWidth depth → Bool) → Bool
  | 0, root, check => root != 1 || check PUnit.unit
  | depth + 1, root, check =>
    root == 0 || (List.finRange (digitWidth depth)).all fun field =>
      checkDiagramStates tables depth (tables.child depth root field.val)
        (fun tail => check (field, tail))

theorem checkDiagramStates_sound (tables : Tables) (depth root : Nat)
    (check : Fields digitWidth depth → Bool)
    (pass : checkDiagramStates tables depth root check = true)
    (state : Fields digitWidth depth) (member : tables.eval root state = true) :
    check state = true := by
  induction depth generalizing root with
  | zero =>
    have terminal : root = 1 := beq_iff_eq.mp member
    subst root
    cases state
    simpa [checkDiagramStates] using pass
  | succ depth ih =>
    obtain ⟨head, tail⟩ := state
    have nonempty : root ≠ 0 := by
      intro empty
      rw [empty, tables.eval_zero (depth + 1) (head, tail)] at member
      contradiction
    rw [checkDiagramStates, Bool.or_eq_true] at pass
    have checked := pass.resolve_left fun empty => nonempty (beq_iff_eq.mp empty)
    have child := List.all_eq_true.mp checked head (List.mem_finRange head)
    exact ih _ _ child tail member

/-- Visit accepted contexts, threading the successful visitor's state. -/
def foldDiagramStatesWith (child : Nat → Nat → Nat → Nat) {α : Type} :
    (depth : Nat) → Nat → (Fields digitWidth depth → α → Option α) → α → Option α
  | 0, root, visit, acc => if root = 1 then visit PUnit.unit acc else some acc
  | depth + 1, root, visit, acc =>
    if root = 0 then some acc else
      (List.finRange (digitWidth depth)).foldlM (fun current field =>
        foldDiagramStatesWith child depth (child depth root field.val)
          (fun tail => visit (field, tail)) current) acc

def foldDiagramStates (tables : Tables) {α : Type} :=
  foldDiagramStatesWith (α := α) tables.child

private theorem foldVisits_sound {α β : Type} (fields : List β)
    (visit : α → β → Option α) (inv : α → Prop) (valid : β → Prop)
    (step : ∀ a field b, inv a → visit a field = some b → inv b ∧ valid field)
    (start finish : α) (initial : inv start) (pass : fields.foldlM visit start = some finish) :
    inv finish ∧ ∀ field ∈ fields, valid field := by
  induction fields generalizing start with
  | nil =>
    change some start = some finish at pass
    cases pass
    exact ⟨initial, by simp⟩
  | cons field rest ih =>
    change (visit start field >>= rest.foldlM visit) = some finish at pass
    cases transition : visit start field with
    | none => simp [transition] at pass
    | some next =>
      have checked := step start field next initial transition
      have lower := ih next checked.1 (by simpa [transition] using pass)
      refine ⟨lower.1, ?_⟩
      intro current member
      rcases List.mem_cons.mp member with rfl | inRest
      · exact checked.2
      · exact lower.2 current inRest

theorem foldDiagramStatesWith_sound (tables : Tables) (child : Nat → Nat → Nat → Nat)
    {α : Type} (depth root : Nat)
    (agrees : ∀ layer < depth, ∀ id field, child layer id field = tables.child layer id field)
    (visit : Fields digitWidth depth → α → Option α) (inv : α → Prop)
    (valid : Fields digitWidth depth → Prop)
    (step : ∀ s a b, inv a → visit s a = some b → inv b ∧ valid s)
    (start finish : α) (initial : inv start)
    (pass : foldDiagramStatesWith child depth root visit start = some finish) :
    inv finish ∧ ∀ s, tables.eval root s = true → valid s := by
  induction depth generalizing root start finish with
  | zero =>
    by_cases active : root = 1
    · have checked := step PUnit.unit start finish initial
        (by simpa [foldDiagramStatesWith, active] using pass)
      refine ⟨checked.1, ?_⟩
      intro state _
      cases state
      exact checked.2
    · have same : start = finish := by simpa [foldDiagramStatesWith, active] using pass
      subst finish
      exact ⟨initial, fun _ member => (active (beq_iff_eq.mp member)).elim⟩
  | succ depth ih =>
    by_cases empty : root = 0
    · have same : start = finish := by simpa [foldDiagramStatesWith, empty] using pass
      subst finish
      refine ⟨initial, ?_⟩
      intro state member
      rw [empty, tables.eval_zero (depth + 1) state] at member
      contradiction
    rw [foldDiagramStatesWith, if_neg empty] at pass
    simp only [agrees depth (Nat.lt_succ_self _)] at pass
    have checked := foldVisits_sound _ _ inv
      (fun field => ∀ tail, tables.eval (tables.child depth root field.val) tail = true →
        valid (field, tail))
      (fun a field b ready passed =>
        ih _ (fun layer low => agrees layer (Nat.lt_succ_of_lt low)) _ _
          (fun s x y => step (field, s) x y) a b ready passed)
      start finish initial pass
    refine ⟨checked.1, ?_⟩
    rintro ⟨head, tail⟩ member
    exact checked.2 head (List.mem_finRange head) tail member

theorem foldDiagramStates_sound (tables : Tables) {α : Type} (depth root : Nat)
    (visit : Fields digitWidth depth → α → Option α) (inv : α → Prop)
    (valid : Fields digitWidth depth → Prop)
    (step : ∀ s a b, inv a → visit s a = some b → inv b ∧ valid s)
    (start finish : α) (initial : inv start)
    (pass : foldDiagramStates tables depth root visit start = some finish) :
    inv finish ∧ ∀ s, tables.eval root s = true → valid s :=
  foldDiagramStatesWith_sound tables tables.child depth root (fun _ _ _ _ => rfl)
    visit inv valid step start finish initial pass

def checkCachedPolicy (tables : Tables) (root : Nat) (policy : PolicyDiagram) : Bool :=
  (foldDiagramStates tables 10 root
    (fun s cache => (cachedPolicyRun policy.choose 25 s cache).map Prod.snd) {}).isSome

theorem checkCachedPolicy_sound (tables : Tables) (root : Nat) (policy : PolicyDiagram)
    (pass : checkCachedPolicy tables root policy = true)
    (state : Context) (member : tables.eval root state = true) :
    policySucceeds policy.choose 25 state = true := by
  let visit := fun s cache => (cachedPolicyRun policy.choose 25 s cache).map Prod.snd
  change (foldDiagramStates tables 10 root visit {}).isSome = true at pass
  cases run : foldDiagramStates tables 10 root visit {} with
  | none => simp [run] at pass
  | some finish =>
    have initial : ({} : PolicyCache).Verified policy.choose := by
      intro source distance found
      simp [PolicyCache.lookup] at found
    have check s a b (ready : a.Verified policy.choose) (accepted : visit s a = some b) :
        b.Verified policy.choose ∧ policySucceeds policy.choose 25 s = true := by
      cases result : cachedPolicyRun policy.choose 25 s a with
      | none => simp [visit, result] at accepted
      | some found =>
        obtain ⟨distance, updated⟩ := found
        have same : updated = b := by simpa [visit, result] using accepted
        subst b
        obtain ⟨within, success, verified⟩ :=
          cachedPolicyRun_sound policy.choose 25 s a updated distance ready result
        exact ⟨verified, policySucceeds_mono policy.choose s within success⟩
    exact (foldDiagramStates_sound tables 10 root visit _ _ check {} finish initial run).2 state member

/-- Compute the ten live levels with no reset seed. -/
def buildLiveDiagram (domain : Nat) : StateM Store (Option (Nat × Nat × Nat)) :=
  restrictedRounds (List.replicate 10 true) domain domain 0

theorem buildLiveDiagram_sound (store : Store) (domain d l r : Nat)
    (ready : store.Ready SetOp.union.memoSpec) (valid : domain ≤ store.tables.maxRef 10)
    (pass : ((buildLiveDiagram domain).run store).1 = some (d, l, r))
    (state : Context) :
    ((buildLiveDiagram domain).run store).2.tables.eval l state = true ↔
      state ∈ ResetCriterion.exactLevels Step {s | store.tables.eval domain s = true} 10 := by
  unfold buildLiveDiagram at pass ⊢
  let reachable : Context → Prop := fun s => store.tables.eval domain s = true
  have start : LevelsAt store domain domain 0 reachable reachable (fun _ => False) :=
    ⟨ready, valid, valid, Nat.zero_le _, fun _ => Iff.rfl, fun _ => Iff.rfl,
      fun s => by rw [store.tables.eval_zero 10 s]; simp⟩
  have final := restrictedRounds_sound (List.replicate 10 true) store domain domain 0 d l r
    0 0 start pass
  have count : 0 + (List.replicate 10 true).count true = 10 := by decide
  rw [count] at final
  exact (final.liveEval state).trans (live_iff reachable 10 state)

/-- Derive the live set from the domain before checking the policy. -/
def checkDerivedPolicy (store : Store) (domain : Nat) (policy : PolicyDiagram) : Bool :=
  let live := (buildLiveDiagram domain).run store
  match live.1 with
  | none => false
  | some (_, root, _) => checkCachedPolicy live.2.tables root policy

theorem checkDerivedPolicy_sound (store : Store) (domain : Nat) (policy : PolicyDiagram)
    (ready : store.Ready SetOp.union.memoSpec) (valid : domain ≤ store.tables.maxRef 10)
    (initial : store.tables.eval domain (zeroFields 10) = true)
    (closed : ∀ s t : Context, store.tables.eval domain s = true → Step s t →
      store.tables.eval domain t = true)
    (pass : checkDerivedPolicy store domain policy = true) : ResetWords := by
  apply resetWords_of_policy {s | store.tables.eval domain s = true} policy.choose initial closed
  intro state member
  unfold checkDerivedPolicy at pass
  cases run : ((buildLiveDiagram domain).run store).1 with
  | none => simp [run] at pass
  | some roots =>
    obtain ⟨d, l, r⟩ := roots
    have accepted : checkCachedPolicy ((buildLiveDiagram domain).run store).2.tables l policy =
        true := by simpa [run] using pass
    have live := (buildLiveDiagram_sound store domain d l r ready valid run state).mpr member
    exact checkCachedPolicy_sound _ l policy accepted state live

/-- Check domain closure by computing the set of possible escapes. -/
def checkPolicyTables (tables : Tables) (root : Nat) (policy : PolicyDiagram) : Bool :=
  if tables.size = 10 ∧ root ≤ tables.maxRef 10 then
    let store := Store.ofTables tables
    closedCheck tables && ((verifyRestrictedStart root).run store).1.isSome &&
      checkDerivedPolicy store root policy
  else false

private theorem policyStore_ready (tables : Tables) (layers : tables.size = 10)
    (rowsValid : tables.Closed digitWidth) :
    (Store.ofTables tables).Ready SetOp.union.memoSpec := by
  refine ⟨?_, ?_, Store.ofTables_index_sound tables, rowsValid, ?_⟩
  · exact Nat.le_of_eq layers.symm
  · simp [Store.ofTables, layers]
  · intro depth left right result hit
    simp [Store.ofTables] at hit

/-- Use one simulation per digit to establish closure for the policy proof. -/
theorem policyTables_of_scans (tables : Tables) (root : Nat) (policy : PolicyDiagram)
    (layers : tables.size = 10) (rootValid : root ≤ tables.maxRef 10)
    (rowsValid : tables.Closed digitWidth)
    (initial : tables.eval root (zeroFields 10) = true)
    (passes : ∀ digit : Fin 10, tables.scanPairs tables (digitFieldMap digit) 10
      [(root, root)] = true)
    (succeeds : checkDerivedPolicy (Store.ofTables tables) root policy = true) : ResetWords := by
  apply checkDerivedPolicy_sound (Store.ofTables tables) root policy
    (policyStore_ready tables layers rowsValid) rootValid initial _ succeeds
  intro source dest member ⟨digit, edge⟩
  exact tables.scanPairs_sound tables (digitFieldMap digit) 10 [(root, root)]
    (passes digit) root root (by simp) source dest edge member

/-- Use separate proofs of row validity, closure and policy success. -/
theorem policyTables_of_checks (tables : Tables) (root : Nat) (policy : PolicyDiagram)
    (layers : tables.size = 10) (rootValid : root ≤ tables.maxRef 10)
    (rowsValid : tables.Closed digitWidth)
    (started : ((verifyRestrictedStart root).run (Store.ofTables tables)).1.isSome = true)
    (succeeds : checkDerivedPolicy (Store.ofTables tables) root policy = true) : ResetWords := by
  let store := Store.ofTables tables
  have ready := policyStore_ready tables layers rowsValid
  change ((verifyRestrictedStart root).run store).1.isSome = true at started
  cases setup : ((verifyRestrictedStart root).run store).1 with
  | none => simp [setup] at started
  | some reset =>
    have verified := verifyRestrictedStart_sound store root reset ready rootValid setup
    apply checkDerivedPolicy_sound store root policy ready rootValid verified.2.2.2.2.2.1 _ succeeds
    intro s t member ⟨digit, edge⟩
    exact verified.2.2.2.2.2.2 digit s t edge member

theorem checkPolicyTables_sound (tables : Tables) (root : Nat) (policy : PolicyDiagram)
    (pass : checkPolicyTables tables root policy = true) : ResetWords := by
  unfold checkPolicyTables at pass
  by_cases valid : tables.size = 10 ∧ root ≤ tables.maxRef 10
  · simp only [if_pos valid, Bool.and_eq_true] at pass
    exact policyTables_of_checks tables root policy valid.1 valid.2
      (closedCheck_sound tables pass.1.1) pass.1.2 pass.2
  · simp [valid] at pass

theorem resetWords_of_policyDiagram (domain : Set Context) (policy : PolicyDiagram)
    (liveTables : Tables) (liveRoot : Nat)
    (initial : zeroFields 10 ∈ domain)
    (closed : ∀ s t, s ∈ domain → Step s t → t ∈ domain)
    (containsLive : ∀ s ∈ ResetCriterion.exactLevels Step domain 10,
      liveTables.eval liveRoot s = true)
    (pass : checkDiagramStates liveTables 10 liveRoot (policySucceeds policy.choose 25) = true) :
    ResetWords := by
  apply resetWords_of_policy domain policy.choose initial closed
  intro state live
  exact checkDiagramStates_sound liveTables 10 liveRoot _ pass state (containsLive state live)

theorem reset_words_of_verified (domain : Set Context) (verified : VerifiedReset domain) :
    ResetWords := by
  intro walk initial legal i
  obtain ⟨n, bound, path⟩ := reset_of_verified domain verified walk initial legal i
  obtain ⟨word, length, result⟩ := (path_iff_word n _ _).mp path
  exact ⟨word, length ▸ bound, result⟩

theorem reset_words_of_tables (tables : Tables) (root : ℕ)
    (accepted : checkTables tables root = true) : ResetWords :=
  reset_words_of_verified {state | tables.eval root state = true}
    (checkTables_sound tables root accepted)

end CertificateReset
