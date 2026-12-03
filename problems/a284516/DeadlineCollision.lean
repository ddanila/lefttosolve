import CertificateReset

namespace DeadlineCollision

open DiagramPreimage DiagramPreimage.Replay CertificateReset

def fieldAt {width : Nat → Nat} :
    {n : Nat} → Fields width n → (i : Fin n) → Fin (width i.val)
  | 0, _, i => Fin.elim0 i
  | _ + 1, state, i => Fin.lastCases
    (motive := fun j => Fin (width j.val)) state.1 (fun j => fieldAt state.2 j) i

private theorem fields_ofFn {width : Nat → Nat} {n : Nat} (state : Fields width n) :
    Fields.ofFn n (fieldAt state) = state := by
  induction n with
  | zero => cases state; rfl
  | succ n ih =>
    obtain ⟨head, tail⟩ := state
    change (fieldAt (width := width) (n := n + 1) (head, tail) (Fin.last n),
      Fields.ofFn n (fun i => fieldAt (width := width) (n := n + 1) (head, tail) i.castSucc)) = (head, tail)
    simp [fieldAt, ih tail]

private theorem move_field {width : Nat → Nat} {n : Nat} (fields : FieldMap width)
    (source dest : Fields width n) (edge : move fields source = some dest) (i : Fin n) :
    fields i.val (fieldAt source i) = some (fieldAt dest i) := by
  apply (move_ofFn_iff fields n (fieldAt source) (fieldAt dest)).mp _ i
  simpa only [fields_ofFn] using edge

/-- A pending field must be selected after this many intervening moves. -/
def PendingIn (digit delay : Nat) (value : Fin (digitWidth digit)) : Prop :=
  digit + 1 < value.val ∧ value.val + delay = 2 * (digit + 1)

private theorem due_selected (chosen : Fin 10) (digit : Nat)
    (before after : Fin (digitWidth digit)) (due : PendingIn digit 0 before)
    (edge : digitFieldMap chosen digit before = some after) : digit = chosen.val := by
  have overdue : before.val = 2 * (digit + 1) := by simpa using due.2
  by_cases selected : digit = chosen.val
  · exact selected
  · simp [digitFieldMap, selected, overdue] at edge

private def overdueDigit : {n : Nat} → Fields digitWidth n → Option (Fin n)
  | 0, _ => none
  | n + 1, (head, tail) =>
    if head.val = 2 * (n + 1) then some (Fin.last n)
    else (overdueDigit tail).map Fin.castSucc

private theorem overdueDigit_sound {n : Nat} (state : Fields digitWidth n) (digit : Fin n)
    (found : overdueDigit state = some digit) :
    (fieldAt state digit).val = 2 * (digit.val + 1) := by
  induction n with
  | zero => exact Fin.elim0 digit
  | succ n ih =>
    obtain ⟨head, tail⟩ := state
    rw [overdueDigit] at found
    split at found
    · rename_i due
      cases found
      simpa [fieldAt] using due
    · cases h : overdueDigit tail with
      | none => simp [h] at found
      | some lower =>
        simp only [h, Option.map_some, Option.some.injEq] at found
        subst digit
        simpa [fieldAt] using ih tail lower h

/-- Take a forced move directly and consult the supplied policy on other states. -/
def forcedPolicy (choose : Context → Option (Fin 10)) (state : Context) : Option (Fin 10) :=
  (overdueDigit state).orElse fun _ => choose state

theorem policySucceeds_forced (choose : Context → Option (Fin 10)) (fuel : Nat)
    (state : Context) (pass : policySucceeds choose fuel state = true) :
    policySucceeds (forcedPolicy choose) fuel state = true := by
  induction fuel generalizing state with
  | zero => exact pass
  | succ fuel ih =>
    rw [policySucceeds] at pass
    split at pass
    · simp [policySucceeds, *]
    · cases picked : choose state with
      | none => simp [picked] at pass
      | some digit =>
        cases edge : move (digitFieldMap digit) state with
        | none => simp [picked, edge] at pass
        | some next =>
          simp only [picked, edge] at pass
          have pickedForced : forcedPolicy choose state = some digit := by
            cases due : overdueDigit state with
            | none => simpa [forcedPolicy, due] using picked
            | some forced =>
              have value := overdueDigit_sound state forced due
              have pending : PendingIn forced.val 0 (fieldAt state forced) := by
                constructor <;> omega
              have equal : forced = digit := Fin.ext
                (due_selected digit _ _ _ pending (move_field _ _ _ edge forced))
              simp [forcedPolicy, due, equal]
          exact policySucceeds_of_step _ fuel state next digit pickedForced edge (ih next pass)

private theorem pending_after_move (chosen : Fin 10) (digit delay : Nat)
    (before after : Fin (digitWidth digit)) (waiting : PendingIn digit (delay + 1) before)
    (edge : digitFieldMap chosen digit before = some after) : PendingIn digit delay after := by
  have above := waiting.1
  have total := waiting.2
  have agePositive : 0 < before.val - (digit + 1) := by omega
  have ageEarly : before.val - (digit + 1) < digit + 1 := by omega
  have notOverdue : before.val ≠ 2 * (digit + 1) := by omega
  by_cases selected : digit = chosen.val
  · simp only [digitFieldMap, if_pos selected, if_pos above, if_neg agePositive.ne',
      if_neg ageEarly.ne] at edge
    contradiction
  · simp [digitFieldMap, selected, above, notOverdue, agePositive, ageEarly] at edge
    have value : after.val = before.val + 1 := by
      exact (congrArg Fin.val edge).symm
    exact ⟨by omega, by omega⟩

theorem no_path_of_collision (delay : Nat) (source target : Context) (a b : Fin 10)
    (distinct : a ≠ b)
    (left : PendingIn a.val delay (fieldAt source a))
    (right : PendingIn b.val delay (fieldAt source b)) :
    ¬ ResetCriterion.Path Step (delay + 1) source target := by
  induction delay generalizing source with
  | zero =>
    rintro ⟨next, ⟨chosen, edge⟩, _⟩
    exact distinct (Fin.ext ((due_selected chosen _ _ _ left (move_field _ _ _ edge a)).trans
      (due_selected chosen _ _ _ right (move_field _ _ _ edge b)).symm))
  | succ delay ih =>
    rintro ⟨next, ⟨chosen, edge⟩, later⟩
    exact ih next
      (pending_after_move chosen _ _ _ _ left (move_field _ _ _ edge a))
      (pending_after_move chosen _ _ _ _ right (move_field _ _ _ edge b)) later

theorem walk_deadlines_distinct (walk : Nat → Context)
    (legal : ∀ i, Step (walk i) (walk (i + 1))) (start delay : Nat) (a b : Fin 10)
    (left : PendingIn a.val delay (fieldAt (walk start) a))
    (right : PendingIn b.val delay (fieldAt (walk start) b)) : a = b := by
  by_contra distinct
  exact no_path_of_collision delay _ _ a b distinct left right
    (ResetCriterion.path_of_walk Step walk legal start (delay + 1))

private def deadline {n : Nat} (state : Fields digitWidth n) (digit : Fin n) : Option Nat :=
  let value := (fieldAt state digit).val
  if digit.val + 1 < value then some (2 * (digit.val + 1) - value) else none

private theorem pending_of_deadline (state : Context) (digit : Fin 10) (delay : Nat)
    (found : delay ∈ deadline state digit) : PendingIn digit.val delay (fieldAt state digit) := by
  unfold deadline at found
  dsimp only at found
  split at found
  · rename_i pending
    have same : 2 * (digit.val + 1) - (fieldAt state digit).val = delay := by
      simpa using found
    have bound : (fieldAt state digit).val < 2 * digit.val + 3 :=
      (fieldAt state digit).isLt
    refine ⟨pending, ?_⟩
    omega
  · simp at found

def pendingDeadlines : {n : Nat} → Fields digitWidth n → List Nat → List Nat
  | 0, _, deadlines => deadlines
  | n + 1, (head, tail), deadlines =>
    let value := head.val
    pendingDeadlines tail
      (if n + 1 < value then (2 * (n + 1) - value) :: deadlines else deadlines)

private theorem pendingDeadlines_eq (n : Nat) (state : Fields digitWidth n) (acc : List Nat) :
    pendingDeadlines state acc = (List.finRange n).filterMap (deadline state) ++ acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    obtain ⟨head, tail⟩ := state
    rw [pendingDeadlines, ih, List.finRange_succ_last, List.filterMap_append, List.filterMap_map]
    have lower : (deadline (n := n + 1) (head, tail)) ∘ Fin.castSucc = deadline tail := by
      funext i
      simp [deadline, fieldAt]
    rw [lower]
    by_cases pending : n + 1 < head.val <;> simp [deadline, fieldAt, pending]

/-- Reject two pending copies that require different digits at the same time. -/
def collisionFree (state : Context) : Bool :=
  decide (pendingDeadlines state []).Nodup

theorem walk_collisionFree (walk : Nat → Context) (legal : ∀ i, Step (walk i) (walk (i + 1)))
    (start : Nat) : collisionFree (walk start) = true := by
  apply decide_eq_true
  rw [pendingDeadlines_eq, List.append_nil]
  apply (List.nodup_finRange 10).filterMap
  intro a b delay left right
  exact walk_deadlines_distinct walk legal start delay a b
    (pending_of_deadline _ _ _ left) (pending_of_deadline _ _ _ right)

/-- Test for a path of the given length that avoids a deadline collision at every state. -/
def viable : Nat → Context → Bool
  | 0, state => collisionFree state
  | fuel + 1, state => collisionFree state &&
    (List.finRange 10).any fun digit =>
      match move (digitFieldMap digit) state with
      | none => false
      | some next => viable fuel next

theorem walk_viable (walk : Nat → Context) (legal : ∀ i, Step (walk i) (walk (i + 1)))
    (fuel start : Nat) : viable fuel (walk start) = true := by
  induction fuel generalizing start with
  | zero => exact walk_collisionFree walk legal start
  | succ fuel ih =>
    obtain ⟨digit, edge⟩ := legal start
    simp only [viable, Bool.and_eq_true, List.any_eq_true]
    refine ⟨walk_collisionFree walk legal start, digit, List.mem_finRange _, ?_⟩
    rw [edge]
    exact ih (start + 1)

private theorem collisionFree_of_viable (fuel : Nat) (state : Context)
    (eligible : viable fuel state = true) : collisionFree state = true := by
  cases fuel with
  | zero => exact eligible
  | succ fuel =>
    rw [viable, Bool.and_eq_true] at eligible
    exact eligible.1

theorem resetWords_of_viable_policy (domain : Set Context) (choose : Context → Option (Fin 10))
    (fuel : Nat) (initial : zeroFields 10 ∈ domain)
    (closed : ∀ s t, s ∈ domain → Step s t → t ∈ domain)
    (verified : ∀ state ∈ domain, viable fuel state = true → policySucceeds choose 25 state = true) :
    ResetWords := by
  intro walk start legal i
  have member (j : Nat) : walk j ∈ domain := by
    induction j with
    | zero => rw [start]; exact initial
    | succ j ih => exact closed _ _ ih (legal j)
  exact policySucceeds_sound choose 25 _ (verified _ (member i) (walk_viable walk legal fuel i))

/-- Unbounded reset reachability follows if each eligible state can take
a legal word to another eligible state of smaller rank. -/
theorem resetReachability_of_descent (domain : Set Context) (eligible : Context → Bool)
    (rank : Context → Nat)
    (fuel : Nat) (initial : zeroFields 10 ∈ domain)
    (closed : ∀ s t, s ∈ domain → Step s t → t ∈ domain)
    (covers : ∀ state ∈ domain, viable fuel state = true → eligible state = true)
    (descends : ∀ state ∈ domain, eligible state = true →
      state = zeroFields 10 ∨ ∃ word next, follow word state = some next ∧
        eligible next = true ∧ rank next < rank state) : ResetReachability := by
  have stays {word : List (Fin 10)} {s t : Context}
      (member : s ∈ domain) (path : follow word s = some t) : t ∈ domain := by
    induction word generalizing s with
    | nil =>
      cases Option.some.inj path
      exact member
    | cons digit rest ih =>
      cases edge : move (digitFieldMap digit) s with
      | none => simp [follow, edge] at path
      | some next =>
        exact ih (closed _ _ member ⟨digit, edge⟩) (by simpa [follow, edge] using path)
  have reset (n : Nat) (state : Context) (member : state ∈ domain)
      (allowed : eligible state = true) (scored : rank state = n) :
      ∃ word, follow word state = some (zeroFields 10) := by
    induction n using Nat.strong_induction_on generalizing state with
    | h n ih =>
      rcases descends state member allowed with atZero | ⟨word, next, path, nextEligible, lower⟩
      · exact ⟨[], by simpa [follow] using atZero⟩
      · obtain ⟨tail, tailPath⟩ := ih (rank next) (scored ▸ lower)
          next (stays member path) nextEligible rfl
        exact ⟨word ++ tail, by rw [follow_append, path]; exact tailPath⟩
  intro walk start legal i
  have member (j : Nat) : walk j ∈ domain := by
    induction j with
    | zero => rw [start]; exact initial
    | succ j ih => exact closed _ _ ih (legal j)
  exact reset _ _ (member i) (covers _ (member i) (walk_viable walk legal fuel i)) rfl

theorem resetReachability_of_viable_descent (domain : Set Context) (rank : Context → Nat)
    (fuel : Nat) (initial : zeroFields 10 ∈ domain)
    (closed : ∀ s t, s ∈ domain → Step s t → t ∈ domain)
    (descends : ∀ state ∈ domain, viable fuel state = true →
      state = zeroFields 10 ∨ ∃ word next, follow word state = some next ∧
        viable fuel next = true ∧ rank next < rank state) : ResetReachability :=
  resetReachability_of_descent domain (viable fuel) rank fuel initial closed
    (fun _ _ h => h) descends

/-- Look ahead for any legal path ending at an eligible state below the rank bound. -/
def descendsWithinUsing (eligible : Context → Bool) (rank : Context → Nat) (bound : Nat) : Nat → Context → Bool
  | 0, state => decide (rank state < bound) && eligible state
  | hops + 1, state =>
    (decide (rank state < bound) && eligible state) ||
      (List.finRange 10).any fun digit =>
        (move (digitFieldMap digit) state).any (descendsWithinUsing eligible rank bound hops)

theorem descendsWithinUsing_sound (eligible : Context → Bool) (rank : Context → Nat)
    (bound hops : Nat) (state : Context)
    (pass : descendsWithinUsing eligible rank bound hops state = true) :
    ∃ word next, follow word state = some next ∧ eligible next = true ∧ rank next < bound := by
  induction hops generalizing state with
  | zero =>
    rw [descendsWithinUsing, Bool.and_eq_true] at pass
    exact ⟨[], state, rfl, pass.2, of_decide_eq_true pass.1⟩
  | succ hops ih =>
    rw [descendsWithinUsing, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at pass
    rcases pass with ⟨lower, eligible⟩ | ⟨digit, _, stepped⟩
    · exact ⟨[], state, rfl, eligible, of_decide_eq_true lower⟩
    · cases edge : move (digitFieldMap digit) state with
      | none => simp [edge] at stepped
      | some next =>
        obtain ⟨tail, dest, path, eligible, lower⟩ := ih next (by simpa [edge] using stepped)
        exact ⟨digit :: tail, dest, by simpa [follow, edge] using path, eligible, lower⟩

def descendsWithin (rank : Context → Nat) (fuel bound : Nat) :=
  descendsWithinUsing (viable fuel) rank bound

theorem descendsWithin_sound (rank : Context → Nat) (fuel bound hops : Nat) (state : Context)
    (pass : descendsWithin rank fuel bound hops state = true) :
    ∃ word next, follow word state = some next ∧ viable fuel next = true ∧ rank next < bound :=
  descendsWithinUsing_sound (viable fuel) rank bound hops state pass

/-- Accumulate a single field's contribution to the reset potential. -/
def pendingPotentialStep (digit value : Nat) (parts : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let (count, debt, residual) := parts
  let radius := digit + 1
  let pending := radius < value
  let age := if pending then value - radius else value
  let waiting := if age = 0 then 0 else radius + 1 - age
  if digit = 0 then
    (count, debt, residual + if pending then 2 else if age = 0 then 1 else 0)
  else if pending then
    (count + 1, debt + waiting, residual + waiting + radius + 1)
  else (count, debt, residual + waiting)

/-- Compare pending nonzero obligations first, then their remaining time,
then the time until old digits are no longer relevant. -/
def pendingPotential (state : Context) : Nat :=
  let (count, debt, residual) := (List.finRange 10).foldl
    (fun parts digit => pendingPotentialStep digit.val (fieldAt state digit).val parts) (0, 0, 0)
  ((count <<< 16) ||| (debt <<< 8)) ||| residual

def checkDescentState (eligible : Context → Bool) (rank : Context → Nat) (hops : Nat) (state : Context) : Bool :=
  !eligible state || seedMeaning true 10 state ||
    (List.range hops).any fun depth => descendsWithinUsing eligible rank (rank state) (depth + 1) state

theorem checkDescentState_sound (eligible : Context → Bool) (rank : Context → Nat)
    (hops : Nat) (state : Context) (allowed : eligible state = true)
    (checked : checkDescentState eligible rank hops state = true) :
    state = zeroFields 10 ∨ ∃ word next, follow word state = some next ∧
      eligible next = true ∧ rank next < rank state := by
  simp only [checkDescentState, allowed, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, List.any_eq_true] at checked
  rcases checked with atZero | ⟨depth, _, descent⟩
  · exact Or.inl ((seedMeaning_reset 10 state).mp atZero)
  · exact Or.inr (descendsWithinUsing_sound eligible rank (rank state) (depth + 1) state descent)

theorem resetReachability_of_descent_check (tables : Tables) (root fuel hops : Nat)
    (eligible : Context → Bool) (rank : Context → Nat)
    (initial : tables.eval root (zeroFields 10) = true)
    (closed : ∀ s t : Context, tables.eval root s = true → Step s t → tables.eval root t = true)
    (covers : ∀ s, tables.eval root s = true → viable fuel s = true → eligible s = true)
    (accepted : checkDiagramStates tables 10 root (checkDescentState eligible rank hops) = true) :
    ResetReachability := by
  apply resetReachability_of_descent {s | tables.eval root s = true} eligible rank fuel initial closed covers
  intro state member allowed
  exact checkDescentState_sound eligible rank hops state allowed
    (checkDiagramStates_sound tables 10 root (checkDescentState eligible rank hops) accepted state member)

def checkViableDescentState (rank : Context → Nat) (fuel hops : Nat) :=
  checkDescentState (viable fuel) rank hops

theorem resetReachability_of_viable_descent_check (tables : Tables) (root fuel hops : Nat)
    (rank : Context → Nat)
    (initial : tables.eval root (zeroFields 10) = true)
    (closed : ∀ s t : Context, tables.eval root s = true → Step s t → tables.eval root t = true)
    (accepted : checkDiagramStates tables 10 root (checkViableDescentState rank fuel hops) = true) :
    ResetReachability :=
  resetReachability_of_descent_check tables root fuel hops (viable fuel) rank initial closed
    (fun _ _ h => h) accepted

/-- A collision-free context remains eligible unless it belongs to the excluded diagram. -/
def exclusionEligible (excluded : Context → Bool) (state : Context) : Bool :=
  collisionFree state && !excluded state

theorem exclusionEligible_of_viable (excluded : Tables) (exclusionRoot fuel : Nat)
    (rejected : checkDiagramStates excluded 10 exclusionRoot (fun s => !viable fuel s) = true)
    (state : Context) (viableState : viable fuel state = true) :
    exclusionEligible (excluded.eval exclusionRoot) state = true := by
  have safe := collisionFree_of_viable fuel state viableState
  by_cases outside : excluded.eval exclusionRoot state = true
  · have dead := checkDiagramStates_sound excluded 10 exclusionRoot
      (fun s => !viable fuel s) rejected state outside
    simp [viableState] at dead
  · simp [exclusionEligible, safe, outside]

theorem resetReachability_of_exclusion_descent (tables excluded : Tables)
    (root exclusionRoot fuel hops : Nat) (rank : Context → Nat)
    (initial : tables.eval root (zeroFields 10) = true)
    (closed : ∀ s t : Context, tables.eval root s = true → Step s t → tables.eval root t = true)
    (rejected : checkDiagramStates excluded 10 exclusionRoot (fun s => !viable fuel s) = true)
    (accepted : checkDiagramStates tables 10 root
      (checkDescentState (exclusionEligible (excluded.eval exclusionRoot)) rank hops) = true) :
    ResetReachability :=
  resetReachability_of_descent_check tables root fuel hops
    (exclusionEligible (excluded.eval exclusionRoot)) rank initial closed
    (fun state _ proof => exclusionEligible_of_viable excluded exclusionRoot fuel rejected state proof)
    accepted

/-- A state outside the ranked set must fail the finite continuation test. -/
def checkRankedState (fuel : Nat) (choose : Context → Option (Fin 10))
    (rank : Context → Option Nat) (state : Context) : Bool :=
  match rank state with
  | none => !viable fuel state
  | some distance => decide (distance ≤ 25) &&
      if seedMeaning true 10 state then true else
        match choose state with
        | none => false
        | some digit => match move (digitFieldMap digit) state with
          | none => false
          | some next => (rank next).any (fun lower => decide (lower < distance))

def checkViableRanks (tables : Tables) (root fuel : Nat)
    (choose : Context → Option (Fin 10)) (rank : Context → Option Nat) : Bool :=
  checkDiagramStates tables 10 root (checkRankedState fuel choose rank)

theorem resetWords_of_viable_ranks (tables : Tables) (root fuel : Nat)
    (choose : Context → Option (Fin 10)) (rank : Context → Option Nat)
    (initial : tables.eval root (zeroFields 10) = true)
    (closed : ∀ s t : Context, tables.eval root s = true → Step s t → tables.eval root t = true)
    (accepted : checkViableRanks tables root fuel choose rank = true) : ResetWords := by
  have checked := checkDiagramStates_sound tables 10 root (checkRankedState fuel choose rank) accepted
  have ranked (n : Nat) (state : Context) (member : tables.eval root state = true)
      (scored : rank state = some n) : policySucceeds choose n state = true := by
    induction n using Nat.strong_induction_on generalizing state with
    | h n ih =>
      have pass := checked state member
      rw [checkRankedState, scored, Bool.and_eq_true] at pass
      by_cases reset : seedMeaning true 10 state = true
      · cases n <;> simp [policySucceeds, reset]
      · cases picked : choose state with
        | none => simp [reset, picked] at pass
        | some digit =>
          cases edge : move (digitFieldMap digit) state with
          | none => simp [reset, picked, edge] at pass
          | some next =>
            cases nextRank : rank next with
            | none => simp [reset, picked, edge, nextRank] at pass
            | some lower =>
              have decrease : lower < n := by simpa [reset, picked, edge, nextRank] using pass.2
              have later := ih lower decrease next (closed state next member ⟨digit, edge⟩) nextRank
              exact policySucceeds_mono choose state (Nat.succ_le_of_lt decrease)
                (policySucceeds_of_step choose lower state next digit picked edge later)
  apply resetWords_of_viable_policy {s | tables.eval root s = true} choose fuel initial closed
  intro state member eligible
  have pass := checked state member
  cases scored : rank state with
  | none => simp [checkRankedState, scored, eligible] at pass
  | some n =>
    have bound : n ≤ 25 := by
      rw [checkRankedState, scored, Bool.and_eq_true] at pass
      exact of_decide_eq_true pass.1
    exact policySucceeds_mono choose state bound (ranked n state member scored)

private def policyHop (choose : Context → Option (Fin 10)) : Nat → Context → Option Context
  | 0, state => some state
  | steps + 1, state =>
    if seedMeaning true 10 state then some state else do
      let digit ← choose state
      let next ← move (digitFieldMap digit) state
      policyHop choose steps next

private theorem policyHop_sound (domain : Set Context) (choose : Context → Option (Fin 10))
    (closed : ∀ s t, s ∈ domain → Step s t → t ∈ domain) (steps : Nat)
    (state next : Context) (member : state ∈ domain) (hop : policyHop choose steps state = some next) :
    next ∈ domain ∧ ∀ remaining, policySucceeds choose remaining next = true →
      policySucceeds choose (steps + remaining) state = true := by
  induction steps generalizing state next with
  | zero =>
    have same : state = next := by simpa [policyHop] using hop
    subst next
    exact ⟨member, fun _ pass => by simpa using pass⟩
  | succ steps ih =>
    by_cases reset : seedMeaning true 10 state = true
    · have same : state = next := by simpa [policyHop, reset] using hop
      subst next
      exact ⟨member, fun _ _ => by simp [Nat.succ_add, policySucceeds, reset]⟩
    · cases picked : choose state with
      | none => simp [policyHop, reset, picked] at hop
      | some digit =>
        cases edge : move (digitFieldMap digit) state with
        | none => simp [policyHop, reset, picked, edge] at hop
        | some middle =>
          have later := ih middle next (closed state middle member ⟨digit, edge⟩)
            (by simpa [policyHop, reset, picked, edge] using hop)
          exact ⟨later.1, fun remaining pass => by
            simpa only [Nat.succ_add] using
              policySucceeds_of_step choose (steps + remaining) state middle digit picked edge
                (later.2 remaining pass)⟩

/-- A far context must reach a near context within the part of the budget left after the cutoff. -/
def checkBandedState (fuel cutoff : Nat) (choose : Context → Option (Fin 10))
    (band : Context → Option Bool) (state : Context) : Bool :=
  if collisionFree state then
    match band state with
    | none => !viable fuel state
    | some false => policySucceeds choose cutoff state
    | some true =>
      (policyHop choose (25 - cutoff) state).any fun next =>
        collisionFree next && (band next == some false)
  else true

theorem resetWords_of_viable_bands (tables : Tables) (root fuel cutoff : Nat)
    (bounded : cutoff ≤ 25) (choose : Context → Option (Fin 10)) (band : Context → Option Bool)
    (initial : tables.eval root (zeroFields 10) = true)
    (closed : ∀ s t : Context, tables.eval root s = true → Step s t → tables.eval root t = true)
    (accepted : checkDiagramStates tables 10 root (checkBandedState fuel cutoff choose band) = true) :
    ResetWords := by
  have checked := checkDiagramStates_sound tables 10 root (checkBandedState fuel cutoff choose band) accepted
  apply resetWords_of_viable_policy {s | tables.eval root s = true} choose fuel initial closed
  intro state member eligible
  have clean := collisionFree_of_viable fuel state eligible
  have pass := checked state member
  cases classified : band state with
  | none => simp [checkBandedState, clean, classified, eligible] at pass
  | some far =>
    cases far
    · exact policySucceeds_mono choose state bounded (by simpa [checkBandedState, clean, classified] using pass)
    · cases hop : policyHop choose (25 - cutoff) state with
      | none => simp [checkBandedState, clean, classified, hop] at pass
      | some next =>
        have target : collisionFree next = true ∧ band next = some false := by
          simpa [checkBandedState, clean, classified, hop] using pass
        have step := policyHop_sound {s | tables.eval root s = true} choose closed
          (25 - cutoff) state next member hop
        have resetNear : policySucceeds choose cutoff next = true := by
          simpa [checkBandedState, target.1, target.2] using checked next step.1
        simpa only [Nat.sub_add_cancel bounded] using step.2 cutoff resetNear

private def visitViable (fuel : Nat) (choose : Context → Option (Fin 10)) (state : Context)
    (cache : PolicyCache) : Option PolicyCache :=
  if collisionFree state then
    match cachedPolicyRun choose 25 state cache with
    | some (_, updated) => some updated
    | none => if viable fuel state then none else some cache
  else some cache

/-- Check a subtree whose remaining fields complete the fixed prefix. -/
def checkViableBranch (child : Nat → Nat → Nat → Nat) (depth root fuel : Nat) (choose : Context → Option (Fin 10))
    (complete : Fields digitWidth depth → Context) : Bool :=
  (foldDiagramStatesWith child depth root (fun state => visitViable fuel choose (complete state)) {}).isSome

theorem checkViableBranch_sound (tables : Tables) (depth root fuel : Nat)
    (child : Nat → Nat → Nat → Nat)
    (agrees : ∀ layer < depth, ∀ id field, child layer id field = tables.child layer id field)
    (choose : Context → Option (Fin 10)) (complete : Fields digitWidth depth → Context)
    (accepted : checkViableBranch child depth root fuel choose complete = true)
    (state : Fields digitWidth depth) (member : tables.eval root state = true)
    (eligible : viable fuel (complete state) = true) :
    policySucceeds choose 25 (complete state) = true := by
  let visit s := visitViable fuel choose (complete s)
  change (foldDiagramStatesWith child depth root visit {}).isSome = true at accepted
  cases run : foldDiagramStatesWith child depth root visit {} with
  | none => simp [run] at accepted
  | some finish =>
    have initial : ({} : PolicyCache).Verified choose := by
      intro source distance found
      simp [PolicyCache.lookup] at found
    have step s before after (ready : before.Verified choose) (passed : visit s before = some after) :
        after.Verified choose ∧
          (viable fuel (complete s) = true → policySucceeds choose 25 (complete s) = true) := by
      by_cases clean : collisionFree (complete s) = true
      · cases result : cachedPolicyRun choose 25 (complete s) before with
        | none =>
          by_cases eligible : viable fuel (complete s) = true
          · simp [visit, visitViable, clean, result, eligible] at passed
          · have same : before = after := by
              simpa [visit, visitViable, clean, result, eligible] using passed
            subst after
            exact ⟨ready, fun h => (eligible h).elim⟩
        | some found =>
          obtain ⟨distance, updated⟩ := found
          have same : updated = after := by simpa [visit, visitViable, clean, result] using passed
          subst after
          obtain ⟨within, success, verified⟩ :=
            cachedPolicyRun_sound choose 25 (complete s) before updated distance ready result
          exact ⟨verified, fun _ => policySucceeds_mono choose (complete s) within success⟩
      · have same : before = after := by simpa [visit, visitViable, clean] using passed
        subst after
        exact ⟨ready, fun h => (clean (collisionFree_of_viable fuel (complete s) h)).elim⟩
    exact (foldDiagramStatesWith_sound tables child depth root agrees visit _ _ step {} finish initial run).2
      state member eligible

/-- Coverage of each child gives coverage of the parent without sharing their caches. -/
theorem policyCoverage_of_children (tables : Tables) (depth root fuel : Nat)
    (choose : Context → Option (Fin 10)) (complete : Fields digitWidth (depth + 1) → Context)
    (verified : ∀ (field : Fin (digitWidth depth)) (tail : Fields digitWidth depth),
      tables.eval (tables.child depth root field.val) tail = true →
      viable fuel (complete (field, tail)) = true → policySucceeds choose 25 (complete (field, tail)) = true)
    (state : Fields digitWidth (depth + 1)) (member : tables.eval root state = true)
    (eligible : viable fuel (complete state) = true) :
    policySucceeds choose 25 (complete state) = true :=
  verified state.1 state.2 member eligible

/-- Check reset success only for contexts with a collision-free continuation. -/
def checkViableChoice (tables : Tables) (root fuel : Nat) (choose : Context → Option (Fin 10)) : Bool :=
  checkViableBranch tables.child 10 root fuel choose id

theorem checkViableChoice_sound (tables : Tables) (root fuel : Nat) (choose : Context → Option (Fin 10))
    (accepted : checkViableChoice tables root fuel choose = true)
    (state : Context) (member : tables.eval root state = true)
    (eligible : viable fuel state = true) : policySucceeds choose 25 state = true :=
  checkViableBranch_sound tables 10 root fuel tables.child (fun _ _ _ _ => rfl)
    choose id accepted state member eligible

def checkViablePolicy (tables : Tables) (root fuel : Nat) (policy : PolicyDiagram) : Bool :=
  checkViableChoice tables root fuel policy.choose

theorem checkViablePolicy_sound (tables : Tables) (root fuel : Nat) (policy : PolicyDiagram)
    (accepted : checkViablePolicy tables root fuel policy = true)
    (state : Context) (member : tables.eval root state = true)
    (eligible : viable fuel state = true) : policySucceeds policy.choose 25 state = true :=
  checkViableChoice_sound tables root fuel policy.choose accepted state member eligible

theorem resetWords_of_viable_choice (tables : Tables) (root fuel : Nat)
    (choose : Context → Option (Fin 10))
    (initial : tables.eval root (zeroFields 10) = true)
    (closed : ∀ s t : Context, tables.eval root s = true → Step s t → tables.eval root t = true)
    (accepted : checkViableChoice tables root fuel choose = true) : ResetWords :=
  resetWords_of_viable_policy {s | tables.eval root s = true} choose fuel initial closed
    (checkViableChoice_sound tables root fuel choose accepted)

theorem resetWords_of_viable_tables (tables : Tables) (root fuel : Nat) (policy : PolicyDiagram)
    (initial : tables.eval root (zeroFields 10) = true)
    (closed : ∀ s t : Context, tables.eval root s = true → Step s t → tables.eval root t = true)
    (accepted : checkViablePolicy tables root fuel policy = true) : ResetWords :=
  resetWords_of_viable_choice tables root fuel policy.choose initial closed accepted

end DeadlineCollision
