import DiagramPreimage

namespace DiagramPreimage.Replay

local notation "ℕ" => Nat

/-- The roots carried between digit preimages. -/
structure PreimageRoots where
  domain : ℕ
  target : ℕ
  carry : ℕ
  result : ℕ

def PreimageRoots.Valid (roots : PreimageRoots) (store : Store) : Prop :=
  roots.domain ≤ store.tables.maxRef 10 ∧ roots.target ≤ store.tables.maxRef 10 ∧
    roots.carry ≤ store.tables.maxRef 10 ∧ roots.result ≤ store.tables.maxRef 10

private def remapFour (maps : Array (Array (Option ℕ))) (roots : PreimageRoots) :
    Option PreimageRoots := do
  let domain ← Tables.remapRef maps 10 roots.domain
  let target ← Tables.remapRef maps 10 roots.target
  let carry ← Tables.remapRef maps 10 roots.carry
  let result ← Tables.remapRef maps 10 roots.result
  return ⟨domain, target, carry, result⟩

private theorem remapFour_sound (maps : Array (Array (Option ℕ)))
    (roots mapped : PreimageRoots) (pass : remapFour maps roots = some mapped) :
    Tables.remapRef maps 10 roots.domain = some mapped.domain ∧
    Tables.remapRef maps 10 roots.target = some mapped.target ∧
    Tables.remapRef maps 10 roots.carry = some mapped.carry ∧
    Tables.remapRef maps 10 roots.result = some mapped.result := by
  unfold remapFour at pass
  cases hd : Tables.remapRef maps 10 roots.domain
  · simp [hd] at pass
  cases ht : Tables.remapRef maps 10 roots.target
  · simp [hd, ht] at pass
  cases hc : Tables.remapRef maps 10 roots.carry
  · simp [hd, ht, hc] at pass
  cases hr : Tables.remapRef maps 10 roots.result
  · simp [hd, ht, hc, hr] at pass
  simp [hd, ht, hc, hr] at pass
  subst mapped
  exact ⟨rfl, rfl, rfl, rfl⟩

private def finishPreimageDigit (original : Store) (roots : PreimageRoots)
    (compact : Option (Array (Array (Option ℕ))) × Store) :
    Option PreimageRoots × Store :=
  match compact.1.bind (fun maps => remapFour maps roots) with
  | none => (none, original)
  | some mapped => (some mapped, compact.2)

private theorem finishPreimageDigit_sound (original : Store) (roots mapped : PreimageRoots)
    (compact : Option (Array (Array (Option ℕ))) × Store)
    (pass : (finishPreimageDigit original roots compact).1 = some mapped) :
    ∃ maps, compact.1 = some maps ∧ remapFour maps roots = some mapped ∧
      (finishPreimageDigit original roots compact).2 = compact.2 := by
  obtain ⟨mapping, next⟩ := compact
  cases mapping with
  | none => contradiction
  | some maps =>
    cases h : remapFour maps roots with
    | none => simp [finishPreimageDigit, h] at pass
    | some result =>
      have eq : result = mapped := by simpa [finishPreimageDigit, h] using pass
      subst mapped
      exact ⟨maps, rfl, h, by simp [finishPreimageDigit, h]⟩

private def PreimageRoots.compact (roots : PreimageRoots) :
    StateM Store (Option (Array (Array (Option ℕ)))) :=
  compactRoots [roots.domain, roots.target, roots.carry, roots.result]

private def PreimageRoots.pull (chosen : Fin 10) (roots : PreimageRoots) : StateM Store PreimageRoots :=
  fun store =>
    let united := (preRestrictedList roots.domain roots.target [chosen] roots.result).run store
    ({ roots with result := united.1 }, united.2)

/-- Add one digit to the restricted preimage and compact the remaining roots. -/
def compactPreimageDigit (chosen : Fin 10) (roots : PreimageRoots) :
    StateM Store (Option PreimageRoots) := fun store =>
  let pulled := (roots.pull chosen).run store
  finishPreimageDigit store pulled.1 (pulled.1.compact.run pulled.2)

section

attribute [local irreducible] compactRoots preRestrictedList

def PreimageRoots.SweepSound (digits : List (Fin 10)) (roots mapped : PreimageRoots)
    (store next : Store) : Prop :=
  next.Ready SetOp.union.memoSpec ∧ mapped.Valid next ∧
    (∀ s : Context, next.tables.eval mapped.domain s = store.tables.eval roots.domain s) ∧
    (∀ s : Context, next.tables.eval mapped.target s = store.tables.eval roots.target s) ∧
    (∀ s : Context, next.tables.eval mapped.carry s = store.tables.eval roots.carry s) ∧
    (∀ s : Context, next.tables.eval mapped.result s =
      (store.tables.eval roots.result s ||
        digits.any (fun digit => restrictedPullMeaning digit store.tables 10 roots.domain roots.target s)))

private theorem compactPulled_sound (chosen : Fin 10) (roots mapped : PreimageRoots)
    (store : Store) (ready : store.Ready SetOp.union.memoSpec) (valid : roots.Valid store)
    (united : ℕ × Store)
    (unionSound : ResultSound store SetOp.union.memoSpec 10
      (fun state => store.tables.eval roots.result state ||
        [chosen].any (fun digit => restrictedPullMeaning digit store.tables 10 roots.domain roots.target state))
      united)
    (pass : (finishPreimageDigit store { roots with result := united.1 }
      (({ roots with result := united.1 } : PreimageRoots).compact.run united.2)).1 = some mapped) :
    let pulled : PreimageRoots := { roots with result := united.1 }
    PreimageRoots.SweepSound [chosen] roots mapped store
      (finishPreimageDigit store pulled (pulled.compact.run united.2)).2 := by
  obtain ⟨dv, tv, cv, _⟩ := valid
  let pulled : PreimageRoots := { roots with result := united.1 }
  let compact := (pulled.compact.run united.2)
  change (finishPreimageDigit store pulled compact).1 = some mapped at pass
  obtain ⟨maps, hmaps, hremap, hnext⟩ := finishPreimageDigit_sound store pulled mapped compact pass
  obtain ⟨cd, ct, cc, cr⟩ := remapFour_sound maps pulled mapped hremap
  have sound := compactRoots_sound united.2 _ maps unionSound.ready.closed hmaps
  have grow := unionSound.growth
  obtain ⟨dBound, dEval⟩ := sound.2 _ _ (Nat.le_trans dv (grow.bounds 10)) cd
  obtain ⟨tBound, tEval⟩ := sound.2 _ _ (Nat.le_trans tv (grow.bounds 10)) ct
  obtain ⟨cBound, cEval⟩ := sound.2 _ _ (Nat.le_trans cv (grow.bounds 10)) cc
  obtain ⟨rBound, rEval⟩ := sound.2 _ _ unionSound.valid cr
  change PreimageRoots.SweepSound [chosen] roots mapped store (finishPreimageDigit store pulled compact).2
  rw [hnext]
  refine ⟨sound.1, ⟨dBound, tBound, cBound, rBound⟩,
    fun s => (dEval s).trans (grow.eval ready.closed 10 _ dv s),
    fun s => (tEval s).trans (grow.eval ready.closed 10 _ tv s),
    fun s => (cEval s).trans (grow.eval ready.closed 10 _ cv s), fun s => ?_⟩
  exact (rEval s).trans (unionSound.eval s)

theorem compactPreimageDigit_sound (chosen : Fin 10) (roots mapped : PreimageRoots)
    (store : Store) (ready : store.Ready SetOp.union.memoSpec) (valid : roots.Valid store)
    (pass : ((compactPreimageDigit chosen roots).run store).1 = some mapped) :
    PreimageRoots.SweepSound [chosen] roots mapped store
      ((compactPreimageDigit chosen roots).run store).2 := by
  exact compactPulled_sound chosen roots mapped store ready valid _
    (preRestrictedList_sound roots.domain roots.target [chosen] roots.result store ready
      valid.1 valid.2.1 valid.2.2.2) pass

end

/-- Sweep the digits, carrying remapped references from one pull to the next. -/
def compactPreimageDigits : List (Fin 10) → PreimageRoots → StateM Store (Option PreimageRoots)
  | [], roots => pure (some roots)
  | digit :: rest, roots => fun store =>
    let step := (compactPreimageDigit digit roots).run store
    match step.1 with
    | none => (none, step.2)
    | some mapped => (compactPreimageDigits rest mapped).run step.2

private theorem restrictedPullMeaning_preserved (digit : Fin 10)
    (roots mapped : PreimageRoots) (store next : Store)
    (domain : ∀ s : Context, next.tables.eval mapped.domain s = store.tables.eval roots.domain s)
    (target : ∀ s : Context, next.tables.eval mapped.target s = store.tables.eval roots.target s)
    (s : Context) :
    restrictedPullMeaning digit next.tables 10 mapped.domain mapped.target s =
      restrictedPullMeaning digit store.tables 10 roots.domain roots.target s := by
  unfold restrictedPullMeaning pullMeaning
  rw [domain]
  cases move (digitFieldMap digit) s <;> simp [target]

section

attribute [local irreducible] compactPreimageDigit

theorem compactPreimageDigits_sound (digits : List (Fin 10)) (roots mapped : PreimageRoots)
    (store : Store) (ready : store.Ready SetOp.union.memoSpec) (valid : roots.Valid store)
    (pass : ((compactPreimageDigits digits roots).run store).1 = some mapped) :
    PreimageRoots.SweepSound digits roots mapped store
      ((compactPreimageDigits digits roots).run store).2 := by
  induction digits generalizing roots mapped store with
  | nil =>
    change some roots = some mapped at pass
    cases Option.some.inj pass
    exact ⟨ready, valid, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun s => (Bool.or_false (store.tables.eval roots.result s)).symm⟩
  | cons digit rest ih =>
    simp only [compactPreimageDigits, StateT.run] at pass ⊢
    generalize h : compactPreimageDigit digit roots store = step at pass ⊢
    obtain ⟨first, next⟩ := step
    cases first with
    | none => contradiction
    | some first =>
      have firstEq : ((compactPreimageDigit digit roots).run store).1 = some first :=
        congrArg Prod.fst h
      have firstSound := compactPreimageDigit_sound digit roots first store ready valid firstEq
      have nextEq : ((compactPreimageDigit digit roots).run store).2 = next := congrArg Prod.snd h
      rw [nextEq] at firstSound
      obtain ⟨firstReady, firstValid, firstDomain, firstTarget, firstCarry, firstResult⟩ := firstSound
      change PreimageRoots.SweepSound (digit :: rest) roots mapped store
        ((compactPreimageDigits rest first).run next).2
      have final := ih first mapped next firstReady firstValid pass
      obtain ⟨lastReady, lastValid, lastDomain, lastTarget, lastCarry, lastResult⟩ := final
      refine ⟨lastReady, lastValid, fun s => (lastDomain s).trans (firstDomain s),
        fun s => (lastTarget s).trans (firstTarget s),
        fun s => (lastCarry s).trans (firstCarry s), fun s => ?_⟩
      rw [lastResult s, firstResult s]
      have anyEq := congrArg (fun predicate : Fin 10 → Bool => rest.any predicate)
        (funext fun d => restrictedPullMeaning_preserved d roots first store next firstDomain firstTarget s)
      rw [anyEq]
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc]

end

private theorem any_restrictedPullMeaning (digits : List (Fin 10)) (tables : Tables)
    (domain target : ℕ) (s : Context) :
    digits.any (fun d => restrictedPullMeaning d tables 10 domain target s) =
      (tables.eval domain s && digits.any (fun d => pullMeaning d tables 10 target s)) := by
  induction digits with
  | nil => simp
  | cons digit rest ih =>
    simp only [List.any_cons]
    rw [ih]
    simp only [restrictedPullMeaning, Bool.and_or_distrib_left]

/-- Start a reset sweep with the current reset set already in the accumulator. -/
def compactResetSweep (domain live reset : ℕ) : StateM Store (Option PreimageRoots) :=
  compactPreimageDigits (List.finRange 10) ⟨domain, reset, live, reset⟩

theorem compactResetSweep_sound (domain live reset : ℕ) (mapped : PreimageRoots)
    (store : Store) (ready : store.Ready SetOp.union.memoSpec)
    (dv : domain ≤ store.tables.maxRef 10) (lv : live ≤ store.tables.maxRef 10)
    (rv : reset ≤ store.tables.maxRef 10)
    (pass : ((compactResetSweep domain live reset).run store).1 = some mapped) :
    let next := ((compactResetSweep domain live reset).run store).2
    next.Ready SetOp.union.memoSpec ∧ mapped.Valid next ∧
      (∀ s : Context, next.tables.eval mapped.domain s = store.tables.eval domain s) ∧
      (∀ s : Context, next.tables.eval mapped.carry s = store.tables.eval live s) ∧
      (∀ s : Context, next.tables.eval mapped.result s = resetStepMeaning store.tables domain reset s) := by
  have sound := compactPreimageDigits_sound (List.finRange 10) ⟨domain, reset, live, reset⟩
    mapped store ready ⟨dv, rv, lv, rv⟩ pass
  obtain ⟨nextReady, nextValid, domainEval, _, liveEval, resetEval⟩ := sound
  refine ⟨nextReady, nextValid, domainEval, liveEval, fun s => ?_⟩
  exact (resetEval s).trans
    (congrArg (fun x => store.tables.eval reset s || x)
      (any_restrictedPullMeaning (List.finRange 10) store.tables domain reset s))

/-- Advance the live set when requested and carry the reset set into the next sweep. -/
def compactLiveSweep (advanceLive : Bool) (domain live reset : ℕ) :
    StateM Store (Option PreimageRoots) :=
  if advanceLive then compactPreimageDigits (List.finRange 10) ⟨domain, live, reset, 0⟩
  else pure (some ⟨domain, live, reset, live⟩)

theorem compactLiveSweep_sound (advanceLive : Bool) (domain live reset : ℕ)
    (mapped : PreimageRoots) (store : Store) (ready : store.Ready SetOp.union.memoSpec)
    (dv : domain ≤ store.tables.maxRef 10) (lv : live ≤ store.tables.maxRef 10)
    (rv : reset ≤ store.tables.maxRef 10)
    (pass : ((compactLiveSweep advanceLive domain live reset).run store).1 = some mapped) :
    let next := ((compactLiveSweep advanceLive domain live reset).run store).2
    next.Ready SetOp.union.memoSpec ∧ mapped.Valid next ∧
      (∀ s : Context, next.tables.eval mapped.domain s = store.tables.eval domain s) ∧
      (∀ s : Context, next.tables.eval mapped.carry s = store.tables.eval reset s) ∧
      (∀ s : Context, next.tables.eval mapped.result s =
        if advanceLive then predecessorMeaning store.tables domain live s else store.tables.eval live s) := by
  cases advanceLive
  · change some ⟨domain, live, reset, live⟩ = some mapped at pass
    cases Option.some.inj pass
    exact ⟨ready, ⟨dv, lv, rv, lv⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · have sound := compactPreimageDigits_sound (List.finRange 10) ⟨domain, live, reset, 0⟩
      mapped store ready ⟨dv, lv, rv, Nat.zero_le _⟩ pass
    obtain ⟨nextReady, nextValid, domainEval, _, resetEval, liveEval⟩ := sound
    refine ⟨nextReady, nextValid, domainEval, resetEval, fun s => (liveEval s).trans ?_⟩
    rw [Tables.eval_zero store.tables 10 s, Bool.false_or]
    exact any_restrictedPullMeaning (List.finRange 10) store.tables domain live s

/-- A reachability round that compacts after each individual digit pull. -/
def compactSweepRound (advanceLive : Bool) (domain live reset : ℕ) :
    StateM Store (Option (ℕ × ℕ × ℕ)) := fun store =>
  let liveStep := (compactLiveSweep advanceLive domain live reset).run store
  match liveStep.1 with
  | none => (none, liveStep.2)
  | some roots =>
    let resetStep := (compactResetSweep roots.domain roots.result roots.carry).run liveStep.2
    (resetStep.1.map (fun mapped => (mapped.domain, mapped.carry, mapped.result)), resetStep.2)

private theorem resetStepMeaning_preserved (tables next : Tables) (domain target d t : ℕ)
    (de : ∀ s : Context, next.eval d s = tables.eval domain s)
    (te : ∀ s : Context, next.eval t s = tables.eval target s)
    (s : Context) :
    resetStepMeaning next d t s = resetStepMeaning tables domain target s := by
  unfold resetStepMeaning predecessorMeaning
  rw [de, te]
  refine congrArg (fun x => tables.eval target s || (tables.eval domain s && x)) ?_
  exact congrArg (fun predicate : Fin 10 → Bool => (List.finRange 10).any predicate)
    (funext fun digit => by
      unfold pullMeaning
      cases move (digitFieldMap digit) s <;> simp [te])

section

attribute [local irreducible] compactLiveSweep compactResetSweep

theorem compactSweepRound_sound (store : Store) (advanceLive : Bool)
    (domain live reset d l r : ℕ) (ready : store.Ready SetOp.union.memoSpec)
    (dv : domain ≤ store.tables.maxRef 10) (lv : live ≤ store.tables.maxRef 10)
    (rv : reset ≤ store.tables.maxRef 10)
    (pass : ((compactSweepRound advanceLive domain live reset).run store).1 = some (d, l, r)) :
    let next := ((compactSweepRound advanceLive domain live reset).run store).2
    next.Ready SetOp.union.memoSpec ∧
      d ≤ next.tables.maxRef 10 ∧ l ≤ next.tables.maxRef 10 ∧ r ≤ next.tables.maxRef 10 ∧
      (∀ s : Context, next.tables.eval d s = store.tables.eval domain s) ∧
      (∀ s : Context, next.tables.eval l s =
        if advanceLive then predecessorMeaning store.tables domain live s else store.tables.eval live s) ∧
      (∀ s : Context, next.tables.eval r s = resetStepMeaning store.tables domain reset s) := by
  simp only [compactSweepRound, StateT.run] at pass ⊢
  generalize hl : compactLiveSweep advanceLive domain live reset store = liveStep at pass ⊢
  obtain ⟨liveOut, between⟩ := liveStep
  cases liveOut with
  | none => contradiction
  | some beforeReset =>
    have livePass : ((compactLiveSweep advanceLive domain live reset).run store).1 =
        some beforeReset := congrArg Prod.fst hl
    have liveSound := compactLiveSweep_sound advanceLive domain live reset beforeReset store
      ready dv lv rv livePass
    have betweenEq : ((compactLiveSweep advanceLive domain live reset).run store).2 =
        between := congrArg Prod.snd hl
    dsimp only at liveSound
    rw [betweenEq] at liveSound
    obtain ⟨betweenReady, betweenValid, domainEval, resetEval, liveEval⟩ := liveSound
    change ((compactResetSweep beforeReset.domain beforeReset.result beforeReset.carry between).1.map
      (fun mapped => (mapped.domain, mapped.carry, mapped.result))) = some (d, l, r) at pass
    dsimp only
    generalize hr : compactResetSweep beforeReset.domain beforeReset.result beforeReset.carry between =
      resetStep at pass ⊢
    obtain ⟨resetOut, next⟩ := resetStep
    cases resetOut with
    | none => contradiction
    | some mapped =>
      have resetPass : ((compactResetSweep beforeReset.domain beforeReset.result
          beforeReset.carry).run between).1 = some mapped := congrArg Prod.fst hr
      have resetSound := compactResetSweep_sound beforeReset.domain beforeReset.result
        beforeReset.carry mapped between betweenReady betweenValid.1 betweenValid.2.2.2
        betweenValid.2.2.1 resetPass
      have nextEq : ((compactResetSweep beforeReset.domain beforeReset.result
          beforeReset.carry).run between).2 = next := congrArg Prod.snd hr
      dsimp only at resetSound
      rw [nextEq] at resetSound
      have same : (mapped.domain, mapped.carry, mapped.result) = (d, l, r) :=
        Option.some.inj pass
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj same |>.imp_right Prod.mk.inj
      obtain ⟨nextReady, nextValid, domainDone, liveDone, resetDone⟩ := resetSound
      exact ⟨nextReady, nextValid.1, nextValid.2.2.1, nextValid.2.2.2,
        fun s => (domainDone s).trans (domainEval s),
        fun s => (liveDone s).trans (liveEval s),
        fun s => (resetDone s).trans (resetStepMeaning_preserved store.tables between.tables
          domain reset beforeReset.domain beforeReset.carry domainEval resetEval s)⟩

end

/-- Check the complete reset certificate with per-digit compaction. -/
def checkTablesCompactSweep := checkTablesRestrictedWith compactSweepRound

theorem checkTablesCompactSweep_sound (tables : Tables) (root : ℕ)
    (pass : checkTablesCompactSweep tables root = true) :
    VerifiedReset (fun state => tables.eval root state = true) :=
  checkTablesRestrictedWith_sound compactSweepRound compactSweepRound_sound tables root pass

end DiagramPreimage.Replay
