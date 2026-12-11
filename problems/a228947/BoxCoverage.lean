import Mathlib

namespace A228947

inductive Slot where
  | lower (minimum : ℕ)
  | fixed (value : ℕ)
  deriving DecidableEq

def Slot.accepts : Slot → ℕ → Prop
  | .lower minimum, value => minimum ≤ value
  | .fixed expected, value => value = expected

abbrev Box (k : ℕ) := Fin k → Slot

def Box.accepts {k : ℕ} (box : Box k) (values : Fin k → ℕ) : Prop :=
  ∀ i, (box i).accepts (values i)

theorem Box.split_lower {k : ℕ} {box : Box k} {values : Fin k → ℕ}
    (i : Fin k) (minimum : ℕ) (hslot : box i = .lower minimum)
    (hvalues : box.accepts values) :
    Box.accepts (Function.update box i (.fixed minimum)) values ∨
      Box.accepts (Function.update box i (.lower (minimum + 1))) values := by
  have hi := hvalues i
  rw [hslot] at hi
  change minimum ≤ values i at hi
  by_cases heq : values i = minimum
  · left
    intro j
    by_cases hj : j = i
    · subst j
      simpa [Function.update_self, Slot.accepts] using heq
    · simpa [Function.update_of_ne hj] using hvalues j
  · right
    intro j
    by_cases hj : j = i
    · subst j
      have hlt : minimum + 1 ≤ values i := by omega
      simpa [Function.update_self, Slot.accepts] using hlt
    · simpa [Function.update_of_ne hj] using hvalues j

theorem Box.split_prime {k : ℕ} {box : Box k} {values : Fin k → ℕ}
    (i : Fin k) (minimum next : ℕ) (hslot : box i = .lower minimum)
    (hvalues : box.accepts values) (hprime : (values i).Prime)
    (hgap : ∀ p : ℕ, minimum < p → p < next → ¬ p.Prime) :
    Box.accepts (Function.update box i (.fixed minimum)) values ∨
      Box.accepts (Function.update box i (.lower next)) values := by
  rcases Box.split_lower i minimum hslot hvalues with h | h
  · exact Or.inl h
  · right
    intro j
    by_cases hj : j = i
    · subst j
      have hlt : minimum < values i := by
        simpa [Function.update_self, Slot.accepts] using h i
      have hnext : next ≤ values i := le_of_not_gt fun hlt' => hgap _ hlt hlt' hprime
      simpa [Function.update_self, Slot.accepts] using hnext
    · simpa [Function.update_of_ne hj] using hvalues j

theorem Box.raise_lower {k : ℕ} {box : Box k} {values : Fin k → ℕ}
    (i : Fin k) (minimum : ℕ) (hvalues : box.accepts values) (hmin : minimum ≤ values i) :
    Box.accepts (Function.update box i (.lower minimum)) values := by
  intro j
  by_cases hj : j = i
  · subst j
    simpa [Slot.accepts] using hmin
  · simpa [Function.update_of_ne hj] using hvalues j

theorem ordered_odd_primes_raise_lower {k : ℕ} {box : Box k} {values : Fin k → ℕ}
    {i j : Fin k} (hij : i < j) (ordered : StrictMono values)
    (odd : ∀ i, Odd (values i)) (hvalues : box.accepts values)
    {minimum : ℕ} (hmin : minimum ≤ values i) :
    Box.accepts (Function.update box j (.lower (minimum + 2))) values := by
  apply Box.raise_lower _ _ hvalues
  have hlt := ordered hij
  obtain ⟨a, ha⟩ := odd i
  obtain ⟨b, hb⟩ := odd j
  omega

theorem fixed_slot_conflicts_with_lower {k : ℕ} {box : Box k} {values : Fin k → ℕ}
    (i : Fin k) {fixed minimum : ℕ} (hslot : box i = .fixed fixed)
    (hvalues : box.accepts values) (hmin : minimum ≤ values i) (hbad : fixed < minimum) :
    False := by
  have hi := hvalues i
  rw [hslot] at hi
  change values i = fixed at hi
  omega

inductive ExclusionTree {k : ℕ} (candidate : (Fin k → ℕ) → Prop) : Box k → Prop
  | excluded {box} (proof : ∀ values, box.accepts values → ¬ candidate values) :
      ExclusionTree candidate box
  | split {box} (i : Fin k) (minimum : ℕ) (hslot : box i = .lower minimum)
      (fixed : ExclusionTree candidate (Function.update box i (.fixed minimum)))
      (tail : ExclusionTree candidate (Function.update box i (.lower (minimum + 1)))) :
      ExclusionTree candidate box
  | splitPrime {box} (i : Fin k) (minimum next : ℕ) (hslot : box i = .lower minimum)
      (prime : ∀ values, candidate values → (values i).Prime)
      (gap : ∀ p : ℕ, minimum < p → p < next → ¬ p.Prime)
      (fixed : ExclusionTree candidate (Function.update box i (.fixed minimum)))
      (tail : ExclusionTree candidate (Function.update box i (.lower next))) :
      ExclusionTree candidate box

theorem ExclusionTree.sound {k : ℕ} {candidate : (Fin k → ℕ) → Prop}
    {box : Box k} (tree : ExclusionTree candidate box) :
    ∀ values, box.accepts values → ¬ candidate values := by
  induction tree with
  | excluded proof => exact proof
  | split i minimum hslot _ _ fixedIH tailIH =>
    intro values hvalues hc
    rcases Box.split_lower i minimum hslot hvalues with h | h
    · exact fixedIH values h hc
    · exact tailIH values h hc
  | splitPrime i minimum next hslot prime gap _ _ fixedIH tailIH =>
    intro values hvalues hc
    rcases Box.split_prime i minimum next hslot hvalues (prime values hc) gap with h | h
    · exact fixedIH values h hc
    · exact tailIH values h hc

def initialBox (k : ℕ) : Box (k + k) :=
  Fin.addCases (fun _ => .lower 3) (fun _ => .lower 1)

theorem initialBox_accepts {k : ℕ} (p a : Fin k → ℕ)
    (hp : ∀ i, 3 ≤ p i) (ha : ∀ i, 1 ≤ a i) :
    (initialBox k).accepts (Fin.addCases p a) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa [initialBox, Slot.accepts] using hp j
  · simpa only [initialBox, Fin.addCases_right, Slot.accepts] using ha j

inductive ReplayStep (k : ℕ) where
  | close
  | split (index : Fin k) (next : ℕ)
  | tighten (index : Fin k) (minimum : ℕ)

def replay {k : ℕ} (excluded : Box k → Bool) (gap : Fin k → ℕ → ℕ → Bool) :
    (tighten : Box k → Fin k → ℕ → Bool) → List (ReplayStep k) → List (Box k) → Bool
  | _, [], boxes => boxes.isEmpty
  | tighten, .close :: steps, box :: boxes => excluded box && replay excluded gap tighten steps boxes
  | tighten, .split i next :: steps, box :: boxes =>
    match box i with
    | .fixed _ => false
    | .lower minimum =>
      gap i minimum next && replay excluded gap tighten steps
        (Function.update box i (.fixed minimum) ::
          Function.update box i (.lower next) :: boxes)
  | tighten, .tighten i minimum :: steps, box :: boxes =>
    tighten box i minimum &&
      replay excluded gap tighten steps (Function.update box i (.lower minimum) :: boxes)
  | _, _ :: _, [] => false

theorem replay_sound {k : ℕ} {candidate : (Fin k → ℕ) → Prop} {excluded : Box k → Bool}
    {gap : Fin k → ℕ → ℕ → Bool} {tighten : Box k → Fin k → ℕ → Bool}
    (hexcluded : ∀ box, excluded box = true → ∀ values, box.accepts values → ¬ candidate values)
    (hgap : ∀ i minimum next values, gap i minimum next = true →
      candidate values → minimum < values i → next ≤ values i)
    (htighten : ∀ box i minimum values, tighten box i minimum = true →
      box.accepts values → candidate values → minimum ≤ values i)
    {steps : List (ReplayStep k)} {boxes : List (Box k)}
    (hcheck : replay excluded gap tighten steps boxes = true) :
    ∀ box ∈ boxes, ∀ values, box.accepts values → ¬ candidate values := by
  induction steps generalizing boxes with
  | nil =>
    cases boxes with
    | nil => simp
    | cons => simp [replay] at hcheck
  | cons step steps ih =>
    cases boxes with
    | nil => simp
    | cons top rest =>
      intro box hbox values hvalues
      cases step with
      | close =>
        have h := Bool.and_eq_true_iff.mp hcheck
        rcases List.mem_cons.mp hbox with rfl | hbox
        · exact hexcluded _ h.1 _ hvalues
        · exact ih h.2 box hbox values hvalues
      | tighten i minimum =>
        have hcheck' := Bool.and_eq_true_iff.mp hcheck
        rcases List.mem_cons.mp hbox with rfl | hbox
        · intro hc
          have hmin := htighten _ i minimum values hcheck'.1 hvalues hc
          exact ih hcheck'.2 _ (by simp) _ (Box.raise_lower i minimum hvalues hmin) hc
        · exact ih hcheck'.2 box (by simp [hbox]) values hvalues
      | split i next =>
        unfold replay at hcheck
        cases hslot : top i with
        | fixed => simp [hslot] at hcheck
        | lower minimum =>
          rw [hslot] at hcheck
          have hcheck' := Bool.and_eq_true_iff.mp hcheck
          rcases List.mem_cons.mp hbox with rfl | hbox
          · intro hc
            rcases Box.split_lower i minimum hslot hvalues with h | h
            · exact ih hcheck'.2 _ (by simp) _ h hc
            · have hlt : minimum < values i := by
                simpa only [Function.update_self, Slot.accepts, Nat.succ_le_iff] using h i
              have hnext := hgap i minimum next values hcheck'.1 hc hlt
              exact ih hcheck'.2 _ (by simp) _ (Box.raise_lower i next hvalues hnext) hc
          · exact ih hcheck'.2 box (by simp [hbox]) values hvalues

def hasProperDivisor (n : ℕ) : Bool :=
  (List.range (n.sqrt + 1)).any fun d => decide (1 < d ∧ d < n ∧ d ∣ n)

theorem hasProperDivisor_not_prime {n : ℕ} (h : hasProperDivisor n = true) : ¬ n.Prime := by
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
  obtain ⟨hd1, hdn, hdvd⟩ := of_decide_eq_true hd
  intro hn
  rcases (Nat.dvd_prime hn).mp hdvd with h | h <;> omega

def primeGap (minimum next : ℕ) : Bool :=
  (List.range (next - (minimum + 1))).all fun j => hasProperDivisor (minimum + 1 + j)

theorem primeGap_sound {minimum next p : ℕ} (h : primeGap minimum next = true)
    (hp : p.Prime) (hlt : minimum < p) : next ≤ p := by
  by_contra! hnext
  have hj : p - (minimum + 1) ∈ List.range (next - (minimum + 1)) := by
    rw [List.mem_range]
    omega
  have hno := List.all_eq_true.mp h _ hj
  have heq : minimum + 1 + (p - (minimum + 1)) = p := by omega
  exact hasProperDivisor_not_prime (heq ▸ hno) hp

def Slot.minimum : Slot → ℕ
  | .lower n | .fixed n => n

theorem Slot.minimum_le {slot : Slot} {value : ℕ} (h : slot.accepts value) :
    slot.minimum ≤ value := by
  cases slot with
  | lower n => exact h
  | fixed n =>
    change value = n at h
    simp [Slot.minimum, h]

def orderedTighten {k : ℕ} (primeSlot : Fin k → Bool)
    (box : Box k) (later : Fin k) (minimum : ℕ) : Bool :=
  primeSlot later && (List.finRange k).any fun earlier =>
    primeSlot earlier && decide (earlier < later) &&
      primeGap ((box earlier).minimum + 1) minimum

theorem orderedTighten_sound {k : ℕ} {primeSlot : Fin k → Bool}
    {box : Box k} {later : Fin k} {minimum : ℕ} {values : Fin k → ℕ}
    (hcheck : orderedTighten primeSlot box later minimum = true)
    (hbox : box.accepts values)
    (hprime : ∀ i, primeSlot i = true → (values i).Prime)
    (hodd : ∀ i, primeSlot i = true → Odd (values i))
    (horder : ∀ i j, primeSlot i = true → primeSlot j = true → i < j → values i < values j) :
    minimum ≤ values later := by
  have ⟨hlater, hexists⟩ := Bool.and_eq_true_iff.mp hcheck
  obtain ⟨earlier, _, hearlier⟩ := List.any_eq_true.mp hexists
  have ⟨hleft, hgap⟩ := Bool.and_eq_true_iff.mp hearlier
  have ⟨hslot, hlt⟩ := Bool.and_eq_true_iff.mp hleft
  have hbase := Slot.minimum_le (hbox earlier)
  have hstrict := horder earlier later hslot hlater (of_decide_eq_true hlt)
  obtain ⟨a, ha⟩ := hodd earlier hslot
  obtain ⟨b, hb⟩ := hodd later hlater
  exact primeGap_sound hgap (hprime later hlater) (by omega)

def replayPrefix {k : ℕ} (excluded : Box k → Bool) (gap : Fin k → ℕ → ℕ → Bool)
    (tighten : Box k → Fin k → ℕ → Bool) :
    List (ReplayStep k) → List (Box k) → Option (List (Box k))
  | [], boxes => some boxes
  | .close :: steps, box :: boxes =>
    if excluded box then replayPrefix excluded gap tighten steps boxes else none
  | .split i next :: steps, box :: boxes =>
    match box i with
    | .fixed _ => none
    | .lower minimum =>
      if gap i minimum next then
        replayPrefix excluded gap tighten steps
          (Function.update box i (.fixed minimum) ::
            Function.update box i (.lower next) :: boxes)
      else none
  | .tighten i minimum :: steps, box :: boxes =>
    if tighten box i minimum then
      replayPrefix excluded gap tighten steps (Function.update box i (.lower minimum) :: boxes)
    else none
  | _ :: _, [] => none

theorem replay_append_of_prefix {k : ℕ} {excluded : Box k → Bool}
    {gap : Fin k → ℕ → ℕ → Bool} {tighten : Box k → Fin k → ℕ → Bool}
    {prefixSteps suffix : List (ReplayStep k)} {start finish : List (Box k)}
    (hprefix : replayPrefix excluded gap tighten prefixSteps start = some finish)
    (hsuffix : replay excluded gap tighten suffix finish = true) :
    replay excluded gap tighten (prefixSteps ++ suffix) start = true := by
  induction prefixSteps generalizing start with
  | nil =>
    simp [replayPrefix] at hprefix
    simpa [hprefix] using hsuffix
  | cons step steps ih =>
    cases start with
    | nil => simp [replayPrefix] at hprefix
    | cons box boxes =>
      cases step with
      | close =>
        by_cases h : excluded box = true
        · simp [replayPrefix, h] at hprefix
          simpa [replay, h] using ih hprefix
        · simp [replayPrefix, h] at hprefix
      | split i next =>
        cases hslot : box i with
        | fixed => simp [replayPrefix, hslot] at hprefix
        | lower minimum =>
          by_cases h : gap i minimum next = true
          · simp [replayPrefix, hslot, h] at hprefix
            simpa [replay, hslot, h] using ih hprefix
          · simp [replayPrefix, hslot, h] at hprefix
      | tighten i minimum =>
        by_cases h : tighten box i minimum = true
        · simp [replayPrefix, h] at hprefix
          simpa [replay, h] using ih hprefix
        · simp [replayPrefix, h] at hprefix

end A228947
