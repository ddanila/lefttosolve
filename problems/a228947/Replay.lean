import ModEight
import BoxCoverage

namespace A228947

def Slot.fixedValue : Slot → Option ℕ
  | .lower _ => none
  | .fixed n => some n

theorem Slot.accepts_fixedValue {s : Slot} {v n : ℕ} (h : s.accepts v)
    (hf : s.fixedValue = some n) : v = n := by
  cases s <;> simp_all [Slot.fixedValue, Slot.accepts]

def primesOf {k : ℕ} {α : Type} (v : Fin (k + k) → α) (i : Fin k) := v (i.castAdd k)
def exponentsOf {k : ℕ} {α : Type} (v : Fin (k + k) → α) (i : Fin k) := v (Fin.natAdd k i)

def arithmeticLeaf {k : ℕ} (box : Box (k + k)) : Bool :=
  intervalLeaf (fun i => (primesOf box i).minimum) (fun i => 2 * (exponentsOf box i).minimum)
    (fun i => (primesOf box i).fixedValue) (fun i => (exponentsOf box i).fixedValue.map (2 * ·))

theorem arithmeticLeaf_sound {k : ℕ} {box : Box (k + k)} {v : Fin (k + k) → ℕ}
    (hcheck : arithmeticLeaf box = true) (hv : box.accepts v)
    (hc : TupleCandidate (primesOf v) (exponentsOf v)) :
    ¬ (∀ i, 1 < (primesOf box i).minimum) := by
  intro hlo
  rcases hc with ⟨_, _, _, _, _, _, heq⟩
  apply intervalLeaf_sound hcheck _ _ _ heq
  · intro i
    exact ⟨hlo i, Slot.minimum_le (hv (i.castAdd k)), Nat.mul_le_mul_left 2 (Slot.minimum_le (hv (Fin.natAdd k i)))⟩
  · intro i upper h
    exact (Slot.accepts_fixedValue (hv (i.castAdd k)) h).le
  · intro i upper h
    cases hf : (exponentsOf box i).fixedValue with
    | none => simp [hf] at h
    | some e =>
      have he := Slot.accepts_fixedValue (hv (Fin.natAdd k i)) hf
      have hu : 2 * e = upper := by simpa [hf] using h
      exact (congrArg (2 * ·) he |>.trans hu).le

def replayLeaf {k : ℕ} (box : Box (k + k)) : Bool :=
  let p := fun i => (primesOf box i).minimum
  let fixedExponents := fun i => (exponentsOf box i).fixedValue
  let allPrimesFixed := (List.finRange k).all fun i => (primesOf box i).fixedValue.isSome
  (decide (∀ i, 1 < p i) && arithmeticLeaf box) ||
    (allPrimesFixed && (
      (((List.finRange k).any fun i => decide (p i = 3)) &&
        ((List.finRange k).any fun i => decide (p i = 5))) ||
      divisorSourceLeaf p || outsidePrimeLeaf p fixedExponents ||
      (decide (3 ≤ k) && modEightLeaf p fixedExponents)))

theorem replayLeaf_sound {k : ℕ} {box : Box (k + k)} {v : Fin (k + k) → ℕ}
    (hcheck : replayLeaf box = true) (hv : box.accepts v) :
    ¬ TupleCandidate (primesOf v) (exponentsOf v) := by
  intro hc
  rcases Bool.or_eq_true_iff.mp hcheck with h | h
  · have ⟨hb, ha⟩ := Bool.and_eq_true_iff.mp h
    exact arithmeticLeaf_sound ha hv hc (of_decide_eq_true hb)
  · have ⟨hfixed, hleaf⟩ := Bool.and_eq_true_iff.mp h
    have hp : (fun i => (primesOf box i).minimum) = primesOf v := by
      funext i
      have hi := List.all_eq_true.mp hfixed i (by simp)
      have hvi := hv (i.castAdd k)
      change (primesOf box i).accepts (primesOf v i) at hvi
      cases hslot : primesOf box i with
      | lower n => simp [hslot, Slot.fixedValue] at hi
      | fixed n =>
        have he : primesOf v i = n := by simpa [hslot, Slot.accepts] using hvi
        exact he.symm
    rw [hp] at hleaf
    rcases hc with ⟨_, hprime, h15, hsource, hout, hmod, _⟩
    have hfixedExp (i : Fin k) (e : ℕ)
        (he : (exponentsOf box i).fixedValue = some e) : exponentsOf v i = e :=
      Slot.accepts_fixedValue (hv (Fin.natAdd k i)) he
    rcases Bool.or_eq_true_iff.mp hleaf with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · have ⟨h3, h5⟩ := Bool.and_eq_true_iff.mp h
          obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h3
          obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h5
          exact h15 ⟨⟨i, of_decide_eq_true hi⟩, ⟨j, of_decide_eq_true hj⟩⟩
        · exact divisorSourceLeaf_sound h hsource
      · exact outsidePrimeLeaf_sound h hfixedExp hout
    · have ⟨hk, hbad⟩ := Bool.and_eq_true_iff.mp h
      exact modEightLeaf_sound hbad
        (fun i => Nat.odd_iff.mpr ((hprime i).1.eq_two_or_odd.resolve_left (by have := (hprime i).2.1; omega)))
        hfixedExp (hmod (of_decide_eq_true hk))

def isPrimeSlot {k : ℕ} (i : Fin (k + k)) : Bool := decide (i.val < k)

def replayGap {k : ℕ} (i : Fin (k + k)) (minimum next : ℕ) : Bool :=
  if isPrimeSlot i then primeGap minimum next else decide (next ≤ minimum + 1)

theorem replay_rules_out_candidate {k : ℕ} {steps : List (ReplayStep (k + k))}
    (hcheck : replay replayLeaf replayGap (orderedTighten isPrimeSlot)
      steps [initialBox k] = true) :
    ∀ p a : Fin k → ℕ, ¬ TupleCandidate p a := by
  let candidate (v : Fin (k + k) → ℕ) := TupleCandidate (primesOf v) (exponentsOf v)
  have pick (i : Fin (k + k)) (h : isPrimeSlot i = true) :
      ∃ j : Fin k, j.castAdd k = i := by
    have hi : i.val < k := of_decide_eq_true h
    exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  have hp (v : Fin (k + k) → ℕ) (hc : candidate v) (i : Fin (k + k))
      (hi : isPrimeSlot i = true) : (v i).Prime := by
    obtain ⟨j, rfl⟩ := pick i hi
    exact (hc.2.1 j).1
  have ho (v : Fin (k + k) → ℕ) (hc : candidate v) (i : Fin (k + k))
      (hi : isPrimeSlot i = true) : Odd (v i) := by
    obtain ⟨j, rfl⟩ := pick i hi
    exact Nat.odd_iff.mpr ((hc.2.1 j).1.eq_two_or_odd.resolve_left
      (by have := (hc.2.1 j).2.1; omega))
  have hchecked : ∀ box ∈ [initialBox k], ∀ v, box.accepts v → ¬ candidate v := by
    apply replay_sound (fun _ h _ hv => replayLeaf_sound h hv) _ _ hcheck
    · intro i minimum next v h hc hlt
      by_cases hi : isPrimeSlot i = true
      · exact primeGap_sound (by simpa [replayGap, hi] using h) (hp v hc i hi) hlt
      · have hb : next ≤ minimum + 1 := by simpa [replayGap, hi] using h
        omega
    · intro box i minimum v h hv hc
      apply orderedTighten_sound h hv (hp v hc) (ho v hc)
      intro i j hi hj hij
      obtain ⟨i', rfl⟩ := pick i hi
      obtain ⟨j', rfl⟩ := pick j hj
      exact hc.1 (show i' < j' from hij)
  intro p a hc
  have hv := initialBox_accepts p a (fun i => (hc.2.1 i).2.1) (fun i => (hc.2.1 i).2.2)
  apply hchecked _ (by simp) _ hv
  change TupleCandidate (primesOf (Fin.addCases p a)) (exponentsOf (Fin.addCases p a))
  have hleft : primesOf (Fin.addCases p a) = p := by
    funext i
    simp [primesOf]
  have hright : exponentsOf (Fin.addCases p a) = a := by
    funext i
    simp only [exponentsOf, Fin.addCases_right]
  rwa [hleft, hright]

theorem replay_rules_out_equation {k m : ℕ} {steps : List (ReplayStep (k + k))}
    (hcheck : replay replayLeaf replayGap (orderedTighten isPrimeSlot)
      steps [initialBox k] = true)
    (hm : Odd m) (hcard : m.primeFactors.card = k) (h15 : ¬ 15 ∣ m) :
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2) := by
  intro heq
  obtain ⟨p, a, hc⟩ := ordered_prime_candidate hm hcard h15 heq
  exact replay_rules_out_candidate hcheck p a hc

end A228947
