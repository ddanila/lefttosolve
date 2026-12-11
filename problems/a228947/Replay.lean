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

end A228947
