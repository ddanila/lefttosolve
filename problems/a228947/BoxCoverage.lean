import Mathlib

namespace A228947

inductive Slot where
  | lower (minimum : ℕ)
  | fixed (value : ℕ)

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

end A228947
