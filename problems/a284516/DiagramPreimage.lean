import Mathlib

namespace DiagramPreimage

variable (width : ℕ → ℕ)

/-- Layers are ordered from the largest field index down to zero. -/
def Fields : ℕ → Type
  | 0 => PUnit
  | n + 1 => Fin (width n) × Fields n

inductive Diagram : ℕ → Type
  | empty {n} : Diagram n
  | accept : Diagram 0
  | branch {n} (children : Fin (width n) → Diagram n) : Diagram (n + 1)

abbrev FieldMap := ∀ n, Fin (width n) → Option (Fin (width n))

variable {width}

def Diagram.eval : {n : ℕ} → Diagram width n → Fields width n → Bool
  | _, .empty, _ => false
  | _, .accept, _ => true
  | _, .branch children, state => (children state.1).eval state.2

def move (fields : FieldMap width) : {n : ℕ} → Fields width n → Option (Fields width n)
  | 0, state => some state
  | n + 1, state => do
    let head ← fields n state.1
    let tail ← move fields state.2
    pure (head, tail)

def Diagram.pull (fields : FieldMap width) : {n : ℕ} → Diagram width n → Diagram width n
  | _, .empty => .empty
  | _, .accept => .accept
  | n + 1, .branch children =>
    .branch fun input =>
      match fields n input with
      | none => .empty
      | some output => (children output).pull fields

theorem Diagram.eval_pull (fields : FieldMap width) {n : ℕ}
    (target : Diagram width n) (state : Fields width n) :
    (target.pull fields).eval state =
      ((move fields state).map target.eval).getD false := by
  induction target with
  | empty => cases move fields state <;> rfl
  | accept => rfl
  | @branch n children ih =>
    obtain ⟨head, tail⟩ := state
    cases update : fields n head with
    | none => simp [Diagram.pull, Diagram.eval, move, update]
    | some output =>
      simp only [Diagram.pull, move, update, Diagram.eval]
      rw [ih]
      cases move fields tail <;> rfl

theorem Diagram.eval_pull_iff (fields : FieldMap width) {n : ℕ}
    (target : Diagram width n) (state : Fields width n) :
    (target.pull fields).eval state = true ↔
      ∃ output, move fields state = some output ∧ target.eval output = true := by
  rw [Diagram.eval_pull]
  cases move fields state <;> simp

end DiagramPreimage
