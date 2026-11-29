import Lean

/-! A kernel-checked literal model of the binary run-length sequence.
The published word displays omit leading zeros. The internal words retain them. -/

namespace BinaryRunLengths

def gap (a b : Bool) : Nat := if a = b then 0 else 1

def changesFrom (a : Bool) : List Bool → Nat
  | [] => 0
  | b :: bs => gap a b + changesFrom b bs

def paritiesFrom (a parity : Bool) : List Bool → List Bool
  | [] => [parity]
  | b :: bs =>
    if a = b then paritiesFrom b (!parity) bs
    else parity :: paritiesFrom b true bs

def emit (bit : Bool) : List Bool → List Bool
  | [] => []
  | parity :: ps => parity :: bit :: emit (!bit) ps

def step : List Bool → List Bool
  | [] => []
  | bit :: bits => emit bit (paritiesFrom bit true bits)

def word : Nat → List Bool
  | 0 => [true]
  | n + 1 => step (word n)

def leadingGap : List Bool → Nat
  | a :: b :: _ => gap a b
  | _ => 0

theorem paritiesFrom_length (a parity : Bool) (bs : List Bool) :
    (paritiesFrom a parity bs).length = changesFrom a bs + 1 := by
  induction bs generalizing a parity with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : a = b
    · simp [paritiesFrom, changesFrom, gap, h, ih]
    · simp [paritiesFrom, changesFrom, gap, h, ih]
      omega

theorem emit_length (bit : Bool) (ps : List Bool) :
    (emit bit ps).length = 2 * ps.length := by
  induction ps generalizing bit with
  | nil => rfl
  | cons parity ps ih =>
    simp [emit, ih]
    omega

theorem two_gaps (bit parity : Bool) :
    gap bit parity + gap parity (!bit) = 1 := by
  cases bit <;> cases parity <;> decide

theorem changesFrom_emit_other (bit : Bool) (ps : List Bool) :
    changesFrom bit (emit (!bit) ps) = ps.length := by
  induction ps generalizing bit with
  | nil => rfl
  | cons parity ps ih =>
    simp only [emit, changesFrom, ih, List.length_cons]
    rw [← Nat.add_assoc, two_gaps]
    omega

theorem step_emit_length (bit : Bool) (ps : List Bool) :
    (step (emit bit ps)).length = (emit bit ps).length + 2 * leadingGap (emit bit ps) := by
  cases ps with
  | nil => rfl
  | cons parity ps =>
    simp only [emit, step, paritiesFrom_length, changesFrom, changesFrom_emit_other,
      leadingGap, List.length_cons, emit_length]
    omega

theorem word_growth (n : Nat) :
    (word (n + 2)).length = (word (n + 1)).length + 2 * leadingGap (word (n + 1)) := by
  change (step (step (word n))).length = (step (word n)).length + 2 * leadingGap (step (word n))
  cases word n with
  | nil => rfl
  | cons bit bs => exact step_emit_length bit (paritiesFrom bit true bs)

example : (word 2) = [false, true] := by decide
example : (word 12).length = 10 := by decide

#print axioms word_growth

end BinaryRunLengths
