import Lean

/-! Bidiagonal factorization of the two A125054 moment operators. -/

namespace A125054

abbrev Vector := Nat → Nat

def lowerWeight (n : Nat) : Nat := 2*n*(2*n+1)
def upperWeight (n : Nat) : Nat := (2*n+1)*(2*n+2)

def lower (v : Vector) : Vector
  | 0 => v 0
  | n+1 => v (n+1) + lowerWeight (n+1) * v n

def upper (v : Vector) (n : Nat) : Nat := upperWeight n * v n + v (n+1)

def original (v : Vector) (n : Nat) : Nat := v n + lower (upper v) n
def transformed (v : Vector) (n : Nat) : Nat := v n + upper (lower v) n

def add (v w : Vector) : Vector := fun n => v n + w n
def twice (v : Vector) : Vector := fun n => 2 * v n
def origin : Vector := fun n => if n = 0 then 1 else 0

def iterate (step : Vector → Vector) : Nat → Vector → Vector
  | 0, v => v
  | n + 1, v => step (iterate step n v)

theorem upper_add (v w : Vector) :
    upper (add v w) = add (upper v) (upper w) := by
  funext n
  simp only [upper, add, Nat.mul_add]
  omega

theorem upper_original (v : Vector) :
    upper (original v) = transformed (upper v) := by
  exact upper_add v (lower (upper v))

theorem upper_iterate_original (n : Nat) (v : Vector) :
    upper (iterate original n v) = iterate transformed n (upper v) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate, upper_original, ih]

theorem upper_origin : upper origin = twice origin := by
  funext n
  cases n with
  | zero => decide
  | succ n => simp [upper, origin, twice]

theorem upper_twice (v : Vector) : upper (twice v) = twice (upper v) := by
  funext n
  simp only [upper, twice, Nat.mul_add, Nat.mul_left_comm (upperWeight n) 2]

theorem lower_twice (v : Vector) : lower (twice v) = twice (lower v) := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    simp only [lower, twice, Nat.mul_add, Nat.mul_left_comm (lowerWeight (n+1)) 2]

theorem transformed_twice (v : Vector) :
    transformed (twice v) = twice (transformed v) := by
  funext n
  simp [transformed, upper_twice, lower_twice, twice, Nat.mul_add]

theorem iterate_transformed_twice (n : Nat) (v : Vector) :
    iterate transformed n (twice v) = twice (iterate transformed n v) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate, ih, transformed_twice]

def moment (step : Vector → Vector) (n : Nat) : Nat := iterate step n origin 0

theorem first_difference (n : Nat) :
    moment original (n+1) = moment original n + 2 * moment transformed n := by
  change iterate original n origin 0 + upper (iterate original n origin) 0 = _
  rw [upper_iterate_original, upper_origin, iterate_transformed_twice]
  rfl

theorem original_row (v : Vector) (n : Nat) :
    original v (n+1) =
      (1 + upperWeight (n+1) + lowerWeight (n+1)) * v (n+1) +
        v (n+2) + (lowerWeight (n+1) * upperWeight n) * v n := by
  simp only [original, lower, upper, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_assoc, show n+1+1 = n+2 by omega]
  omega

theorem transformed_row (v : Vector) (n : Nat) :
    transformed v (n+1) =
      (1 + upperWeight (n+1) + lowerWeight (n+2)) * v (n+1) +
        v (n+2) + (upperWeight (n+1) * lowerWeight (n+1)) * v n := by
  simp only [transformed, upper, lower, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_assoc, show n+1+1 = n+2 by omega]
  omega

example (v : Vector) : original v 0 = 3 * v 0 + v 1 := by
  simp [original, lower, upper, upperWeight]
  omega

theorem transformed_zero (v : Vector) : transformed v 0 = 9 * v 0 + v 1 := by
  simp [transformed, lower, upper, lowerWeight, upperWeight]
  omega

/-- The zero-indexed numerators of the proposed fraction. -/
def fractionWeight (j : Nat) : Nat := (2 * (j / 2) + 3) ^ 2 - (j % 2)

theorem fractionWeight_even (n : Nat) :
    fractionWeight (2*n) = (2*n+3)^2 := by
  unfold fractionWeight
  rw [show (2*n)/2 = n by omega, show (2*n)%2 = 0 by omega, Nat.sub_zero]

theorem fractionWeight_odd (n : Nat) :
    fractionWeight (2*n+1) = (2*n+2)*(2*n+4) := by
  unfold fractionWeight
  rw [show (2*n+1)/2 = n by omega, show (2*n+1)%2 = 1 by omega]
  have h : (2*n+3)^2 = (2*n+2)*(2*n+4)+1 := by
    grind
  omega

theorem transformed_row_contract (v : Vector) (n : Nat) :
    transformed v (n+1) =
      (fractionWeight (2*n+1) + fractionWeight (2*(n+1))) * v (n+1) +
        v (n+2) + (fractionWeight (2*n) * fractionWeight (2*n+1)) * v n := by
  rw [transformed_row, fractionWeight_even, fractionWeight_even, fractionWeight_odd]
  unfold upperWeight lowerWeight
  grind

/-- Weighted up/down walks. A step down from height n+1 costs numerator n. -/
def dyckStep (v : Vector) : Vector
  | 0 => v 1
  | n+1 => fractionWeight n * v n + v (n+2)

def evenHeights (v : Vector) : Vector := fun n => v (2*n)

theorem contract_two_steps (v : Vector) :
    evenHeights (dyckStep (dyckStep v)) = transformed (evenHeights v) := by
  funext n
  cases n with
  | zero =>
    rw [transformed_zero]
    rfl
  | succ n =>
    rw [transformed_row_contract]
    unfold evenHeights
    rw [show 2*(n+1) = (2*n+1)+1 by omega]
    simp only [dyckStep, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    rw [show 2*n+1+1 = 2*n+2 by omega, show 2*n+2*2 = 2*n+2+2 by omega,
      Nat.mul_left_comm (fractionWeight (2*n)) (fractionWeight (2*n+1))]
    omega

theorem contract_iterate (n : Nat) (v : Vector) :
    evenHeights (iterate dyckStep (2*n) v) = iterate transformed n (evenHeights v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega]
    change evenHeights (dyckStep (dyckStep (iterate dyckStep (2*n) v))) = _
    rw [contract_two_steps, ih]
    rfl

theorem even_origin : evenHeights origin = origin := by
  funext n
  cases n with
  | zero => rfl
  | succ n => simp [evenHeights, origin]

theorem contracted_moments (n : Nat) : moment dyckStep (2*n) = moment transformed n := by
  exact congrFun (by rw [contract_iterate, even_origin] :
    evenHeights (iterate dyckStep (2*n) origin) = iterate transformed n origin) 0

def accumulatedDyck : Nat → Nat
  | 0 => 0
  | n+1 => accumulatedDyck n + moment dyckStep (2*n)

theorem original_from_dyck (n : Nat) :
    moment original n = 1 + 2 * accumulatedDyck n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [first_difference, ih, ← contracted_moments]
    simp only [accumulatedDyck, Nat.mul_add]
    omega

/-- Coefficients of D applied to (1+y²) times a polynomial, with
D = (1+y²) d/dy. The vector stores the coefficients after removing
the common factor (1+y²). -/
def derivativeStep (v : Vector) : Vector
  | 0 => v 1
  | n+1 => (n+2) * (v n + v (n+2))

def tangentOperator (v : Vector) : Vector := lower (upper v)

def evenScale : Nat → Nat
  | 0 => 1
  | n+1 => upperWeight n * evenScale n

def scaledEven (v : Vector) : Vector := fun n => evenScale n * v (2*n)

theorem derivative_square_scaled (v : Vector) :
    scaledEven (derivativeStep (derivativeStep v)) =
      tangentOperator (scaledEven v) := by
  funext n
  cases n with
  | zero =>
    simp [scaledEven, derivativeStep, tangentOperator, lower, upper, evenScale, upperWeight,
      Nat.mul_add]
  | succ n =>
    unfold scaledEven tangentOperator
    rw [show 2*(n+1) = (2*n+1)+1 by omega]
    simp only [derivativeStep, lower, upper, evenScale,
      show 2*n+1+2 = (2*n+2)+1 by omega]
    unfold lowerWeight upperWeight
    grind

theorem derivative_iterate_scaled (n : Nat) (v : Vector) :
    scaledEven (iterate derivativeStep (2*n) v) =
      iterate tangentOperator n (scaledEven v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega]
    change scaledEven (derivativeStep (derivativeStep (iterate derivativeStep (2*n) v))) = _
    rw [derivative_square_scaled, ih]
    rfl

theorem scaledEven_origin : scaledEven origin = origin := by
  funext n
  cases n with
  | zero => rfl
  | succ n => simp [scaledEven, origin]

theorem tangent_moments (n : Nat) : moment derivativeStep (2*n) = moment tangentOperator n := by
  have h := congrFun (derivative_iterate_scaled n origin) 0
  simpa [moment, scaledEven, evenScale, scaledEven_origin] using h

#print axioms first_difference
#print axioms original_row
#print axioms transformed_row
#print axioms transformed_row_contract
#print axioms contracted_moments
#print axioms original_from_dyck
#print axioms tangent_moments

end A125054
