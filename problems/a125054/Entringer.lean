import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

namespace A125054

/-- The recurrence in the proposed A125054 statement. -/
def entringer : Nat → Nat → Nat
  | 0, _ => 1
  | _n + 1, 0 => 0
  | n + 1, k + 1 => entringer (n + 1) k + entringer n (n - k)

def difference (f : Nat → ℤ) (k : Nat) : ℤ := f (k+1) - f k

def differences : Nat → (Nat → ℤ) → Nat → ℤ
  | 0, f => f
  | r+1, f => difference (differences r f)

def row (n : Nat) (k : Nat) : ℤ := entringer n k

theorem difference_row (n k : Nat) :
    difference (row (n+1)) k = row n (n-k) := by
  simp [difference, row, entringer]

theorem difference_twice_row (n k : Nat) (hk : k ≤ n) :
    difference (difference (row (n+2))) k = -row n k := by
  change difference (row (n+2)) (k+1) - difference (row (n+2)) k = _
  rw [difference_row, difference_row,
    show n+1-k = (n+1-(k+1))+1 by omega]
  simp [row, entringer, show n-(n-k) = k by omega]

theorem differences_congr_on (r k : Nat) (f g : Nat → ℤ)
    (h : ∀ j, k ≤ j → j ≤ k+r → f j = g j) :
    differences r f k = differences r g k := by
  induction r generalizing k with
  | zero => exact h k (by omega) (by omega)
  | succ r ih =>
    simp only [differences, difference]
    rw [ih (k+1) (fun j lo hi => h j (by omega) (by omega)),
      ih k (fun j lo hi => h j lo (by omega))]

theorem differences_neg (r : Nat) (f : Nat → ℤ) (k : Nat) :
    differences r (fun j => -f j) k = -differences r f k := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    simp only [differences, difference, ih]
    ring

theorem differences_add (r s : Nat) (f : Nat → ℤ) :
    differences (r+s) f = differences r (differences s f) := by
  induction r with
  | zero => simp [differences]
  | succ r ih =>
    rw [Nat.succ_add, differences, differences, ih]

theorem differences_even (j n k : Nat) (hk : k ≤ n) :
    differences (2*j) (row (n+2*j)) k = (-1 : ℤ)^j * row n k := by
  induction j generalizing n k with
  | zero => simp [differences]
  | succ j ih =>
    have e : 2*(j+1) = 2*j+2 := by omega
    rw [e, ← Nat.add_assoc, differences_add]
    calc
      _ = differences (2*j) (fun i => -row (n+2*j) i) k := by
        apply differences_congr_on
        intro i _ hi
        exact difference_twice_row (n+2*j) i (by omega)
      _ = _ := by rw [differences_neg, ih n k hk, pow_succ]; ring

theorem differences_odd (j n k : Nat) (hk : k ≤ n) :
    differences (2*j+1) (row (n+2*j+1)) k = (-1 : ℤ)^j * row n (n-k) := by
  rw [show 2*j+1 = 1+2*j by omega, differences_add]
  change difference (differences (2*j) (row (n+2*j+1))) k = _
  unfold difference
  rw [show n+2*j+1 = n+1+2*j by omega,
    differences_even j (n+1) (k+1) (by omega), differences_even j (n+1) k (by omega),
    ← mul_sub]
  exact congrArg ((-1 : ℤ)^j * ·) (difference_row n k)

open Finset in
theorem newton_sum (n k : Nat) (f : Nat → ℤ) :
    (∑ j ∈ range (n+1), (n.choose j : ℤ) * differences j f k) = f (k+n) := by
  induction n generalizing k with
  | zero => simp [differences]
  | succ n ih =>
    have split (j : Nat) :
        ((n+1).choose (j+1) : ℤ) * differences (j+1) f k =
          (n.choose j : ℤ) * differences (j+1) f k +
            (n.choose (j+1) : ℤ) * differences (j+1) f k := by
      rw [Nat.choose_succ_succ, Nat.cast_add, add_mul]
    have shifted :
        (∑ j ∈ range (n+1), (n.choose (j+1) : ℤ) * differences (j+1) f k) + f k =
          ∑ j ∈ range (n+1), (n.choose j : ℤ) * differences j f k := by
      rw [sum_range_succ, sum_range_succ']
      simp [differences]
    rw [sum_range_succ', sum_congr rfl (fun j _ => split j), sum_add_distrib]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, show differences 0 f k = f k by rfl]
    rw [add_assoc, shifted]
    simp only [differences, difference, mul_sub, sum_sub_distrib, ih]
    rw [show k+1+n = k+(n+1) by omega]
    ring

def endpoint (n : Nat) : ℤ := row n n

/-- The sign in the Newton coefficient is constant over each pair of degrees. -/
def endpointTerm (n j : Nat) : ℤ :=
  (-1 : ℤ)^(j/2) * (if j % 2 = 1 then endpoint (n-j) else if j = n then 1 else 0)

theorem endpointTerm_eq (n j : Nat) (hj : j ≤ n) :
    differences j (row n) 0 = endpointTerm n j := by
  have parity : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases parity with even | odd
  · have e := differences_even (j/2) (n-j) 0 (Nat.zero_le _)
    rw [show 2*(j/2) = j by omega, show n-j+j = n by omega] at e
    rw [e, endpointTerm, even, if_neg (by decide : (0 : Nat) ≠ 1)]
    congr 1
    by_cases last : j = n
    · simp [last, row, entringer]
    · have pos : n-j = (n-j-1)+1 := by omega
      rw [if_neg last, pos]
      simp [row, entringer]
  · have e := differences_odd (j/2) (n-j) 0 (Nat.zero_le _)
    rw [show 2*(j/2)+1 = j by omega,
      show n-j+2*(j/2)+1 = n by omega, Nat.sub_zero] at e
    simpa [endpointTerm, odd, endpoint] using e

open Finset in
theorem endpoint_recurrence (n : Nat) :
    endpoint n = ∑ j ∈ range (n+1), (n.choose j : ℤ) * endpointTerm n j := by
  have e := newton_sum n 0 (row n)
  rw [Nat.zero_add] at e
  rw [endpoint, ← e]
  apply sum_congr rfl
  intro j hj
  rw [endpointTerm_eq n j (by simpa using hj)]

open Finset in
theorem endpoint_unique (candidate : Nat → ℤ)
    (recurrence : ∀ n, candidate n =
      ∑ j ∈ range (n+1), (n.choose j : ℤ) * (-1 : ℤ)^(j/2) *
        (if j % 2 = 1 then candidate (n-j) else if j = n then 1 else 0)) :
    ∀ n, candidate n = endpoint n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [recurrence, endpoint_recurrence]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ n := by simpa using hj
    unfold endpointTerm
    rw [mul_assoc]
    by_cases odd : j % 2 = 1
    · rw [if_pos odd, if_pos odd, ih (n-j) (by omega)]
    · rw [if_neg odd, if_neg odd]

#print axioms endpoint_unique
#print axioms endpoint_recurrence
#print axioms newton_sum
#print axioms differences_even
#print axioms differences_odd

end A125054
