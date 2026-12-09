import Mathlib

namespace DworkFiniteDifferences

variable {R : Type*} [CommRing R]

def diff (f : ℕ → R) (j : ℕ) : R := f (j + 1) - f j

def differences : ℕ → (ℕ → R) → ℕ → R
  | 0, f => f
  | n + 1, f => differences n (diff f)

theorem differences_add (n : ℕ) (f g : ℕ → R) :
    differences n (fun j => f j + g j) =
      fun j => differences n f j + differences n g j := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have h : diff (fun j => f j + g j) = fun j => diff f j + diff g j := by
      funext j
      unfold diff
      ring
    simp only [differences, h, ih]

theorem differences_shift (n : ℕ) (f : ℕ → R) :
    differences n (fun j => f (j + 1)) = fun j => differences n f (j + 1) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have h : diff (fun j => f (j + 1)) = fun j => diff f (j + 1) := rfl
    simp only [differences, h, ih]

/-- Every mixed derivative contributing to the product has the stated divisor. -/
theorem dvd_differences_mul (q : R) (e n : ℕ) (f g : ℕ → R)
    (h : ∀ a b, a + b = n → ∀ x y, q ^ e ∣ differences a f x * differences b g y) :
    ∀ j, q ^ e ∣ differences n (fun x => f x * g x) j := by
  induction n generalizing f g with
  | zero =>
    intro j
    exact h 0 0 rfl j j
  | succ n ih =>
    intro j
    have productRule : diff (fun x => f x * g x) =
        fun x => diff f x * g x + f (x + 1) * diff g x := by
      funext x
      unfold diff
      ring
    simp only [differences, productRule, differences_add]
    apply dvd_add
    · apply ih
      intro a b hab x y
      exact h (a + 1) b (by omega) x y
    · apply ih
      intro a b hab x y
      rw [differences_shift]
      exact h a (b + 1) (by omega) (x + 1) y

/-- Pointwise congruences are preserved by every finite difference. -/
theorem dvd_differences_sub (d : R) (n : ℕ) (f g : ℕ → R)
    (h : ∀ j, d ∣ f j - g j) :
    ∀ j, d ∣ differences n f j - differences n g j := by
  induction n generalizing f g with
  | zero => exact h
  | succ n ih =>
    simp only [differences]
    apply ih
    intro j
    have equality : diff f j - diff g j = (f (j + 1) - g (j + 1)) - (f j - g j) := by
      unfold diff
      ring
    rw [equality]
    exact dvd_sub (h (j + 1)) (h j)

/-- Sequences whose (n)-th differences are divisible by (q^n) are
closed under pointwise multiplication. -/
theorem dvd_differences_mul_pow (q : R) (f g : ℕ → R)
    (hf : ∀ n j, q ^ n ∣ differences n f j)
    (hg : ∀ n j, q ^ n ∣ differences n g j) :
    ∀ n j, q ^ n ∣ differences n (fun x => f x * g x) j := by
  intro n
  apply dvd_differences_mul
  intro a b hab x y
  rw [← hab, pow_add]
  exact mul_dvd_mul (hf a x) (hg b y)

/-- If the multiplier in a first-order recurrence has enough divisibility
in all its differences, the solution gains a power at least every two steps. -/
theorem dvd_differences_of_recurrence (q : R) (f h : ℕ → R)
    (step : diff f = fun j => h j * f j)
    (multiplier : ∀ n j, q ^ max 1 n ∣ differences n h j) :
    ∀ n j, q ^ ((n + 1) / 2) ∣ differences n f j := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      intro j
      rw [differences, step]
      apply dvd_differences_mul
      intro a b hab x y
      have ha := multiplier a x
      have hb := ih b (by omega) y
      have hsum : (n + 1 + 1) / 2 ≤ max 1 a + (b + 1) / 2 := by omega
      exact (pow_dvd_pow q hsum).trans (by
        rw [pow_add]
        exact mul_dvd_mul ha hb)

end DworkFiniteDifferences
