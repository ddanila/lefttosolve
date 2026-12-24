import InputSign

/-! Third differences have a denominator-only signal of a prescribed minimum size. -/
namespace WeightedSign263
open Seed263 Plateau263 Curvature263 InputSign263

def rest (x d e : ℤ) := -6*x^2*d*e-5*x^2*e^2+4*x*d^3+4*x*e*d^2-d^4

lemma expand (X : ℕ → ℕ) (i : ℕ) :
    F X i = 2*(X i:ℤ)^2*X (i+1)*(E X (i+1)-E X i)+rest (X i) (D X i) (E X i) := by
  unfold F E D rest
  ring

lemma force {a h r f : ℤ} (ha : 0 < a) (hr : |r| < a)
    (eq : f = 2*a*h+r) {s : ℝ} (close : |s-(f:ℝ)| < 1) :
    (0 < h → (a:ℝ)*h < s) ∧ (h < 0 → s < (a:ℝ)*h) := by
  rw [abs_lt] at close hr
  constructor
  · intro l
    have e : a*h+1 ≤ f := by nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ h by omega) ha.le]
    have w : (a:ℝ)*h+1 ≤ f := by exact_mod_cast e
    linarith
  · intro l
    have e : f+1 ≤ a*h := by nlinarith [mul_le_mul_of_nonneg_left (show h ≤ -1 by omega) ha.le]
    have w : (f:ℝ)+1 ≤ (a:ℝ)*h := by exact_mod_cast e
    linarith

theorem cost {b X : ℕ → ℕ} {n i : ℕ} (p : path b X n) (l : n ≤ i) (late : 6 ≤ i)
    (bound : |rest (X i) (D X i) (E X i)| < (X i:ℤ)^2*X (i+1)) :
    let h := E X (i+1)-E X i
    (0 < h → (h:ℝ) < X (i+1)*test b i) ∧
    (h < 0 → (X (i+1):ℝ)*test b i < h) := by
  have a := (abs_nonneg _).trans_lt bound
  have v := force a bound (by rw [expand X i]; ring : F X i =
    2*((X i:ℤ)^2*X (i+1))*(E X (i+1)-E X i)+rest (X i) (D X i) (E X i))
    (errorBound p l late)
  have ap : 0 < (X i:ℝ)^2*X (i+1) := by exact_mod_cast a
  push_cast at v
  constructor
  · intro t
    apply lt_of_mul_lt_mul_left _ ap.le
    push_cast
    linarith only [v.1 t]
  · intro t
    apply lt_of_mul_lt_mul_left _ ap.le
    push_cast
    linarith only [v.2 t]

#print axioms expand
#print axioms force
#print axioms cost
end WeightedSign263
