import CurveGrowth

/-! A finite criterion for nonnegative third differences and an interval cost. -/
namespace CurveCost263
open Curvature263

theorem rounding {x d e h : ℤ} (px : 0 < x) (pd : 0 ≤ d)
    (small : 4*d^3+6*x*|e| *d+4*|e| *d^2 ≤ 2*x^2)
    (pos : 0 < x^2*(2*(x+d)*(x+3*d+3*e+h)-(x+2*d+e)^2) -
      (2*x*(x+2*d+e)-(x+d)^2)^2) : 0 ≤ h := by
  rw [third x d e h] at pos
  by_contra! neg
  have a : h ≤ -1 := by omega
  have b := mul_le_mul_of_nonneg_left a (show 0 ≤ 2*x^2*(x+d) by positivity)
  have c := mul_le_mul_of_nonneg_left (neg_le_abs e) (show 0 ≤ 6*x^2*d by positivity)
  have f := mul_le_mul_of_nonneg_left (le_abs_self e) (show 0 ≤ 4*x*d^2 by positivity)
  have g := mul_le_mul_of_nonneg_left small px.le
  linarith only [pos,b,c,f,g,show 0 ≤ 5*x^2*e^2 by positivity,
    show 0 ≤ 2*x^2*d by positivity,show 0 ≤ d^4 by positivity]

noncomputable def slope (Y : ℕ → ℕ) (i : ℕ) := riseSq Y (i+1) - riseSq Y i
  where riseSq (Z : ℕ → ℕ) (j : ℕ) := DefectLimit263.rise Z j ^ 2

theorem interval (Y : ℕ → ℕ) (m k : ℕ) :
    (∑ j ∈ Finset.range k, (charge Y (m+j) + 3*delta Y (m+j)^2)) =
      slope Y (m+k) - slope Y m + delta Y m^2 - delta Y (m+k)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,← Nat.add_assoc]
    have w : charge Y (m+k) + delta Y (m+k+1)^2 + 2*delta Y (m+k)^2 =
        slope Y (m+k+1) - slope Y (m+k) := telescope Y (m+k)
    linarith

theorem cost (Y : ℕ → ℕ) (m k : ℕ) (h : slope Y (m+k) ≤ slope Y m) :
    3*(∑ j ∈ Finset.range k, delta Y (m+j)^2) + delta Y (m+k)^2 ≤
      delta Y m^2 + ∑ j ∈ Finset.range k, max 0 (-charge Y (m+j)) := by
  have w := interval Y m k
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at w
  have a : (∑ j ∈ Finset.range k, -charge Y (m+j)) ≤
      ∑ j ∈ Finset.range k, max 0 (-charge Y (m+j)) :=
    Finset.sum_le_sum fun _ _ => le_max_right _ _
  rw [Finset.sum_neg_distrib] at a
  linarith

#print axioms rounding
#print axioms interval
#print axioms cost
end CurveCost263
