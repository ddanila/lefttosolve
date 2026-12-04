import Mathlib

namespace MO271362

variable {R : Type*} [CommRing R]

def equation (a b c d : R) : R := a * d ^ 2 - b * c ^ 2

def chartA (x y z : R) : R := y ^ 2 - x * z

def chartB (y z w : R) : R := y * w - z ^ 2

theorem chartA_image (a b c d : R) :
    chartA (a * c) (a * d) (b * c) = a * equation a b c d := by
  unfold chartA equation
  ring

theorem chartB_image (a b c d : R) :
    chartB (a * d) (b * c) (b * d) = b * equation a b c d := by
  unfold chartB equation
  ring

theorem coordinates_agree (x y z w : R) (h : x * w = y * z) :
    x * chartB y z w = z * chartA x y z ∧
      y * chartB y z w = w * chartA x y z := by
  unfold chartA chartB
  constructor
  · linear_combination y * h
  · linear_combination z * h

theorem chartA_inverse (x y z w t : R) (h : x * w = y * z)
    (ht : chartA x y z * t = 1) :
    let a := chartA x y z
    let b := chartB y z w
    let c := x * t
    let d := y * t
    (a * c, a * d, b * c, b * d) = (x, y, z, w) ∧ equation a b c d = 1 := by
  dsimp only
  have ⟨hc, hd⟩ := coordinates_agree x y z w h
  have hx : chartA x y z * (x * t) = x := by linear_combination x * ht
  have hy : chartA x y z * (y * t) = y := by linear_combination y * ht
  have hz : chartB y z w * (x * t) = z := by linear_combination t * hc + z * ht
  have hw : chartB y z w * (y * t) = w := by linear_combination t * hd + w * ht
  refine ⟨by rw [hx, hy, hz, hw], ?_⟩
  have hj := chartA_image (chartA x y z) (chartB y z w) (x * t) (y * t)
  rw [hx, hy, hz] at hj
  linear_combination -t * hj - (equation (chartA x y z) (chartB y z w) (x * t) (y * t) - 1) * ht

theorem chartB_inverse (x y z w t : R) (h : x * w = y * z)
    (ht : chartB y z w * t = 1) :
    let a := chartA x y z
    let b := chartB y z w
    let c := z * t
    let d := w * t
    (a * c, a * d, b * c, b * d) = (x, y, z, w) ∧ equation a b c d = 1 := by
  dsimp only
  have ⟨hc, hd⟩ := coordinates_agree x y z w h
  have hx : chartA x y z * (z * t) = x := by linear_combination x * ht - t * hc
  have hy : chartA x y z * (w * t) = y := by linear_combination y * ht - t * hd
  have hz : chartB y z w * (z * t) = z := by linear_combination z * ht
  have hw : chartB y z w * (w * t) = w := by linear_combination w * ht
  refine ⟨by rw [hx, hy, hz, hw], ?_⟩
  have hj := chartB_image (chartA x y z) (chartB y z w) (z * t) (w * t)
  rw [hy, hz, hw] at hj
  linear_combination -t * hj - (equation (chartA x y z) (chartB y z w) (z * t) (w * t) - 1) * ht

end MO271362
