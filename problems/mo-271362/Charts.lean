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

/-- The two principal opens cover precisely the locus where their equations
generate the unit ideal. A Bézout relation reconstructs the normalized
coordinates without choosing a chart. -/
theorem inverse_of_bezout (x y z w p q : R) (h : x * w = y * z)
    (hu : chartA x y z * p + chartB y z w * q = 1) :
    let a := chartA x y z
    let b := chartB y z w
    let c := x * p + z * q
    let d := y * p + w * q
    (a * c, a * d, b * c, b * d) = (x, y, z, w) ∧ equation a b c d = 1 := by
  dsimp only
  have ⟨hc, hd⟩ := coordinates_agree x y z w h
  have hx : chartA x y z * (x * p + z * q) = x := by
    linear_combination x * hu - q * hc
  have hy : chartA x y z * (y * p + w * q) = y := by
    linear_combination y * hu - q * hd
  have hz : chartB y z w * (x * p + z * q) = z := by
    linear_combination z * hu + p * hc
  have hw : chartB y z w * (y * p + w * q) = w := by
    linear_combination w * hu + p * hd
  refine ⟨by rw [hx, hy, hz, hw], ?_⟩
  have ha := chartA_image (chartA x y z) (chartB y z w) (x * p + z * q) (y * p + w * q)
  have hb := chartB_image (chartA x y z) (chartB y z w) (x * p + z * q) (y * p + w * q)
  rw [hx, hy, hz] at ha
  rw [hy, hz, hw] at hb
  linear_combination -p * ha - q * hb -
    (equation (chartA x y z) (chartB y z w) (x * p + z * q) (y * p + w * q) - 1) * hu

theorem chartA_inverse (x y z w t : R) (h : x * w = y * z)
    (ht : chartA x y z * t = 1) :
    let a := chartA x y z
    let b := chartB y z w
    let c := x * t
    let d := y * t
    (a * c, a * d, b * c, b * d) = (x, y, z, w) ∧ equation a b c d = 1 := by
  simpa using inverse_of_bezout x y z w t 0 h (by simpa using ht)

theorem chartB_inverse (x y z w t : R) (h : x * w = y * z)
    (ht : chartB y z w * t = 1) :
    let a := chartA x y z
    let b := chartB y z w
    let c := z * t
    let d := w * t
    (a * c, a * d, b * c, b * d) = (x, y, z, w) ∧ equation a b c d = 1 := by
  simpa using inverse_of_bezout x y z w 0 t h (by simpa using ht)

theorem recover_normalized (a b c d p q : R)
    (he : equation a b c d = 1) (hu : a * p + b * q = 1) :
    (chartA (a * c) (a * d) (b * c), chartB (a * d) (b * c) (b * d),
      a * c * p + b * c * q, a * d * p + b * d * q) = (a, b, c, d) := by
  have hc : a * c * p + b * c * q = c := by linear_combination c * hu
  have hd : a * d * p + b * d * q = d := by linear_combination d * hu
  rw [chartA_image, chartB_image, he, mul_one, mul_one, hc, hd]

end MO271362
