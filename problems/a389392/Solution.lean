import CountingSeries
import Series
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

open PowerSeries

namespace A389392

private abbrev K := FractionRing (PowerSeries ℤ)

private theorem one_sub_X_pow_ne_zero {w : ℕ} (hw : 0 < w) :
    (1 - (X : PowerSeries ℤ) ^ w) ≠ 0 := by
  intro he
  have hc := congrArg constantCoeff he
  simp [hw.ne', constantCoeff_X] at hc

/-- The ordinary generating function in the statement, with its denominator cleared. -/
theorem tiling_series :
    let x : PowerSeries ℤ := X
    PowerSeries.mk (fun n => (OMA.S_oeis_a389392.a n : ℤ)) *
      ((x ^ 2 + 1) * (x + 1) ^ 2 * (x ^ 2 + x + 1) ^ 2 * (x - 1) ^ 4) =
    x ^ 5 * (1 + 9 * x + 19 * x ^ 2 + 29 * x ^ 3 + 27 * x ^ 4 +
      14 * x ^ 5 + 3 * x ^ 6 - 6 * x ^ 7) := by
  dsimp only
  let f : PowerSeries ℤ →+* K := algebraMap _ _
  have hf : Function.Injective f := IsFractionRing.injective _ _
  let x : K := f X
  have hx {w : ℕ} (hw : 0 < w) : 1 - x ^ w ≠ 0 := by
    simpa [x] using (map_ne_zero_iff f hf).mpr (one_sub_X_pow_ne_zero hw)
  have h₁ : 1 - x ≠ 0 := by simpa using hx Nat.one_pos
  have h₂ := hx (show 0 < (2 : ℕ) by decide)
  have h₃ := hx (show 0 < (3 : ℕ) by decide)
  have h₄ := hx (show 0 < (4 : ℕ) by decide)
  have hthree : (3 : K) ≠ 0 := by
    have h : (3 : PowerSeries ℤ) ≠ 0 := by
      intro he
      have hc := congrArg (constantCoeff (R := ℤ)) he
      change (constantCoeff (R := ℤ)) (3 : ℕ) = 0 at hc
      simp only [map_natCast] at hc
      omega
    simpa only [map_ofNat] using (map_ne_zero_iff f hf).mpr h
  have geom {w : ℕ} (hw : 0 < w) :
      f (positiveSeries ℤ w) = x ^ w / (1 - x ^ w) := by
    apply (eq_div_iff (hx hw)).mpr
    simpa [x] using congrArg f (positiveSeries_mul_denominator (R := ℤ) hw)
  have g₁ : f (positiveSeries ℤ 1) = x / (1 - x) := by simpa using geom Nat.one_pos
  have g₂ := geom (show 0 < (2 : ℕ) by decide)
  have g₃ := geom (show 0 < (3 : ℕ) by decide)
  have g₄ := geom (show 0 < (4 : ℕ) by decide)
  have hfull : f (fullSeries ℤ) =
      x / (3 * (1 - x)) * (x ^ 3 / (1 - x) ^ 3 - x ^ 3 / (1 - x ^ 3)) := by
    have hc := congrArg f (fullSeries_count ℤ)
    simp only [map_add, map_mul, map_ofNat, map_pow, g₁, g₃] at hc
    have he : f (fullSeries ℤ) =
        ((x / (1 - x)) ^ 4 - (x ^ 3 / (1 - x ^ 3)) * (x / (1 - x))) / 3 := by
      apply (eq_div_iff hthree).mpr
      linear_combination hc
    rw [he]
    field_simp
  have hsplit : f (splitSeries ℤ) =
      x ^ 4 / (1 - x) ^ 4 - 2 * x ^ 5 / ((1 - x ^ 2) * (1 - x ^ 3)) -
        2 * x ^ 4 / ((1 - x) * (1 - x ^ 3)) - x ^ 6 / (1 - x ^ 3) ^ 2 +
        x ^ 4 / (1 - x ^ 4) - x ^ 6 / ((1 - x ^ 4) * (1 - x ^ 2)) := by
    have hc := congrArg f (splitSeries_count ℤ)
    simp only [map_add, map_mul, map_pow, g₁, g₂, g₃, g₄] at hc
    have he : f (splitSeries ℤ) =
        (x / (1 - x)) ^ 4 + x ^ 4 / (1 - x ^ 4) -
        (x ^ 3 / (1 - x ^ 3)) * (x ^ 2 / (1 - x ^ 2)) -
        (x ^ 3 / (1 - x ^ 3)) * (x / (1 - x)) -
        (x / (1 - x)) * (x ^ 3 / (1 - x ^ 3)) -
        (x ^ 2 / (1 - x ^ 2)) * (x ^ 3 / (1 - x ^ 3)) -
        (x ^ 3 / (1 - x ^ 3)) * (x ^ 3 / (1 - x ^ 3)) -
        (x ^ 4 / (1 - x ^ 4)) * (x ^ 2 / (1 - x ^ 2)) := by
      linear_combination hc.symm
    rw [he]
    field_simp
    ring
  apply hf
  rw [totalSeries_count]
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, ← show x = f X from rfl,
    hfull, hsplit]
  exact family_series_identity x h₁ h₂ h₃ h₄ hthree

end A389392
