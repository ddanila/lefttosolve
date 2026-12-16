import Mathlib

namespace Defect

/-- A forbidden interval around every rational slope at least two. -/
theorem slope (d s c a b : ℤ) (hd : 2 ≤ d) (hs : 2*d ≤ s)
    (hc : 1 ≤ c) (eq : d^4-1 = 4*(s+d)^2*s*c)
    (hb : 1 ≤ b) (small : b < d) (ha : 2*b ≤ a) :
    d < 7*b^3*(b*s-a*d)^2 := by
  let h := b*s-a*d
  have dp : 0 < d := by omega
  have sp : 0 < s := by omega
  have bp : 0 < b := by omega
  have ap : 0 < a := by omega
  have nz : h ≠ 0 := by
    intro hz
    have dv : d ∣ b := by
      refine ⟨b*d^3 - 4*(s+d)^2*a*c, ?_⟩
      unfold h at hz
      linear_combination -b*eq - 4*(s+d)^2*c*hz
    exact (not_le.mpr small) (Int.le_of_dvd bp dv)
  have one : 1 ≤ h^2 := by
    have : 0 < h^2 := sq_pos_of_ne_zero nz
    omega
  change d < 7*b^3*h^2
  by_contra! bad
  have cube : 1 ≤ b^3 := by simpa using pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1) hb 3
  have dl : 7*b^3 ≤ d := by nlinarith only [bad,mul_le_mul_of_nonneg_left one (show 0 ≤ b^3 by omega)]
  have t0 : 0 ≤ d+7*h := by
    have : 0 ≤ h^2+h := by
      rcases le_or_gt 0 h with hn|hn
      · positivity
      · nlinarith [mul_nonneg_of_nonpos_of_nonpos hn.le (show h+1 ≤ 0 by omega)]
    nlinarith only [this,bad,mul_le_mul_of_nonneg_right cube (sq_nonneg h)]
  have ad : a < d := by
    by_contra! ge
    have lower : d^2 ≤ 2*(b*s) := by
      unfold h at t0
      nlinarith [mul_le_mul_of_nonneg_right ge dp.le]
    have upper : 4*s^3 < d^4 := by
      nlinarith only [eq,mul_le_mul_of_nonneg_left hc (show 0 ≤ (s+d)^2*s by positivity),
        show 0 < d*s^2 by positivity, show 0 < d^2*s by positivity]
    have f := pow_le_pow_left₀ (sq_nonneg d) lower 3
    have g := mul_lt_mul_of_pos_left upper (show 0 < b^3 by positivity)
    have i := mul_le_mul_of_nonneg_right dl (show 0 ≤ d^4 by positivity)
    have j := mul_le_mul_of_nonneg_right (show 1 ≤ d by omega) (show 0 ≤ d^5 by positivity)
    nlinarith only [f,g,i,j,show 0 < b^3*d^4 by positivity]
  let W := (a*d+h)*((a+b)*d+h)^2
  let N := (3*a+b)*h^2+(8*a^2+8*a*b+2*b^2)*d*h+(6*a^3+10*a^2*b+5*a*b^2+b^3)*d^2
  let E := 4*a^2*(a+b)^3*c+b^3*((3*a+b)*h-a*(a+b)*d)
  have wp : 0 < W := by
    unfold W h
    convert (show 0 < b^3*s*(s+d)^2 by positivity) using 1
    ring
  have ident : E*W = b^3*(h^2*N-a^2*(a+b)^3) := by
    unfold E W N h
    linear_combination -b^3*a^2*(a+b)^3*eq
  let k := a-2*b
  let l := b-1
  let t := d+7*h
  have kp : 0 ≤ k := by unfold k; omega
  have lp : 0 ≤ l := by unfold l; omega
  have tp : 0 ≤ t := t0
  have low : (a+b)^3*d^2 < N := by
    have pos : 0 < 343*(N-(a+b)^3*d^2) := by
      convert (show (0 : ℤ) < 1715*d^2*k^3 + 12691*d^2*k^2*l + 12299*d^2*k^2 + 30870*d^2*k*l^2 + 59780*d^2*k*l + 28931*d^2*k + 24696*d^2*l^3 + 71638*d^2*l^2 + 69237*d^2*l + 22295*d^2 + 392*d*k^2*t + 1960*d*k*l*t + 1918*d*k*t + 2450*d*l^2*t + 4802*d*l*t + 2352*d*t + 21*k*t^2 + 49*l*t^2 + 49*t^2 by positivity) using 1
      unfold N k l t
      ring
    linarith
  have high : d*N < 7*W := by
    have pos : 0 < 343*(7*W-d*N) := by
      convert (show (0 : ℤ) < 343*d^3*k^3 + 3430*d^3*k^2*l + 2793*d^3*k^2 + 10290*d^3*k*l^2 + 17052*d^3*k*l + 6888*d^3*k + 9261*d^3*l^3 + 23030*d^3*l^2 + 18620*d^3*l + 4844*d^3 + 637*d^2*k^2*t + 3528*d^2*k*l*t + 3276*d^2*k*t + 4753*d^2*l^2*t + 8820*d^2*l*t + 4088*d^2*t + 126*d*k*t^2 + 343*d*l*t^2 + 322*d*t^2 + 7*t^3 by positivity) using 1
      unfold W N k l t
      ring
    linarith
  have ep : 1 ≤ E := by
    have ps : 0 < h^2*N-a^2*(a+b)^3 := by
      have npos : 0 < N := lt_trans (by positivity) low
      nlinarith only [low,mul_le_mul_of_nonneg_right one npos.le,
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ap.le ad.le 2)
          (show 0 ≤ (a+b)^3 by positivity)]
    have : 0 < E*W := ident.symm ▸ (show 0 < b^3*(h^2*N-a^2*(a+b)^3) by positivity)
    have := pos_of_mul_pos_left this wp.le
    omega
  have final := mul_lt_mul_of_pos_left high (show 0 < b^3*h^2 by positivity)
  have lt : d*(E*W) < 7*b^3*h^2*W := by
    rw [ident]
    linarith only [final,show 0 < d*b^3*a^2*(a+b)^3 by positivity]
  exact (not_le.mpr lt) (by nlinarith only [mul_le_mul_of_nonneg_right bad wp.le,
    mul_le_mul_of_nonneg_left ep (show 0 ≤ d*W by positivity)])

#print axioms slope

/-- Applied to the defect h = s - 2d from the upstream reduction. -/
theorem defectSlope (h d e : ℤ) (hh : 2048 < h) (hd : 2 ≤ d)
    (hr : e % 432 = (7*h-6*d) % 432)
    (eq : e * (2 * (3*d+h)^2 * (2*d+h)) = 198*h^2*d^2 + 100*h^3*d + 14*h^4 - 216)
    (j b : ℤ) (hj : 0 ≤ j) (hb : 1 ≤ b) (small : b < d) :
    d < 7*b^3*(b*h-j*d)^2 := by
  let c := e/432 - (7*h-6*d)/432
  have hc : e = 7*h-6*d+432*c := by unfold c; omega
  rw [hc] at eq
  have relation : d^4-1 = 4*((2*d+h)+d)^2*(2*d+h)*c := by
    apply mul_left_cancel₀ (by decide : (216:ℤ) ≠ 0)
    linear_combination -eq
  have cp : 1 ≤ c := by
    have := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) hd 4
    have pos : 0 < 4*((2*d+h)+d)^2*(2*d+h)*c := by omega
    have hp : 0 < h := by omega
    have dp : 0 < d := by omega
    have := pos_of_mul_pos_right pos (by positivity)
    omega
  have bound := slope d (2*d+h) c (2*b+j) b hd (by omega) cp relation hb small (by omega)
  rwa [show b*(2*d+h)-(2*b+j)*d = b*h-j*d by ring] at bound

#print axioms defectSlope
end Defect
