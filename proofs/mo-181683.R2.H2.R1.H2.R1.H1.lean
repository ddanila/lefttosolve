import OMAReductions.R_mo_181683_R2_H2_R1_H2_R1
import Mathlib

/-!
# Two auxiliary forms for MathOverflow 181683

Write R = 2(3d+h)²(2d+h), N = 198h²d² + 100h³d + 14h⁴ - 216.
Given eR = N, choose a homogeneous form F in d,h,e of degree k.
After substituting e = N/R, cancel the highest powers of d in R^k F
coming from the homogeneous part of N. The constant -216 contributes
a lower order correction. The congruence of e modulo 432 forces a
fixed divisor of F. Comparing that divisor with the expanded expression
gives the bounds. All identities and signs are checked over the integers.

The defect and quotient come from @AndrewG179's R2 and the residue
condition from @The-Little-Bee's reduction of R2.H2.
-/
namespace Defect

theorem subquadratic (h d e : ℤ) (hh : 2048 < h) (hd : 2 ≤ d)
    (he : 1 ≤ e) (hr : e % 432 = (7*h-6*d) % 432) (hb : 2*d*e < 11*h^2)
    (eq : e * (2 * (3*d+h)^2 * (2*d+h)) = 198*h^2*d^2 + 100*h^3*d + 14*h^4 - 216) :
    d^3 < 4500*h^5 := by
  have hp : 0 < h := by omega
  have dp : 0 < d := by omega
  let R := 2 * (3*d+h)^2 * (2*d+h)
  let N := 198*h^2*d^2 + 100*h^3*d + 14*h^4 - 216
  change e * R = N at eq
  have rp : 0 < R := by unfold R; positivity
  let F := 107811*(11*h^2-2*d*e) - 142659*h*e - 1552*e^2
  have div : 4 ∣ F := by
    obtain ⟨c,hc⟩ : ∃ c : ℤ, e = 7*h-6*d+432*c := by
      exact ⟨e/432 - (7*h-6*d)/432, by omega⟩
    refine ⟨309465*d^2 - 130758*d*h + 27815*h^2 - 72410112*c^2 -
      21275784*c*d - 17753796*c*h, ?_⟩
    unfold F
    rw [hc]
    ring
  have ident : F*R^2 =
      1676676672*d^4 + d^3*(23012352*h^5 + 3065439168*h) +
      d^2*(18651632*h^6 + 2172143952*h^2) + d*(5028512*h^7 + 653224608*h^3) +
      445040*h^8 + 71015184*h^4 - 72410112 := by
    calc
      _ = 107811*(11*h^2*R - 2*d*(e*R))*R - 142659*h*(e*R)*R -
          1552*(e*R)^2 := by unfold F; ring
      _ = _ := by rw [eq]; unfold N R; ring
  have pos : 0 < F*R^2 := by
    rw [ident]
    have big := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) hd 4
    have := show 72410112 < 1676676672*d^4 by linarith
    have rest : 0 < d^3*(23012352*h^5 + 3065439168*h) +
        d^2*(18651632*h^6 + 2172143952*h^2) + d*(5028512*h^7 + 653224608*h^3) +
        445040*h^8 + 71015184*h^4 := by positivity
    linarith only [rest,this]
  have low : 4 ≤ F := Int.le_of_dvd (pos_of_mul_pos_left pos (by positivity)) div
  have dh : 2*d < 11*h^2 := lt_of_le_of_lt (by nlinarith) hb
  have huge := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2048) hh.le 3
  have huge4 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2048) hh.le 4
  have lead : 0 < 315648*h^5 - 3065439168*h - 1676676672*d := by
    nlinarith only [dh, mul_le_mul_of_nonneg_right huge (sq_nonneg h),
      mul_le_mul_of_nonneg_right hh.le hp.le, hp]
  have gap : 0 < 18000*h^5*R^2 - d^3*(F*R^2) := by
    rw [ident]
    have a : 0 < 35780368*h^4 - 2172143952 := by linarith only [huge4]
    have b : 0 < 47459488*h^4 - 653224608 := by linarith only [huge4]
    have c : 0 < 26338960*h^4 - 71015184 := by linarith only [huge4]
    unfold R
    convert (show 0 < d^6*(315648*h^5 - 3065439168*h - 1676676672*d) +
      d^5*h^2*(35780368*h^4 - 2172143952) + d^4*h^3*(47459488*h^4 - 653224608) +
      d^3*h^4*(26338960*h^4 - 71015184) + 72410112*d^3 +
      7632000*d^2*h^9 + 1152000*d*h^10 + 72000*h^11 by positivity) using 1
    ring
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ R^2 by positivity)
  linarith only [gap, mul_le_mul_of_nonneg_right low (show 0 ≤ d^3*R^2 by positivity)]

set_option maxHeartbeats 3000000 in
theorem cubic (h d e : ℤ) (hh : 2048 < h) (hd : 2 ≤ d)
    (hr : e % 432 = (7*h-6*d) % 432)
    (eq : e * (2 * (3*d+h)^2 * (2*d+h)) = 198*h^2*d^2 + 100*h^3*d + 14*h^4 - 216) :
    d^5 < 51*h^8 + 1000000*d^4 := by
  have hp : 0 < h := by omega
  have dp : 0 < d := by omega
  by_cases small : d < h
  · have := pow_le_pow_left₀ dp.le small.le 5
    have := pow_le_pow_right₀ (show 1 ≤ h by omega) (show 5 ≤ 8 by decide)
    linarith [show 0 < h^8 by positivity, show 0 < d^4 by positivity]
  have dh := le_of_not_gt small
  let R := 2 * (3*d+h)^2 * (2*d+h)
  let N := 198*h^2*d^2 + 100*h^3*d + 14*h^4 - 216
  change e * R = N at eq
  have rp : 0 < R := by unfold R; positivity
  let F := 864*e^3 + (871398*d+492723*h)*e^2 -
    (34378740*d^2+44132088*d*h+20303360*h^2)*e + 189083070*d*h^2+117626069*h^3
  have div : 216 ∣ F := by
    obtain ⟨c,hc⟩ : ∃ c : ℤ, e = 7*h-6*d+432*c := by
      exact ⟨e/432 - (7*h-6*d)/432, by omega⟩
    refine ⟨322486272*c^3 + 739450944*c^2*d + 441389088*c^2*h - 89484408*c*d^2 -
      76125840*c*d*h - 26556460*c*h^2 + 1099334*d^3 - 141967*d^2*h +
      11696*d*h^2 - 267*h^3, ?_⟩
    unfold F
    rw [hc]
    ring
  let G := 44554847040*d^8 + 161156495808*d^7*h + 247594344624*d^6*h^2 +
    213450678144*d^5*h^3 + d^4*(2338776*h^8 + 113886249048*h^4 + 6775990848) +
    d^3*(2034784*h^9 + 38760185376*h^5 + 11736736704*h) +
    d^2*(565216*h^10 + 8244965216*h^6 + 7592389200*h^2) +
    d*(42304*h^11 + 1002058400*h^7 + 2135281824*h^3) -
    2136*h^12 + 53112920*h^8 + 220694544*h^4 - 40310784
  have ident : F*R^3 = 216*G := by
    calc
      _ = 864*(e*R)^3 + (871398*d+492723*h)*(e*R)^2*R -
          (34378740*d^2+44132088*d*h+20303360*h^2)*(e*R)*R^2 +
          (189083070*d*h^2+117626069*h^3)*R^3 := by unfold F; ring
      _ = _ := by rw [eq]; unfold N R G; ring
  have pos : 0 < G := by
    have h1 : 0 < 42304*d - 2136*h := by omega
    have h2 : 0 < 53112920*h^8 - 40310784 := by
      linarith [pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1) (show 1 ≤ h by omega) 8]
    unfold G
    convert (show 0 < 44554847040*d^8 + 161156495808*d^7*h + 247594344624*d^6*h^2 +
      213450678144*d^5*h^3 + d^4*(2338776*h^8 + 113886249048*h^4 + 6775990848) +
      d^3*(2034784*h^9 + 38760185376*h^5 + 11736736704*h) +
      d^2*(565216*h^10 + 8244965216*h^6 + 7592389200*h^2) +
      d*(1002058400*h^7 + 2135281824*h^3) + (42304*d - 2136*h)*h^11 +
      (53112920*h^8 - 40310784) + 220694544*h^4 by positivity) using 1
    ring
  have fpos : 0 < F*R^3 := by rw [ident]; positivity
  have low : 216 ≤ F := Int.le_of_dvd (pos_of_mul_pos_left fpos (by positivity)) div
  have huge := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2048) hh.le 4
  have gap : 0 < (51*h^8 + 1000000*d^4)*R^3 - d^5*G := by
    have a : 0 < 16577750952*h^4 - 6775990848 := by linarith only [huge]
    have b : 0 < 10991814624*h^4 - 11736736704 := by linarith only [huge]
    have c : 0 < 4347034784*h^4 - 7592389200 := by linarith only [huge]
    have j : 0 < 1037941600*h^4 - 2135281824 := by linarith only [huge]
    have k : 0 < 138887080*h^4 - 220694544 := by linarith only [huge]
    unfold R G
    convert (show 0 < 2101152960*d^13 + 2139504192*d^12*h + 5125655376*d^11*h^2 +
      13565321856*d^10*h^3 + d^9*(40680*h^8 + (16577750952*h^4 - 6775990848)) +
      d^8*(6293312*h^9 + (10991814624*h^4 - 11736736704)*h) +
      d^7*(12323504*h^10 + (4347034784*h^4 - 7592389200)*h^2) +
      d^6*(11535512*h^11 + (1037941600*h^4 - 2135281824)*h^3) +
      d^5*(6655800*h^12 + (138887080*h^4 - 220694544)*h^4 + 40310784) +
      d^4*(2537352*h^13 + 8000000*h^9) + 642192*d^3*h^14 +
      104040*d^2*h^15 + 9792*d*h^16 + 408*h^17 by positivity) using 1
    ring
  have rg : R^3 ≤ G := by
    linarith only [ident, mul_le_mul_of_nonneg_right low (show 0 ≤ R^3 by positivity)]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ R^3 by positivity)
  linarith only [gap, mul_le_mul_of_nonneg_left rg (show 0 ≤ d^5 by positivity)]

end Defect

theorem OMA.solution : OMA.R_mo_181683_R2_H2_R1_H2_R1.H1 := by
  intro h d e hh hd he hr hb eq
  exact ⟨Defect.subquadratic h d e hh hd he hr hb eq, Defect.cubic h d e hh hd hr eq⟩
