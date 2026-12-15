import OMAReductions.R_mo_181683_R2_H2_R1_H2_R1
import Mathlib

/-!
# Four auxiliary forms for MathOverflow 181683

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

/- The second cubic cancels one more leading coefficient. Its sign can
vary. After division by 144 its vanishing would force 3 ∣ h, then 3 ∣ d
by reducing modulo 9. This contradicts the original quartic modulo 3. -/

private theorem modNine (d h c : ℤ)
    (eq : d^4-1 = 4*(3*d+h)^2*(2*d+h)*c)
    (zero : 25720215109632*c^3 + 94991387268960*c^2*d + 54375221611440*c^2*h -
      21809689249932*c*d^2 - 19855088340840*c*d*h - 6050977446732*c*h^2 +
      284519485632*d^3 - 45124594818*d^2*h + 5453745150*d*h^2 - 384812105*h^3 = 0) :
    False := by
  ring_nf at zero
  have hh : 3 ∣ h^3 := by omega
  obtain ⟨a, ha⟩ := (show Prime (3 : ℤ) by norm_num).dvd_of_dvd_pow hh
  rw [ha] at zero eq
  ring_nf at zero
  have hd : 3 ∣ d^3 := by omega
  obtain ⟨b, hb⟩ := (show Prime (3 : ℤ) by norm_num).dvd_of_dvd_pow hd
  rw [hb] at eq
  ring_nf at eq
  omega

set_option maxHeartbeats 3000000 in
theorem sharper (h d e : ℤ) (hh : 2048 < h) (hd : 2 ≤ d)
    (hr : e % 432 = (7*h-6*d) % 432)
    (eq : e * (2 * (3*d+h)^2 * (2*d+h)) = 198*h^2*d^2 + 100*h^3*d + 14*h^4 - 216) :
    d < 270000000000 ∨ d^2 < 133*h^3 := by
  have hp : 0 < h := by omega
  have dp : 0 < d := by omega
  let R := 2 * (3*d+h)^2 * (2*d+h)
  let N := 198*h^2*d^2 + 100*h^3*d + 14*h^4 - 216
  have rp : 0 < R := by unfold R; positivity
  let F := -6385385073276*d^2*e + 74122733718*d*e^2 - 7152606778152*d*e*h +
    35119617903018*d*h^2 + 45939456*e^3 + 40991460939*e^2*h -
    2597626035422*e*h^2 + 16103630485415*h^3
  have bounds : 144 ≤ F ∨ F ≤ -144 := by
    obtain ⟨c,hc⟩ : ∃ c : ℤ, e = 7*h-6*d+432*c := by
      exact ⟨e/432 - (7*h-6*d)/432, by omega⟩
    rw [hc] at eq
    have quartic : d^4-1 = 4*(3*d+h)^2*(2*d+h)*c := by
      apply mul_left_cancel₀ (by decide : (216:ℤ) ≠ 0)
      linear_combination -eq
    have nz := modNine d h c quartic
    have factor : F = 144*(25720215109632*c^3 + 94991387268960*c^2*d + 54375221611440*c^2*h -
        21809689249932*c*d^2 - 19855088340840*c*d*h - 6050977446732*c*h^2 +
        284519485632*d^3 - 45124594818*d^2*h + 5453745150*d*h^2 - 384812105*h^3) := by
      unfold F
      rw [hc]
      ring
    rw [factor]
    apply (show ∀ z : ℤ, z ≠ 0 → 144 ≤ 144*z ∨ 144*z ≤ -144 by intro z hn; omega) _ nz
  change e * R = N at eq
  have ident : F*R^3 =
      -6385385073276*d^2*N*R^2 + 74122733718*d*N^2*R - 7152606778152*d*N*h*R^2 +
      35119617903018*d*h^2*R^3 + 45939456*N^3 + 40991460939*N^2*h*R -
      2597626035422*N*h^2*R^2 + 16103630485415*h^3*R^3 := by
    rw [← eq]
    unfold F
    ring
  have huge := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2048) hh.le 4
  rcases bounds with pos|neg
  · left
    have gap : 0 < 270000000000*144*R^3 - d*(F*R^3) := by
      have a : 0 < 1016854597109612160*h^4 - 124497729516492288 := by linarith only [huge]
      have b : 0 < 579445055334070272*h^4 - 214097264759093760 := by linarith only [huge]
      have i : 0 < 207079282927594368*h^4 - 136930374143418240 := by linarith only [huge]
      have j : 0 < 45714030483297024*h^4 - 38159507531554560 := by linarith only [huge]
      have k : 0 < 5722278495341184*h^4 - 3915015956023680 := by linarith only [huge]
      rw [ident]
      unfold N R
      convert (show 0 < 26486124127409664*d^9 + 175844985248530944*d^8*h +
        632988989101245312*d^7*h^2 + 1080015502724289792*d^6*h^3 +
        d^5*(1016854597109612160*h^4 - 124497729516492288) +
        d^4*(15505954583040*h^9 + (579445055334070272*h^4 - 214097264759093760)*h) +
        d^3*(14240791287936*h^10 + (207079282927594368*h^4 - 136930374143418240)*h^2) +
        d^2*(4356570666240*h^11 + (45714030483297024*h^4 - 38159507531554560)*h^3) +
        d*(443303544960*h^12 + (5722278495341184*h^4 - 3915015956023680)*h^4 + 462963871973376) +
        311040000000000*h^9 by positivity) using 1
      ring
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ R^3 by positivity)
    linarith only [gap, mul_le_mul_of_nonneg_right pos (show 0 ≤ d*R^3 by positivity)]
  · right
    have gap : 0 < 133^3*144*R^3*h^9 + d^6*(F*R^3) := by
      have a : 0 < 3915015956023680*h^4 - 462963871973376 := by linarith only [huge]
      rw [ident]
      unfold N R
      convert (show 0 < 1787499155872590336*d^14 + 6173103494751469056*d^13*h +
        9192764610898754688*d^12*h^2 + 7746366577275710208*d^11*h^3 +
        d^10*(4055585722890387840*h^4 + 124497729516492288) +
        d^9*(300152406528*h^9 + 1354912704665929728*h^5 + 214097264759093760*h) +
        d^8*(41080583175552*h^10 + 282497677072405632*h^6 + 136930374143418240*h^2) +
        d^7*(81259842193920*h^11 + 33601169516702976*h^7 + 38159507531554560*h^3) +
        d^6*(76465115186688*h^12 + 1742681504658816*h^8 + (3915015956023680*h^4 - 462963871973376)) +
        44198558433792*d^5*h^13 + 16854969027456*d^4*h^14 + 4265914334976*d^3*h^15 +
        691110645120*d^2*h^16 + 65045707776*d*h^17 + 2710237824*h^18 by positivity) using 1
      ring
    by_contra! hle
    have bad := pow_le_pow_left₀ (by positivity) hle 3
    linarith only [gap, mul_le_mul_of_nonneg_right neg (show 0 ≤ d^6*R^3 by positivity),
      mul_le_mul_of_nonneg_right bad (show 0 ≤ R^3 by positivity)]


/- After clearing denominators the fourth-degree form has one negative
constant term. Grouping powers by their residue modulo four makes the
positivity checks polynomial in d, h and h^4 - 16. -/
set_option maxHeartbeats 6000000 in
theorem fourth (h d e : ℤ) (hh : 2048 < h) (hd : 2 ≤ d)
    (hr : e % 432 = (7*h-6*d) % 432)
    (eq : e * (2 * (3*d+h)^2 * (2*d+h)) = 198*h^2*d^2 + 100*h^3*d + 14*h^4 - 216) :
    d^9 < 3*10^19*h*d^8 + 2*10^11*h^13 := by
  have hp : 0 < h := by omega
  have dp : 0 < d := by omega
  have hp4 : 0 < h^4-16 := by
    linarith only [pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2048) hh.le 4]
  obtain ⟨c,hc⟩ : ∃ c : ℤ, e = 7*h-6*d+432*c := by
    exact ⟨e/432 - (7*h-6*d)/432, by omega⟩
  rw [hc] at eq
  let W := 4*(3*d+h)^2*(2*d+h)
  let T := d^4-1
  have wp : 0 < W := by unfold W; positivity
  have quartic : T = W*c := by
    unfold T W
    apply mul_left_cancel₀ (by decide : (216:ℤ) ≠ 0)
    linear_combination -eq
  let P := -1922002590162575425536*c^4 - 40127430500766887072256*c^3*d - 20990161662096975669504*c^3*h
      + 75682047375957244719168*c^2*d^2 + 69558104489557368528000*c^2*d*h
      + 16799455158786918380736*c^2*h^2 - 2079036603532767530808*c*d^3
      - 844985790451409079468*c*d^2*h - 390843915313472856992*c*d*h^2 - 8205287277528184732*c*h^3
      + 14383928290643569615*d^4 - 1625693972602475808*d^3*h + 175826929963377996*d^2*h^2
      - 13985796865884408*d*h^3 + 619881830492508*h^4
  have ident : P*W^4 = - 1922002590162575425536*T^4 - 40127430500766887072256*T^3*W*d - 20990161662096975669504*T^3*W*h
      + 75682047375957244719168*T^2*W^2*d^2 + 69558104489557368528000*T^2*W^2*d*h
      + 16799455158786918380736*T^2*W^2*h^2 - 2079036603532767530808*T*W^3*d^3
      - 844985790451409079468*T*W^3*d^2*h - 390843915313472856992*T*W^3*d*h^2
      - 8205287277528184732*T*W^3*h^3 + 14383928290643569615*W^4*d^4
      - 1625693972602475808*W^4*d^3*h + 175826929963377996*W^4*d^2*h^2
      - 13985796865884408*W^4*d*h^3 + 619881830492508*W^4*h^4 := by
    rw [quartic]
    unfold P
    ring
  have pos : 0 < P*W^4 := by
    rw [ident]
    unfold T W
    convert (show 0 < 493943615936619730922262528*d^11*h + 1839761688344674401357437952*d^10*h^2
        + 3070317263418200648518483968*d^9*h^3
        + d^8*(3029050535594491399452353280*h^4 + 383656676593255733564006400)
        + d^7*(1961152329056693110531246080*h^5 + 1261393271328238028285386752*h)
        + d^6*(873562705264913764089996288*h^6 + 1802076853975080557977147392*h^2)
        + d^5*(272349274164013882519775232*h^7 + 1462494901663010719503323136*h^3)
        + d^4*(59083874032182805412293120*h^8 + 738063553303614396807235584*h^4 + 2896863006415866170904576)
        + d^3*(4927002600634933248*h^13 + 8636097033864417711306752*h^9 + 237335506447634089873735680*h^5 + 4881995801735400762273792*h)
        + d^2*(4706848492946095104*h^14 + 788325632879644464251904*h^10 + 47509663456644615832402944*h^6 + 3047251355640686342550528*h^2)
        + d*(1497707957728217088*h^15 + 37617331838345554595840*h^11 + 5413590192482369001916416*h^7 + 832194895190170769713152*h^3)
        + 158689748606082048*(h^4-16)^4 + 535294529672593073920*(h^4-16)^3
        + 294241672511016219614208*(h^4-16)^2 + 9091187941053517497836544*(h^4-16)
        + 72313383393620258206400512 by positivity) using 1
    ring
  have low : 1 ≤ P := by
    have := pos_of_mul_pos_left pos (by positivity)
    omega
  have gap : 0 < (3*10^19*h*d^8 + 2*10^11*h^13)*W^4 - d^9*(P*W^4) := by
    rw [ident]
    unfold T W
    convert (show 0 < 312272064063380269077737472*d^20*h + 1922578151655325598642562048*d^19*h^2
        + 4947049776581799351481516032*d^18*h^3
        + d^17*(7287524184405508600547646720*(h^4-16) + 116216730273894881875198341120)
        + d^16*h*(6967561910943306889468753920*(h^4-16) + 110219597303764672203214675968)
        + d^15*h^2*(4602400174735086235910003712*(h^4-16) + 71836325941786299216582912000)
        + d^14*h^3*(2168139685835986117480224768*(h^4-16) + 33227740071712767160180273152)
        + d^13*(737362845967817194587706880*(h^4-16)^2 + 22857547517666535829999384576*(h^4-16) + 176952974851896955599366287360)
        + d^12*h*(447768599365066752*(h^4-16)^3 + 180276564459028351811897344*(h^4-16)^2 + 5531514212354988855735713792*(h^4-16) + 42348546734427011226476843008)
        + d^11*h^2*(20375417107053904896*(h^4-16)^3 + 30977132387141494123183104*(h^4-16)^2 + 943742924611544978710496256*(h^4-16) + 7166777109029326970284968960)
        + d^10*h^3*(51951405642271782912*(h^4-16)^3 + 3559116335632483490983936*(h^4-16)^2 + 108438233868223837980293120*(h^4-16) + 823258558031986208445896704)
        + d^9*(68618475051393917952*(h^4-16)^4 + 249626444017527406926080*(h^4-16)^3 + 11607880052621783780385792*(h^4-16)^2 + 180779337127029682502163456*(h^4-16) + 938826956878712541793599488)
        + d^8*(59524761600000000000*h^17 + 7680000000000000000000*h^13)
        + 36506419200000000000*d^7*h^18 + 16269926400000000000*d^6*h^19
        + 5309644800000000000*d^5*h^20 + 1259417600000000000*d^4*h^21
        + 211763200000000000*d^3*h^22 + 23961600000000000*d^2*h^23 + 1638400000000000*d*h^24
        + 51200000000000*h^25 by positivity) using 1
    ring
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ W^4 by positivity)
  linarith only [gap, mul_le_mul_of_nonneg_right low (show 0 ≤ d^9*W^4 by positivity)]

end Defect

theorem OMA.solution : OMA.R_mo_181683_R2_H2_R1_H2_R1.H1 := by
  intro h d e hh hd he hr hb eq
  exact ⟨Defect.subquadratic h d e hh hd he hr hb eq, Defect.cubic h d e hh hd hr eq,
    Defect.sharper h d e hh hd hr eq, Defect.fourth h d e hh hd hr eq⟩
