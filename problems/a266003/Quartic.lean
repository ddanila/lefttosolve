import Linear

/-! A coefficient obstruction for the signed 4-3-2 problem. -/
namespace QuarticObstruction

set_option maxHeartbeats 4000000

-- Homogenize the last factor of the resultant and reduce modulo 11.
private theorem obstruction (a : ℚ) (ha : 2912*a^18 + 37296*a^16 - 32760*a^14 - 1337850*a^12 -
    6569667*a^10 - 16951761*a^8 - 26157006*a^6 - 23540868*a^4 - 10648503*a^2 - 1476225 = 0) : False := by
  let X := a.num
  let D : ℤ := a.den
  have eq : -1476225*D^18 - 10648503*D^16*X^2 - 23540868*D^14*X^4 - 26157006*D^12*X^6 -
      16951761*D^10*X^8 - 6569667*D^8*X^10 - 1337850*D^6*X^12 - 32760*D^4*X^14 + 37296*D^2*X^16 +
      2912*X^18 = 0 := by
    apply Int.cast_injective (α := ℚ)
    dsimp [X,D]
    push_cast
    have d := a.den_pos
    rw [← a.num_div_den] at ha
    field_simp at ha
    linarith only [ha]
  have mod11 : ∀ X D : ZMod 11, -1476225*D^18 - 10648503*D^16*X^2 - 23540868*D^14*X^4 -
      26157006*D^12*X^6 - 16951761*D^10*X^8 - 6569667*D^8*X^10 - 1337850*D^6*X^12 - 32760*D^4*X^14 +
      37296*D^2*X^16 + 2912*X^18 = 0 → X = 0 ∧ D = 0 := by
    decide +kernel
  obtain ⟨hx, hd⟩ := mod11 (X : ZMod 11) (D : ZMod 11) (by
    exact_mod_cast congrArg (fun x : ℤ => (x : ZMod 11)) eq)
  have dx := (ZMod.intCast_zmod_eq_zero_iff_dvd X 11).mp hx
  have dd := (ZMod.intCast_zmod_eq_zero_iff_dvd D 11).mp hd
  have h : (11 : ℕ) ∣ a.num.natAbs.gcd a.den :=
    Nat.dvd_gcd (by simpa [X] using Int.natAbs_dvd_natAbs.mpr dx)
      (by simpa [D] using Int.natAbs_dvd_natAbs.mpr dd)
  rw [a.reduced.gcd_eq_one] at h
  exact (by decide : ¬ (11 : ℕ) ∣ 1) h

-- The two branches use explicit Bézout identities in u.
private theorem incompatible (a u : ℚ) (hu : u ≠ 0)
    (hp : 4*a^7 - 40*a^6*u + 84*a^5*u^2 - 21*a^5 + 180*a^3*u^2 - 90*a^3 + 270*a^2*u + 81*a*u^2 - 81*a +
        270*u = 0)
    (hq : (-2*a^3 + 6*a^2*u + 9*u)*(4*a^6 - 96*a^5*u + 252*a^4*u^2 - 27*a^4 - 252*a^3*u + 432*a^2*u^2 -
        162*a^2 + 81*u^2 - 243) = 0) : False := by
  rcases mul_eq_zero.mp hq with h|h
  · have eq : -9*a*(2*a^6 + 7*a^4 + 28*a^2 + 27) = 0 := by
      linear_combination (2*a^2 + 3) * hp + (4*a^6 - 28*a^5*u - 6*a^4 - 60*a^3*u - 90*a^2 - 27*a*u - 90) * h
    have nz : 0 < 2*a^6 + 7*a^4 + 28*a^2 + 27 := by positivity
    have az : a = 0 := by
      rcases mul_eq_zero.mp eq with h|h
      · linarith
      exact (nz.ne' h).elim
    subst a
    apply hu
    linarith
  · have eq : 6*(2912*a^18 + 37296*a^16 - 32760*a^14 - 1337850*a^12 - 6569667*a^10 - 16951761*a^8 -
      26157006*a^6 - 23540868*a^4 - 10648503*a^2 - 1476225) = 0 := by
      linear_combination (-224*a^13 + 4704*a^12*u + 12432*a^11 - 48384*a^10*u + 97020*a^9 -
          285768*a^8*u + 235764*a^7 - 537516*a^6*u + 235143*a^5 - 425736*a^4*u + 71928*a^3 -
          120285*a^2*u + 6561*a - 10935*u) * hp + (224*a^14 - 1568*a^13*u - 7728*a^12 + 15456*a^11*u -
          23940*a^10 + 102312*a^9*u + 38664*a^8 + 218484*a^7*u + 252477*a^6 + 210276*a^5*u +
          393174*a^4 + 86265*a^3*u + 236439*a^2 + 10935*a*u + 36450) * h
    apply obstruction a
    linarith

-- Interpolation at -5 through 5 recovers the coefficients through degree ten.
private theorem centered (a b c d e g h i j k m n : ℚ)
    (F : ∀ t : ℚ, (t^3+a*t+b)^4 - (t^4+c*t^2+d*t+e)^3 +
        (g*t^4+h*t^3+i*t^2+j*t+k)^2 = m*t+n) : m = 0 := by
  have H10 : 4*a - 3*c = 0 := by
    linear_combination (1 * F (-5) - 10 * F (-4) + 45 * F (-3) - 120 * F (-2) + 210 * F (-1) -
        252 * F (0) + 210 * F (1) - 120 * F (2) + 45 * F (3) - 10 * F (4) + 1 * F (5)) / 3628800
  have H9 : 4*b - 3*d = 0 := by
    linear_combination (- 1 * F (-5) + 8 * F (-4) - 27 * F (-3) + 48 * F (-2) - 42 * F (-1) +
        42 * F (1) - 48 * F (2) + 27 * F (3) - 8 * F (4) + 1 * F (5)) / 725760
  have H8 : 6*a^2 - 3*c^2 - 3*e + g^2 = 0 := by
    linear_combination (- 1 * F (-5) + 13 * F (-4) - 69 * F (-3) + 204 * F (-2) - 378 * F (-1) +
        462 * F (0) - 378 * F (1) + 204 * F (2) - 69 * F (3) + 13 * F (4) - 1 * F (5)) / 120960
  have H7 : 12*a*b - 6*c*d + 2*g*h = 0 := by
    linear_combination (5 * F (-5) - 52 * F (-4) + 207 * F (-3) - 408 * F (-2) + 378 * F (-1) -
        378 * F (1) + 408 * F (2) - 207 * F (3) + 52 * F (4) - 5 * F (5)) / 120960
  have H6 : 4*a^3 + 6*b^2 - c^3 - 6*c*e - 3*d^2 + 2*g*i + h^2 = 0 := by
    linear_combination (13 * F (-5) - 190 * F (-4) + 1305 * F (-3) - 4680 * F (-2) + 9690 * F (-1) -
        12276 * F (0) + 9690 * F (1) - 4680 * F (2) + 1305 * F (3) - 190 * F (4) + 13 * F (5)) / 172800
  have H5 : 12*a^2*b - 3*c^2*d - 6*d*e + 2*g*j + 2*h*i = 0 := by
    linear_combination (- 13 * F (-5) + 152 * F (-4) - 783 * F (-3) + 1872 * F (-2) - 1938 * F (-1) +
        1938 * F (1) - 1872 * F (2) + 783 * F (3) - 152 * F (4) + 13 * F (5)) / 34560
  have H4 : a^4 + 12*a*b^2 - 3*c^2*e - 3*c*d^2 - 3*e^2 + 2*g*k + 2*h*j + i^2 = 0 := by
    linear_combination (- 82 * F (-5) + 1261 * F (-4) - 9738 * F (-3) + 52428 * F (-2) -
        140196 * F (-1) + 192654 * F (0) - 140196 * F (1) + 52428 * F (2) - 9738 * F (3) +
        1261 * F (4) - 82 * F (5)) / 362880
  have H3 : 4*a^3*b + 4*b^3 - 6*c*d*e - d^3 + 2*h*k + 2*i*j = 0 := by
    linear_combination (205 * F (-5) - 2522 * F (-4) + 14607 * F (-3) - 52428 * F (-2) +
        70098 * F (-1) - 70098 * F (1) + 52428 * F (2) - 14607 * F (3) + 2522 * F (4) - 205 * F (5)) / 181440
  have H2 : 6*a^2*b^2 - 3*c*e^2 - 3*d^2*e + 2*i*k + j^2 = 0 := by
    linear_combination (8 * F (-5) - 125 * F (-4) + 1000 * F (-3) - 6000 * F (-2) + 42000 * F (-1) -
        73766 * F (0) + 42000 * F (1) - 6000 * F (2) + 1000 * F (3) - 125 * F (4) + 8 * F (5)) / 50400
  have H1 : 4*a*b^3 - 3*d*e^2 + 2*j*k - m = 0 := by
    linear_combination (- 2 * F (-5) + 25 * F (-4) - 150 * F (-3) + 600 * F (-2) - 2100 * F (-1) +
        2100 * F (1) - 600 * F (2) + 150 * F (3) - 25 * F (4) + 2 * F (5)) / 2520
  -- Solve from the top down, treating zero leading terms separately.
  have Ec : c = 4*a/3 := by linarith only [H10]
  subst c
  have Ed : d = 4*b/3 := by linarith only [H9]
  subst d
  have Ee : e = (2*a^2 + 3*g^2)/9 := by linarith only [H8]
  subst e
  by_cases hg : g = 0
  · subst g
    have hab : a*b = 0 := by linarith only [H7]
    have hb : b = 0 := by
      rcases mul_eq_zero.mp hab with ha|hz
      · subst a
        nlinarith only [H6, sq_nonneg b, sq_nonneg h]
      exact hz
    subst b
    by_cases hh : h = 0
    · subst h
      have ha : a^3 = 0 := by linarith only [H6]
      have az : a = 0 := by simpa using ha
      subst a
      have hi : i^2 = 0 := by linarith only [H4]
      have iz : i = 0 := by simpa using hi
      subst i
      have hj : j^2 = 0 := by linarith only [H2]
      have jz : j = 0 := by simpa using hj
      subst j
      linarith only [H1]
    have iz := (mul_eq_zero.mp (show h*i = 0 by linarith only [H5])).resolve_left hh
    subst i
    have kz := (mul_eq_zero.mp (show h*k = 0 by linarith only [H3])).resolve_left hh
    subst k
    linarith only [H1]
  by_cases hb : b = 0
  · subst b
    have hz := (mul_eq_zero.mp (show g*h = 0 by linarith only [H7])).resolve_left hg
    subst h
    have jz := (mul_eq_zero.mp (show g*j = 0 by linarith only [H5])).resolve_left hg
    subst j
    linarith only [H1]
  have Eh : h = -2*a*b/(3*g) := by
    field_simp at H7 ⊢
    linarith only [H7]
  subst h
  have Ei : i = (2*a^3*g^2 - 6*a^2*b^2 + 36*a*g^4 - 9*b^2*g^2)/(27*g^3) := by
    field_simp at H6 ⊢
    linarith only [H6]
  subst i
  have Ej : j = 2*b*(2*a^4*g^2 - 6*a^3*b^2 - 27*a^2*g^4 - 9*a*b^2*g^2 + 54*g^6)/(81*g^5) := by
    field_simp at H5 ⊢
    linarith only [H5]
  subst j
  have Ek : k = -(4*a^6*g^4 - 72*a^5*b^2*g^2 + 180*a^4*b^4 - 99*a^4*g^6 + 180*a^3*b^2*g^4 +
      324*a^2*b^4*g^2 - 324*a^2*g^8 + 1620*a*b^2*g^6 + 81*b^4*g^4 - 243*g^10)/(1458*g^7) := by
    field_simp at H4 ⊢
    linarith only [H4]
  subst k
  exfalso
  -- The residual equations involve only a/g and b²/g³.
  apply incompatible (a/g) (b^2/g^3) (by exact div_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ hg))
  · field_simp at H3 ⊢
    rw [mul_zero] at H3
    have H3 := (mul_eq_zero.mp H3).resolve_left hb
    linarith only [H3]
  · field_simp at H2 ⊢
    linarith only [H2]

/-- A cubic fourth-power base and quartic cube and square bases
cannot represent a varying affine target, even with arbitrary signs. -/
theorem noAffine (A B C D E G H I J g h i j k m n : ℚ)
    (F : ∀ t : ℚ, (A*t^3+B*t^2+C*t+D)^4 - (E*t^4+G*t^3+H*t^2+I*t+J)^3 +
        (g*t^4+h*t^3+i*t^2+j*t+k)^2 = m*t+n) : m = 0 := by
  have top : A^4 - E^3 = 0 := by
    linear_combination (1 * F 0 - 12 * F 1 + 66 * F 2 - 220 * F 3 + 495 * F 4 - 792 * F 5 + 924 * F 6 -
        792 * F 7 + 495 * F 8 - 220 * F 9 + 66 * F 10 - 12 * F 11 + 1 * F 12) / 479001600
  by_cases ha : A = 0
  · subst A
    have he : E = 0 := by simpa using top
    subst E
    have hg : G^3 = 0 := by
      linear_combination -(- 1 * F 0 + 9 * F 1 - 36 * F 2 + 84 * F 3 - 126 * F 4 + 126 * F 5 -
          84 * F 6 + 36 * F 7 - 9 * F 8 + 1 * F 9) / 362880
    have gz : G = 0 := by simpa using hg
    subst G
    have sq : B^4 + g^2 = 0 := by
      linear_combination (1 * F 0 - 8 * F 1 + 28 * F 2 - 56 * F 3 + 70 * F 4 - 56 * F 5 + 28 * F 6 -
          8 * F 7 + 1 * F 8) / 40320
    have hb : B = 0 := by
      by_contra hb
      exact (show 0 < B^4 + g^2 by positivity).ne' sq
    subst B
    have gz : g = 0 := by simpa using sq
    subst g
    by_contra hm
    apply A266003.noAffine C D H I J h i j k m n hm
    simpa using F
  have he : E ≠ 0 := by
    intro hz
    subst E
    exact ha (by simpa using top)
  have hnext : 4*A^3*B - 3*E^2*G = 0 := by
    linear_combination (- 1 * F 0 + 11 * F 1 - 55 * F 2 + 165 * F 3 - 330 * F 4 + 462 * F 5 -
        462 * F 6 + 330 * F 7 - 165 * F 8 + 55 * F 9 - 11 * F 10 + 1 * F 11) / 39916800 - 66 * top
  -- The change t ↦ u*t+v makes both leading terms monic and centered.
  let u := A / E
  let v := -B / (3*A)
  have hu : u ≠ 0 := div_ne_zero ha he
  have au : A*u^3 = 1 := by
    unfold u
    field_simp
    linarith
  have eu : E*u^4 = 1 := by
    unfold u
    field_simp
    linarith
  have av : 3*A*v + B = 0 := by
    unfold v
    field_simp
    ring
  have ev : 4*E*v + G = 0 := by
    have hh : 4*E*B - 3*A*G = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 he)
      linear_combination A * hnext - 4*B * top
    unfold v
    field_simp
    linarith
  let a := (3*A*v^2+2*B*v+C)*u
  let b := A*v^3+B*v^2+C*v+D
  let c := (6*E*v^2+3*G*v+H)*u^2
  let d := (4*E*v^3+3*G*v^2+2*H*v+I)*u
  let e := E*v^4+G*v^3+H*v^2+I*v+J
  have vanish : m*u = 0 := by
    apply centered a b c d e (g*u^4) ((4*g*v+h)*u^3)
      ((6*g*v^2+3*h*v+i)*u^2) ((4*g*v^3+3*h*v^2+2*i*v+j)*u)
      (g*v^4+h*v^3+i*v^2+j*v+k) _ (m*v+n)
    intro t
    have x : A*(u*t+v)^3+B*(u*t+v)^2+C*(u*t+v)+D = t^3+a*t+b := by
      unfold a b
      linear_combination t^3 * au + u^2*t^2 * av
    have y : E*(u*t+v)^4+G*(u*t+v)^3+H*(u*t+v)^2+I*(u*t+v)+J =
        t^4+c*t^2+d*t+e := by
      unfold c d e
      linear_combination t^4 * eu + u^3*t^3 * ev
    have f := F (u*t+v)
    rw [x,y] at f
    linear_combination f
  exact (mul_eq_zero.mp vanish).resolve_right hu

end QuarticObstruction
#print axioms QuarticObstruction.noAffine
