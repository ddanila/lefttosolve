import Mathlib

namespace MO262802

/-- In a proportional solution, c cannot exceed twice b. -/
theorem proportional_bound {x z b c : ℕ} (hx : 1 < x) (hxz : x < z)
    (hb : 0 < b) (hd : x ∣ z) (eq : x^(b+c) + (x+z)^b = z^c) :
    c ≤ 2*b := by
  by_contra! h
  obtain ⟨t, rfl⟩ := hd
  have ht : 1 < t := by
    by_contra! ht
    exact hxz.not_ge ((Nat.mul_le_mul_left x ht).trans (by simp))
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show b ≤ c by omega)
  have he' : b < e := by omega
  have hx0 : 0 < x := by omega
  have scaled : x^c + (1+t)^b = x^e * t^c := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hx0 b)
    rw [Nat.mul_add, ← pow_add, ← mul_pow, Nat.mul_add, mul_one, eq, mul_pow,
        ← mul_assoc, ← pow_add, ← he]
  have dvd : x^e ∣ (1+t)^b := by
    have d : x^e ∣ x^c := pow_dvd_pow x (by omega)
    exact (Nat.dvd_add_right d).mp (scaled.symm ▸ dvd_mul_right _ _)
  have hxt : x ≤ t := by
    have hh := (Nat.pow_lt_pow_right hx he').trans_le (Nat.le_of_dvd (by positivity) dvd)
    by_contra! hxt
    exact hh.not_ge (Nat.pow_le_pow_left (by omega) b)
  have hsmall : (1+t)^b < t^c := calc
    _ ≤ (t^2)^b := Nat.pow_le_pow_left (by nlinarith) b
    _ < t^c := by rw [← pow_mul]; exact Nat.pow_lt_pow_right ht h
  have big : 2 ≤ x^e :=
    (one_lt_pow₀ hx (by omega))
  have := Nat.mul_le_mul_right (t^c) big
  have := Nat.pow_le_pow_left hxt c
  omega

/-- With the gap and b=1 conditions from H2, proportional solutions
    must lie strictly between b and twice b. -/
theorem proportional_tail {x z b c : ℕ} (hx : 0 < x) (hxz : x < z)
    (hb : 0 < b) (nc : ¬ x.Coprime z) (hd : x ∣ z)
    (gap : c-b < c / Nat.gcd b c) (one : b = 1 → ¬ x ∣ z)
    (eq : x^(b+c) + (x+z)^b = z^c) : c < 2*b := by
  have hx' : 1 < x := by
    by_contra! h
    obtain rfl : x = 1 := by omega
    exact nc (by simp)
  have bound := proportional_bound hx' hxz hb hd eq
  have b2 : 2 ≤ b := by
    have : b ≠ 1 := fun h => one h hd
    omega
  by_contra! h
  obtain rfl : c = 2*b := by omega
  rw [Nat.gcd_eq_left (dvd_mul_left b 2), Nat.mul_div_cancel _ hb] at gap
  omega

/-- Remove any nontrivial common factor x leaving coprime bases y and t.
The remaining difference of powers is itself a b-th power. -/
theorem split_common {x y t b c e : ℕ} (hx : 1 < x) (ht : y < t) (cop : y.Coprime t)
    (hb : 0 < b) (he : 0 < e) (hce : c = b+e)
    (eq : (x*y)^(b+c) + (x*y+x*t)^b = (x*t)^c) :
    ∃ u w : ℕ, 1 < u ∧ 0 < w ∧ x^e = u^b ∧ y+t = u*w ∧
      t^c = (x*y)^b*y^c + w^b := by
  have scaled : x^e*((x*y)^b*y^c) + (y+t)^b = x^e * t^c := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < x) b)
    rw [Nat.mul_add, ← mul_pow x (y+t), Nat.mul_add x y t, ← mul_assoc, ← pow_add,
        ← hce, ← mul_assoc (x^b) (x^e), ← pow_add, ← hce, ← mul_pow x t, ← eq, pow_add, mul_pow _ _ c]
    ring
  have dvd : x^e ∣ (y+t)^b := (Nat.dvd_add_right (dvd_mul_right _ _)).mp
    (scaled.symm ▸ dvd_mul_right _ _)
  obtain ⟨r, hr⟩ := dvd
  rw [hr, ← Nat.mul_add] at scaled
  have sum := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < x^e) scaled
  have cp : (x^e).Coprime t := Nat.Coprime.of_dvd_left
    (show x^e ∣ (y+t)^b from ⟨r,hr⟩) ((Nat.coprime_add_self_left.mpr
      (cop)).pow_left b)
  have cr : (x^e).Coprime r := by
    have cx : x.Coprime t := cp.of_dvd_left (dvd_pow_self _ he.ne')
    have h := cx.pow_right c
    rw [← sum] at h
    exact ((Nat.coprime_add_iff_right (show x ∣ (x*y)^b*y^c from
      dvd_mul_of_dvd_left ((dvd_mul_right x y).trans (dvd_pow_self _ hb.ne')) _)).mp h).pow_left e
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (show IsUnit (gcd (x^e) r) by
    change IsUnit (Nat.gcd _ _); rw [cr.gcd_eq_one]; exact isUnit_one) hr.symm
  obtain ⟨w, hw⟩ := exists_eq_pow_of_mul_eq_pow (show IsUnit (gcd r (x^e)) by
    change IsUnit (Nat.gcd _ _); rw [cr.symm.gcd_eq_one]; exact isUnit_one)
      ((Nat.mul_comm r (x^e)).trans hr.symm)
  refine ⟨u,w,?_,?_,hu,?_,by rw [← hw,sum]⟩
  · have h := one_lt_pow₀ hx he.ne'
    rw [hu] at h
    exact (Nat.pow_lt_pow_iff_left hb.ne').mp (by simpa using h : 1^b < u^b)
  · by_contra! h
    rw [hw, show w = 0 by omega, zero_pow hb.ne', mul_zero] at hr
    have : 0 < t := by omega
    exact (by positivity : 0 < (y+t)^b).ne' hr
  · apply Nat.pow_left_injective hb.ne'
    dsimp only
    rw [mul_pow, ← hu, ← hw, hr]

/-- Splitting the coprime factors of (1+t)^b yields an integral scale u. -/
theorem split_scale {x t b c e : ℕ} (hx : 1 < x) (ht : 1 < t) (hb : 0 < b)
    (he : 0 < e) (hce : c = b+e)
    (eq : x^(b+c) + (x+x*t)^b = (x*t)^c) :
    ∃ u w : ℕ, 1 < u ∧ 0 < w ∧ x^e = u^b ∧ 1+t = u*w ∧ t^c = x^b + w^b := by
  simpa using split_common hx ht (Nat.coprime_one_left t) hb he hce (by simpa using eq)

private theorem odd_sum {n : ℕ} (h : Odd n) (a : ℕ) : a+1 ∣ a^n+1 := by
  have t := h.add_dvd_pow_add_pow (a : ℤ) 1
  rw [one_pow] at t
  exact_mod_cast t

/-- The extra factor cannot equal one in the narrow range. -/
theorem not_unit {x t b c e : ℕ} (ht : 1 < t) (hb : 2 ≤ b) (he : 0 < e)
    (heb : e < b) (hce : c = b+e) (hu : x^e = (1+t)^b)
    (hs : t^c = x^b + 1) : False := by
  have hc : Even c := by
    by_contra h
    have odd := Nat.not_even_iff_odd.mp h
    have dvd : 1+t ∣ x^b := (dvd_pow_self (1+t) (by omega : b ≠ 0)).trans
      (hu ▸ pow_dvd_pow x heb.le)
    have h1 := odd_sum odd t
    rw [hs, add_comm t] at h1
    have : 1+t ∣ 2 := (Nat.dvd_add_right dvd).mp (by simpa [add_assoc] using h1)
    have := Nat.le_of_dvd (by decide : 0 < 2) this
    omega
  have bo : Odd b := by
    by_contra h
    obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp h
    obtain ⟨j,hj⟩ := hc
    rw [hk,hj,pow_add,pow_add] at hs
    have hl : x^k < t^j := by
      by_contra! hle
      have := Nat.mul_self_le_mul_self hle
      omega
    have hp : 0 < x^k := by
      by_contra! h
      have := one_lt_pow₀ ht (by omega : j ≠ 0)
      have hh := Nat.mul_self_le_mul_self (show 2 ≤ t^j by omega)
      rw [show x^k = 0 by omega] at hs
      omega
    nlinarith
  have eo : Odd e := by grind
  have t2 : t = 2 := by
    have h1 := odd_sum eo (x^b)
    rw [← hs,← pow_mul,mul_comm,pow_mul,hu] at h1
    have hm : t ∣ ((1+t)^b)^b + 1 := (dvd_pow_self t (by omega : c ≠ 0)).trans h1
    have hh : 1+t ≡ 1 [MOD t] := by simp [Nat.ModEq]
    have hn := ((hh.pow b).pow b).add_right 1
    rw [one_pow,one_pow] at hn
    have h2 := Nat.le_of_dvd (by decide : 0 < 1+1) ((hn.dvd_iff (dvd_refl t)).mp hm)
    omega
  subst t
  have hv : (x^b : ℕ) ≡ 7 [MOD 8] := by
    have dv : 8 ∣ 2^c := pow_dvd_pow 2 (show 3 ≤ c by omega)
    rw [hs] at dv
    unfold Nat.ModEq
    omega
  have h8 := hv.pow e
  rw [← pow_mul,mul_comm,pow_mul,hu] at h8
  obtain ⟨k,hk⟩ := bo
  obtain ⟨j,hj⟩ := eo
  have h3 : 3^b ≡ 3 [MOD 8] := by
    rw [hk,pow_add,pow_mul]
    simpa using ((show 3^2 ≡ 1 [MOD 8] by decide).pow k).mul_right 3
  have h7 : 7^e ≡ 7 [MOD 8] := by
    rw [hj,pow_add,pow_mul]
    simpa using ((show 7^2 ≡ 1 [MOD 8] by decide).pow j).mul_right 7
  exact (by decide : ¬ 3 ≡ 7 [MOD 8]) ((h3.pow b).trans h3 |>.symm |>.trans (h8.trans h7))

/-- The remaining proportional range lies below the golden ratio. -/
theorem golden_bound {x z b c : ℕ} (hx : 1 < x) (hxz : x < z)
    (hb : 2 ≤ b) (hbc : b < c) (hcb : c < 2*b) (hd : x ∣ z)
    (eq : x^(b+c) + (x+z)^b = z^c) : (c-b)*c < b^2 := by
  obtain ⟨t,rfl⟩ := hd
  have ht : 1 < t := by
    by_contra! h
    exact hxz.not_ge ((Nat.mul_le_mul_left x h).trans (by simp))
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le hbc.le
  obtain ⟨u,w,hu,hw,scale,hprod,hs⟩ :=
    split_scale hx ht (by omega) (by omega : 0 < e) he eq
  have hw2 : 2 ≤ w := by
    by_contra! h
    obtain rfl : w = 1 := by omega
    rw [mul_one] at hprod
    rw [one_pow] at hs
    exact not_unit ht hb (by omega) (by omega) he (by rw [hprod,scale]) hs
  have hus : u+1 ≤ t := by nlinarith
  have hws : w ≤ t := by nlinarith
  have strict : u^c + w^b < t^c := calc
    _ = u^(c-1)*u + w^b := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ c)]
    _ < t^(c-1)*u + t^(c-1) := Nat.add_lt_add_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hus (by omega)) (by omega))
      ((Nat.pow_le_pow_left hws b).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    _ = t^(c-1)*(u+1) := by rw [mul_add,mul_one]
    _ ≤ t^(c-1)*t := Nat.mul_le_mul_left _ hus
    _ = t^c := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ c)]
  rw [hs] at strict
  have lt := Nat.pow_lt_pow_left (Nat.lt_of_add_lt_add_right strict) (by omega : b ≠ 0)
  rw [← pow_mul, mul_comm c b, pow_mul, ← scale, ← pow_mul, ← pow_mul] at lt
  rw [show c-b = e by omega, sq]
  exact (Nat.pow_lt_pow_iff_right hx).mp lt

private theorem wide_gap {x t w b c : ℕ} (ht : 1 < t) (hx : 1 < x)
    (hw : 0 < w) (hb : 0 < b)
    (hs : t^c = x^b + w^b) (hd : 2 ≤ Nat.gcd b c)
    (wide : 4*b ≤ 3*c) : t^2 < w^3 := by
  let d := Nat.gcd b c
  let q := c/d
  let k := b/d
  have qd : q*d = c := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have kd : k*d = b := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have lt : x^k < t^q := by
    by_contra! h
    have le := Nat.pow_le_pow_left h d
    rw [← pow_mul, ← pow_mul, qd, kd, hs] at le
    have : 0 < w^b := by positivity
    omega
  have gap : t^(c-q) + x^b < t^c := calc
    _ = (t^q)^(d-1) + (x^k)^(d-1)*x^k := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d), ← pow_mul, ← pow_mul,
        kd, Nat.mul_sub, qd, mul_one]
    _ < (t^q)^(d-1) + (t^q)^(d-1)*x^k := by
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left lt (by omega : d-1 ≠ 0)) (by positivity)) _
    _ = (t^q)^(d-1)*(1+x^k) := by ring
    _ ≤ (t^q)^(d-1)*t^q := Nat.mul_le_mul_left _ (by omega)
    _ = t^c := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d), ← pow_mul, qd]
  rw [hs] at gap
  have step : t^(c-q) < w^b := by omega
  have hq : 2*q ≤ c := by rw [mul_comm 2, ← qd]; exact Nat.mul_le_mul_left q hd
  have cmp : (t^2)^b < (w^3)^b := by
    rw [← pow_mul, ← pow_mul, mul_comm 3, pow_mul w b]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega : 0 < t)
      (by omega : 2*b ≤ (c-q)*3)) (by rw [pow_mul]; exact Nat.pow_lt_pow_left step (by decide))
  exact (Nat.pow_lt_pow_iff_left hb.ne').mp cmp

private theorem small_pair {u w t : ℕ} (hu : 1 < u) (ht : 1 < t)
    (prod : 1+t = u*w) (big : t^2 < w^3) (lt : w < u^2) :
    u = 2 ∧ w = 3 ∧ t = 5 := by
  have hw : 1 < w := by
    by_contra! h
    have := Nat.pow_le_pow_left h 3
    nlinarith
  have uw : u ≤ w := by
    by_contra! h
    have hh : w^2 ≤ t := by nlinarith
    have := Nat.pow_le_pow_left hh 2
    rw [← pow_mul] at this
    exact big.not_ge ((Nat.pow_le_pow_right (by omega : 0 < w) (by decide : 3 ≤ 2*2)).trans this)
  have heq : u^2 = w+1 := by
    by_contra! h
    have h2 : w+2 ≤ u^2 := by omega
    have h3 := Nat.mul_le_mul_right (w^2) h2
    have h4 := Nat.mul_le_mul_right w uw
    have h5 := congrArg (fun n : ℕ => n^2) prod
    nlinarith
  have hw' : w < 2*u := by
    by_contra! h
    have h3 := Nat.mul_le_mul_right (w^2) heq.le
    have h4 := Nat.mul_le_mul_right w h
    have h5 := congrArg (fun n : ℕ => n^2) prod
    nlinarith
  have : u = 2 := by nlinarith
  subst u
  omega

/-- For noncoprime exponents, the proportional range is below 4/3. -/
theorem shared_bound {x z b c : ℕ} (hx : 1 < x) (hxz : x < z)
    (hb : 2 ≤ b) (hbc : b < c) (hd : x ∣ z) (hg : 2 ≤ Nat.gcd b c)
    (eq : x^(b+c) + (x+z)^b = z^c) : 3*c < 4*b := by
  by_contra! wide
  obtain ⟨t,rfl⟩ := hd
  have ht : 1 < t := by
    by_contra! h
    exact hxz.not_ge ((Nat.mul_le_mul_left x h).trans (by simp))
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le hbc.le
  obtain ⟨u,w,hu,hw,scale,hprod,hs⟩ :=
    split_scale hx ht (by omega) (by omega : 0 < e) he eq
  have big := wide_gap ht hx hw (by omega) hs hg wide
  have hw2 : 1 < w := by
    by_contra! h
    have := Nat.pow_le_pow_left h 3
    nlinarith
  have xu : x ≤ u^3 := by
    apply (Nat.pow_le_pow_iff_left (by omega : b ≠ 0)).mp
    rw [← pow_mul, mul_comm 3, pow_mul, ← scale, ← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have tx : t < x := by
    by_contra! h
    have wt : w < t := by nlinarith
    have a := Nat.pow_lt_pow_left wt (by omega : b ≠ 0)
    have h1 := Nat.pow_le_pow_left h b
    have h2 := Nat.pow_le_pow_right (by omega : 0 < t) (show b+1 ≤ c by omega)
    rw [pow_succ] at h2
    have h3 := Nat.mul_le_mul_left (t^b) (show 2 ≤ t by omega)
    omega
  have ne : 1+t ≠ x := by
    intro h
    have wx : w ∣ x := by rw [← h,hprod]; exact dvd_mul_left _ _
    have wt : w ∣ t^c := by
      rw [hs]
      exact dvd_add (wx.trans (dvd_pow_self _ (by omega))) (dvd_pow_self _ (by omega))
    have co : w.Coprime t := Nat.Coprime.of_dvd_left
      (show w ∣ 1+t by rw [hprod]; exact dvd_mul_left _ _)
      (Nat.coprime_add_self_left.mpr (Nat.coprime_one_left t))
    exact hw2.ne' ((co.pow_right c).eq_one_of_dvd wt)
  have lt : w < u^2 := by
    by_contra! h
    have := Nat.mul_le_mul_left u h
    rw [← pow_succ', ← hprod, show 2+1 = (3:ℕ) by decide] at this
    omega
  obtain ⟨rfl,rfl,rfl⟩ := small_pair hu ht hprod big lt
  have evenx : 2 ∣ x := (Nat.prime_two.dvd_of_dvd_pow
    (show 2 ∣ x^e by rw [scale]; exact dvd_pow_self _ (by omega)))
  have xx : x = 8 := by omega
  subst x
  rw [show (8:ℕ) = 2^3 by decide, ← pow_mul] at scale
  have be := Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ)) scale
  rw [← be, show 3*e+e = 4*e by ring] at he
  rw [he, ← be, pow_mul, pow_mul, pow_mul] at hs
  have hlt : ((8:ℕ)^3+3^3)^e < (5^4)^e := Nat.pow_lt_pow_left (by decide) (by omega)
  have hle : (8^3)^e + (3^3)^e ≤ ((8:ℕ)^3+3^3)^e := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    rw [hj, pow_succ _ j, pow_succ _ j, pow_succ _ j, mul_add]
    gcongr <;> omega
  exact hlt.not_ge (hs.trans_le hle)

/-- For any nonprimitive solution the reduced upper base is determined by
the lower base, exponents and gcd, with a strict one-sided error bound. -/
theorem reduced_window {x z b c : ℕ} (hx : 0 < x) (hxz : x < z)
    (hb : 0 < b) (bc : b < c) (nc : ¬ x.Coprime z)
    (eq : x^(b+c) + (x+z)^b = z^c) :
    let g := Nat.gcd x z
    let y := x/g
    let t := z/g
    ∃ u w : ℕ, 1 < u ∧ 0 < w ∧ w < t ∧ g^(c-b) = u^b ∧
      y+t = u*w ∧ t^c = x^b*y^c + w^b ∧
      (t-1)*t^(c-1) < x^b*y^c ∧ x^b*y^c < t^c := by
  intro g y t
  have gp : 0 < g := Nat.gcd_pos_of_pos_left z hx
  have hg : 1 < g := by
    have gn : g ≠ 1 := nc
    omega
  have gy : g*y = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x z)
  have gt : g*t = z := Nat.mul_div_cancel' (Nat.gcd_dvd_right x z)
  have yt : y < t := by
    by_contra! h
    have := Nat.mul_le_mul_left g h
    omega
  obtain ⟨u,w,hu,hw,scale,prod,hs⟩ :=
    split_common hg yt (Nat.coprime_div_gcd_div_gcd gp) hb
      (Nat.sub_pos_of_lt bc) (Nat.add_sub_of_le bc.le).symm (by rw [gy,gt]; exact eq)
  rw [gy] at hs
  have wt : w < t := by nlinarith
  have small : w^b < t^(c-1) :=
    (Nat.pow_lt_pow_left wt hb.ne').trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨u,w,hu,hw,wt,scale,prod,hs,?_,by rw [hs]; exact Nat.lt_add_of_pos_right (by positivity)⟩
  have ht : (t-1)*t^(c-1) + t^(c-1) = t^c := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ t),
      ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ c)]
  omega

/-- The window forces a unique integer t by two strict power inequalities. -/
theorem reduced_unique {x z b c : ℕ} (hx : 0 < x) (hxz : x < z)
    (hb : 0 < b) (bc : b < c) (nc : ¬ x.Coprime z)
    (eq : x^(b+c) + (x+z)^b = z^c) :
    let g := Nat.gcd x z
    let N := x^b*(x/g)^c
    ∀ n : ℕ, n^c < N ↔ n < z/g := by
  intro g N n
  let t := z/g
  obtain ⟨_,_,_,_,_,_,_,_,lo,hi⟩ := reduced_window hx hxz hb bc nc eq
  change (t-1)*t^(c-1) < N at lo
  change N < t^c at hi
  constructor
  · intro hn
    exact (Nat.pow_lt_pow_iff_left (by omega : c ≠ 0)).mp (hn.trans hi)
  · intro hn
    change n < t at hn
    apply lt_of_le_of_lt _ lo
    calc
      n^c = n*n^(c-1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ c)]
      _ ≤ (t-1)*t^(c-1) := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hn.le _)

/-- No shared-factor solution can have x^b a perfect c-th power. -/
theorem no_exact_power {x z b c : ℕ} (hx : 0 < x) (hxz : x < z)
    (hb : 0 < b) (bc : b < c) (nc : ¬ x.Coprime z)
    (eq : x^(b+c) + (x+z)^b = z^c) (r : ℕ) : x^b ≠ r^c := by
  intro h
  let g := Nat.gcd x z
  let n := r*(x/g)
  have he : x^b*(x/g)^c = n^c := by rw [h, ← mul_pow]
  obtain ⟨_,_,_,_,_,_,_,_,_,hi⟩ := reduced_window hx hxz hb bc nc eq
  have hn : n < z/g := (Nat.pow_lt_pow_iff_left (by omega : c ≠ 0)).mp
    (he.symm.trans_lt hi)
  exact (reduced_unique hx hxz hb bc nc eq n).mpr hn |>.ne he.symm

end MO262802
