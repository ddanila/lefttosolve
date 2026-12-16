namespace MO262802

lemma power_gap {A W d p m : ℕ} (prime : p.Prime) (hd : 2 ≤ d) (lt : W < A)
    (cop : A.Coprime W) (eq : A^d - W^d = p^m) : A-W ≤ d := by
  let r := A-W
  have pos : 0 < r := by unfold r; omega
  have div : r ∣ p^m := eq ▸ Nat.sub_dvd_pow_sub_pow A W d
  obtain ⟨i,hi,hr⟩ := (Nat.dvd_prime_pow prime).mp div
  have large : r^2 ≤ p^m := by
    rw [← eq]
    have w := Nat.pow_le_pow_left lt.le (d-1)
    have s : r ≤ A^(d-1) := (Nat.sub_le _ _).trans (Nat.le_self_pow (by omega) _)
    have h : r*r + W^d ≤ A^d := calc
      _ = r*r + W*W^(d-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ d)]
      _ ≤ r*A^(d-1)+W*A^(d-1) := by gcongr
      _ = A^d := by rw [← add_mul,show r+W=A by unfold r; omega,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rw [sq]; omega
  have sqdiv : r^2 ∣ A^d-W^d := by
    rw [eq,hr,← pow_mul]
    rw [hr,← pow_mul] at large
    exact pow_dvd_pow p ((Nat.pow_le_pow_iff_right prime.one_lt).mp large)
  have lin : r ∣ W^(d-1)*d := by
    apply (Nat.mul_dvd_mul_iff_right pos).mp
    rw [← sq]
    have h : (r : ℤ)^2 ∣ (A : ℤ)^d - (W : ℤ)^d := by
      have h' : (r : ℤ)^2 ∣ ((A^d-W^d : ℕ) : ℤ) := by exact_mod_cast sqdiv
      rwa [Nat.cast_sub (Nat.pow_le_pow_left lt.le d),Nat.cast_pow,Nat.cast_pow] at h'
    have g := sq_dvd_add_pow_sub_sub (r : ℤ) W d
    rw [show (W : ℤ)+r=A by unfold r; omega] at g
    have hg := dvd_sub h g
    rw [show (A : ℤ)^d-W^d-((A : ℤ)^d-W^(d-1)*r*d-W^d) =
        ((W : ℤ)^(d-1)*d)*r by ring] at hg
    exact_mod_cast hg
  have cr : r.Coprime W := (Nat.coprime_sub_self_left lt.le).mpr cop
  exact Nat.le_of_dvd (by omega) ((cr.pow_right _).dvd_of_dvd_mul_left lin)


theorem prime_power_proportional {x z b c p m : ℕ} (prime : p.Prime) (xp : x = p^m)
    (hx : 1 < x) (xz : x < z) (dvd : x ∣ z) (hb : 0 < b) (bc : b < c)
    (gap : c-b < c / Nat.gcd b c)
    (eq : x^(b+c)+(x+z)^b=z^c) : b.Coprime c := by
  let d := Nat.gcd b c
  let B := b / d
  let C := c / d
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ hb
  have bd : B*d = b := Nat.div_mul_cancel (Nat.gcd_dvd_left b c)
  have cd : C*d = c := Nat.div_mul_cancel (Nat.gcd_dvd_right b c)
  have cl : B < C := by
    by_contra! h
    have := Nat.mul_le_mul_right d h
    omega
  by_contra h
  have hd : 2 ≤ d := by change d ≠ 1 at h; omega
  have bound : d ≤ B := by
    change c-b < C at gap
    have l : (B+1)*(d-1) ≤ C*(d-1) := Nat.mul_le_mul_right (d-1) cl
    rw [Nat.mul_sub,Nat.mul_sub,cd,mul_one,mul_one] at l
    have e : (B+1)*d = b+d := by rw [add_mul,bd,one_mul]
    omega
  obtain ⟨t,rfl⟩ := dvd
  have ht : 1 < t := by
    by_contra! h'
    exact xz.not_ge ((Nat.mul_le_mul_left x h').trans (by simp))
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le bc.le
  obtain ⟨u,w,hu,hw,_,prod,hs⟩ := split_scale hx ht hb (by omega : 0 < e) he eq
  have wt : w < t := by nlinarith
  have cop : t.Coprime w := by
    have h' : t.Coprime (1+t) := Nat.coprime_add_self_right.mpr (Nat.coprime_one_right t)
    rw [prod] at h'
    exact h'.of_dvd_right (dvd_mul_left _ _)
  have big : B < t^C - w^B := by
    have r := Nat.pow_le_pow_right (by omega : 0 < t) (show B+1 ≤ C from cl)
    rw [pow_succ] at r
    have s := Nat.pow_le_pow_left wt.le B
    have l : B < t^B := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left ht B)
    have := Nat.mul_le_mul_left (t^B) (show 2 ≤ t by omega)
    omega
  have relation : (t^C)^d - (w^B)^d = p^(m*b) := by
    rw [← pow_mul,← pow_mul,bd,cd,hs,Nat.add_sub_cancel,xp,pow_mul]
  have lt : w^B < t^C := by omega
  have := power_gap prime hd lt ((cop.pow_left C).pow_right B) relation
  omega

#print axioms prime_power_proportional
end MO262802

namespace MO262802

theorem prime_power_nonprimitive {x z b c p m : ℕ} (prime : p.Prime) (xp : x = p^m)
    (hx : 1 < x) (xz : x < z) (nc : ¬ x.Coprime z) (hb : 0 < b) (bc : b < c)
    (eq : x^(b+c)+(x+z)^b=z^c) : b.Coprime c := by
  obtain ⟨B,E,d,h,hB,hE,hd,hh,co,bd,cd,ineq,gh,hdiv⟩ :=
    exponent_parameters (by omega : 0 < x) xz hb bc nc eq
  have gd : Nat.gcd b c = d := by
    rw [bd,cd,Nat.gcd_mul_right,(Nat.coprime_self_add_right.mpr co).gcd_eq_one]
    simp
  have gap : c-b < c / Nat.gcd b c := by
    rw [gd,bd,cd,Nat.mul_div_cancel _ hd,add_mul]
    omega
  apply prime_power_proportional prime xp hx xz _ hb bc gap eq
  have hxg : h^B ∣ x := by rw [← gh]; exact Nat.gcd_dvd_left _ _
  have hhx : h ∣ p^m := by
    rw [← xp]
    exact (dvd_pow_self h hB.ne').trans hxg
  obtain ⟨j,_,hjp⟩ := (Nat.dvd_prime_pow prime).mp hhx
  have ph : p ∣ h := by
    rw [hjp]
    apply dvd_pow_self
    intro e
    rw [e,pow_zero] at hjp
    omega
  have more : h^B*p ∣ x+z := by
    apply dvd_trans _ hdiv
    rw [pow_add]
    exact Nat.mul_dvd_mul_left _ (ph.trans (dvd_pow_self h hE.ne'))
  obtain ⟨i,im,hi⟩ := (Nat.dvd_prime_pow prime).mp (show h^B ∣ p^m by rwa [←xp])
  by_cases e : i = m
  · have g : Nat.gcd x z = x := gh.trans (hi.trans (by rw [e,←xp]))
    exact g ▸ Nat.gcd_dvd_right x z
  have mx : h^B * p ∣ x := by
    rw [hi,xp,←pow_succ]
    exact pow_dvd_pow p (by omega)
  have mz := (Nat.dvd_add_right mx).mp more
  have impossible := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left z (by omega : 0<x)) (Nat.dvd_gcd mx mz)
  rw [gh] at impossible
  have hp := prime.two_le
  nlinarith [pow_pos (show 0<h by omega) B]

#print axioms prime_power_nonprimitive
end MO262802
