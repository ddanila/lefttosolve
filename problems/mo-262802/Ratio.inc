namespace MO262802

theorem ratio_squares {x t b c : ℕ} (hx : 0 < x) (hb : 0 < b) (bc : b < c)
    (hc : 2 ∣ c) (eq : x^(b+c) + (x+x*t)^b = (x*t)^c) :
    ∃ a v : ℕ, t = a^2 + v^2 := by
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le bc.le
  have scaled : x^c + (1+t)^b = x^e * t^c := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hx b)
    rw [Nat.mul_add, ← pow_add, ← mul_pow, Nat.mul_add, mul_one, eq, mul_pow,
        ← mul_assoc, ← pow_add, ← he]
  have h := congrArg (fun n : ℕ => (n : ZMod t)) scaled
  have cn : c ≠ 0 := by omega
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,ZMod.natCast_self,
    zero_pow cn,mul_zero,add_zero,one_pow] at h
  apply Nat.eq_sq_add_sq_of_isSquare_mod_neg_one
  obtain ⟨i,hi⟩ := hc
  refine ⟨(x : ZMod t)^i, ?_⟩
  rw [← pow_add, ← two_mul, ← hi]
  exact (eq_neg_of_add_eq_zero_left h).symm

theorem ratio_parameters {x z b c : ℕ} (hx : 1 < x) (xz : x < z) (dvd : x ∣ z)
    (hb : 0 < b) (bc : b < c) (hc : 2 ∣ c) (ex : 2 ∣ x)
    (eq : x^(b+c)+(x+z)^b=z^c) :
    c = b + Nat.gcd b c ∧ ∃ h : ℕ, h % 4 = 2 ∧ x = h^(b / Nat.gcd b c) := by
  have nc : ¬ x.Coprime z := by
    intro co
    have d := Nat.dvd_gcd (dvd_refl x) dvd
    rw [co.gcd_eq_one] at d
    exact hx.ne' (Nat.eq_one_of_dvd_one d)
  obtain ⟨B,E,d,h,hB,hE,hd,_,cop,bd,cd,_,g,f⟩ :=
    exponent_parameters (by omega : 0 < x) xz hb bc nc eq
  have gd : Nat.gcd b c = d := by
    rw [bd,cd,Nat.gcd_mul_right,(Nat.coprime_self_add_right.mpr cop).gcd_eq_one,one_mul]
  rw [Nat.gcd_eq_left dvd] at g
  have eh : 2 ∣ h := Nat.prime_two.dvd_of_dvd_pow (g ▸ ex : 2 ∣ h^B)
  obtain ⟨t,rfl⟩ := dvd
  obtain ⟨a,v,et⟩ := ratio_squares (by omega : 0 < x) hb bc hc eq
  rw [pow_add,← g] at f
  have div : h^E ∣ 1+t := by
    apply Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < x)
    rw [mul_add,mul_one]
    exact f
  have no : ¬ 4 ∣ 1+t := by
    rw [et]
    have sq (n : ℕ) : n^2 % 4 = 0 ∨ n^2 % 4 = 1 := by
      rw [Nat.pow_mod]
      have := Nat.mod_lt n (by decide : 0 < 4)
      interval_cases n%4 <;> decide
    have := sq a
    have := sq v
    omega
  have one : E = 1 := by
    by_contra ne
    exact no ((show 4 ∣ h^2 from pow_dvd_pow_of_dvd eh 2).trans
      ((pow_dvd_pow h (by omega : 2 ≤ E)).trans div))
  rw [one,pow_one] at div
  have hn : ¬ 4 ∣ h := fun d4 => no (d4.trans div)
  rw [gd,bd,cd,one,add_mul,one_mul,Nat.mul_div_cancel _ hd]
  exact ⟨rfl,h,by omega,g⟩

#print axioms ratio_squares
#print axioms ratio_parameters
end MO262802

namespace MO262802

theorem even_parameters {x z b c : ℕ} (hx : 1 < x) (xz : x < z) (dvd : x ∣ z)
    (hb : 0 < b) (bc : b < c) (eb : 2 ∣ b) (ec : 2 ∣ c)
    (eq : x^(b+c)+(x+z)^b=z^c) :
    ∃ B h : ℕ, 4 ≤ B ∧ 6 ≤ h ∧ h % 4 = 2 ∧ x = h^B ∧
      b = B * Nat.gcd b c ∧ c = (B+1) * Nat.gcd b c := by
  have ex := shared_prime hx xz dvd hb bc Nat.prime_two eb ec eq
  obtain ⟨ce,h,modh,xh⟩ := ratio_parameters hx xz dvd hb bc ec ex eq
  let d := Nat.gcd b c
  let B := b / d
  have be : B*d = b := Nat.div_mul_cancel (Nat.gcd_dvd_left b c)
  have dp : 0 < d := Nat.gcd_pos_of_pos_left c hb
  have two : 2 ≤ d := Nat.le_of_dvd dp (Nat.dvd_gcd eb ec)
  have ratio := shared_bound hx xz (Nat.le_of_dvd hb eb) bc dvd two eq
  have big : 4 ≤ B := by
    by_contra! hsmall
    have := Nat.mul_le_mul_right d (show B ≤ 3 by omega)
    change c = b+d at ce
    omega
  have nc : ¬ x.Coprime z := by
    intro co
    have d := Nat.dvd_gcd (dvd_refl x) dvd
    rw [co.gcd_eq_one] at d
    exact hx.ne' (Nat.eq_one_of_dvd_one d)
  have ne : h ≠ 2 := by
    intro h2
    rw [h2] at xh
    have co := prime_power_nonprimitive Nat.prime_two xh hx xz nc hb bc eq
    have : d = 1 := co.gcd_eq_one
    omega
  refine ⟨B,h,big,by omega,modh,xh,be.symm,?_⟩
  rw [add_mul,one_mul,be]
  exact ce

#print axioms even_parameters
end MO262802
