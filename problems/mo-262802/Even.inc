/-- A lower bound using the first two factors of the smaller power. -/
lemma separated {a v b : ℕ} (av : a < v) (hv : 2 ≤ v) (hb : 2 ≤ b) :
    3*v^(b-1) + 2*a^b ≤ 2*v^b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
  have ha := Nat.pow_le_pow_left (by omega : a ≤ v) k
  have e : 3*v + 2*a^2 ≤ 2*v^2 := by
    nlinarith [Nat.pow_le_pow_left (show a ≤ v-1 by omega) 2, Nat.sub_add_cancel (by omega : 1 ≤ v)]
  rw [show 2+k-1 = 1+k by omega,pow_add,pow_one,pow_add,pow_add]
  nlinarith [Nat.mul_le_mul_right (v^k) e, Nat.mul_le_mul_left (a^2) ha]

set_option maxHeartbeats 600000 in
theorem odd_proportional {x z b c : ℕ} (hx : 1 < x) (odd : Odd x)
    (xz : x < z) (dvd : x ∣ z) (hb : 0 < b) (bc : b < c)
    (eb : Even b) (ec : Even c) (eq : x^(b+c)+(x+z)^b=z^c) : False := by
  obtain ⟨t,rfl⟩ := dvd
  have ht : 1 < t := by
    by_contra! h
    exact xz.not_ge ((Nat.mul_le_mul_left x h).trans (by simp))
  obtain ⟨u,w,hu,hw,_,prod,hs⟩ :=
    split_scale hx ht hb (by omega : 0 < c-b) (by omega) eq
  obtain ⟨B,hB⟩ := eb
  obtain ⟨C,hC⟩ := ec
  let T := t^C
  let W := w^B
  have wt : 3*w ≤ 2*t := by
    by_cases h : w = 1
    · omega
    nlinarith
  have small : 3*W ≤ 2*t^B := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ B)
    unfold W
    rw [hj,pow_add,pow_add,pow_one,pow_one,← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul wt (Nat.pow_le_pow_left (by omega) j)
  have squares : T^2 = x^b + W^2 := by
    unfold T W
    rw [sq,sq,← pow_add,← pow_add,← hB,← hC]
    exact hs
  have tw : W < T := by nlinarith [show 0 < x^b by positivity]
  have pc : T.Coprime W := by
    have cp : t.Coprime (1+t) := Nat.coprime_add_self_right.mpr (by simp)
    rw [prod] at cp
    exact (cp.of_dvd_right (dvd_mul_left w u)).pow C B
  have fac : (T-W)*(T+W) = x^b := by
    nlinarith [Nat.sub_add_cancel tw.le]
  have co : (T-W).Coprime (T+W) := by
    have c2 := ((Nat.coprime_two_left.mpr odd).pow_right b).symm
    rw [← fac] at c2
    have c1 := c2.of_dvd_left (dvd_mul_right (T-W) (T+W))
    have cW := (Nat.coprime_sub_self_left tw.le).mpr pc
    rw [show T+W = 2*W+(T-W) by omega]
    exact Nat.coprime_add_self_right.mpr (c1.mul_right cW)
  obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow (show IsUnit (gcd (T-W) (T+W)) by
    change IsUnit (Nat.gcd _ _); rw [co.gcd_eq_one]; exact isUnit_one) fac
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (show IsUnit (gcd (T+W) (T-W)) by
    change IsUnit (Nat.gcd _ _); rw [co.symm.gcd_eq_one]; exact isUnit_one)
    ((Nat.mul_comm _ _).trans fac)
  have pos : 0 < W := by unfold W; positivity
  have av : a < v := (Nat.pow_lt_pow_iff_left hb.ne').mp (by omega : a^b < v^b)
  have v2 : 2 ≤ v := by
    by_contra! h
    have := Nat.pow_le_pow_left (by omega : v ≤ 1) b
    simp only [one_pow] at this
    omega
  have big : t^B < v^(b-1) := by
    apply (Nat.pow_lt_pow_iff_left hb.ne').mp
    rw [← pow_mul,← pow_mul,mul_comm (b-1),pow_mul v]
    calc
      _ ≤ t^(C*(b-1)) := Nat.pow_le_pow_right (by omega) (by nlinarith only [show B+1 ≤ C by omega, show B ≤ b-1 by omega, Nat.sub_add_cancel hb])
      _ = T^(b-1) := pow_mul _ _ _
      _ < _ := (Nat.pow_lt_pow_iff_left (by omega : b-1 ≠ 0)).mpr (by omega)
  have := separated av v2 (by omega : 2 ≤ b)
  omega

#print axioms odd_proportional
end MO262802
