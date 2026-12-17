lemma scale_decay {w t : ℕ} (wt : 3*w ≤ 2*t) (B : ℕ) (h : 4 ≤ B) :
    (B+1)*w^B ≤ t^B := by
  induction B, h using Nat.le_induction with
  | base =>
    have e := Nat.pow_le_pow_left wt 4
    rw [mul_pow,mul_pow] at e
    norm_num at e ⊢
    omega
  | succ k hk ih =>
    rw [pow_succ,pow_succ]
    have a : (k+1+1)*w ≤ (k+1)*t := by
      nlinarith [Nat.mul_le_mul_left (k+1) wt]
    calc
      _ = ((k+1+1)*w)*w^k := by ring
      _ ≤ ((k+1)*t)*w^k := Nat.mul_le_mul_right _ a
      _ = (k+1)*w^k*t := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

lemma power_step (r w k : ℕ) :
    (r+w)^(k+1) ≤ r^(k+1)+(k+1)*w*(r+w)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.mul_le_mul_right (r+w) ih
    have e := Nat.mul_le_mul_right w (Nat.pow_le_pow_left (Nat.le_add_right r w) (k+1))
    rw [pow_succ (r+w) (k+1),pow_succ r (k+1)]
    rw [pow_succ (r+w) k] at *
    nlinarith

lemma quotient_window {T W Q k : ℕ} (hw : 0 < W) (h : 2*W ≤ T)
    (eq : (T-W)*Q+W^(k+2)=T^(k+2)) :
    T^(k+1) < Q ∧ Q ≤ (T-W)^(k+1)+(k+3)*W*T^k := by
  let R := T-W
  have rw' : R+W=T := Nat.sub_add_cancel (by omega)
  have ht : 0 < T := by omega
  have hr : 0 < R := by omega
  change R*Q+_=_ at eq
  have a : W^(k+1) < T^(k+1) :=
    (Nat.pow_lt_pow_iff_left (by omega : k+1 ≠ 0)).mpr (by omega)
  rw [pow_succ W (k+1),pow_succ T (k+1)] at eq
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := R)
    nlinarith [Nat.mul_lt_mul_of_pos_right a hw,congrArg (fun x => x*T^(k+1)) rw']
  have hi : Q ≤ T^(k+1)+2*W*T^k := by
    apply le_of_mul_le_mul_left _ hr
    have m := Nat.mul_le_mul_right (W*T^k) (show T ≤ 2*R by omega)
    rw [pow_succ T k] at eq ⊢
    nlinarith [congrArg (fun x => x*T^k*T) rw', Nat.zero_le (W^(k+1)*W)]
  have step := power_step R W k
  rw [rw'] at step
  change Q ≤ R^(k+1)+_
  nlinarith

lemma exp_threshold {B C b k : ℕ} (hB : k+2 ≤ B) (hC : B < C) (hb : b = B*(k+2)) :
    (B+C*k)*b ≤ C*(k+1)*(b-1) := by
  have e : C*(k+1) ≤ (C-B)*b := by
    have e1 : B*(k+1)+(C-B)*(k+1) = C*(k+1) := by
      rw [← add_mul,Nat.add_sub_of_le hC.le]
    rw [← e1,hb]
    have m := Nat.mul_le_mul_left (C-B) (show k+1 ≤ B by omega)
    have l := Nat.mul_le_mul_left (B*(k+1)) (show 1 ≤ C-B by omega)
    nlinarith
  have bpos : 1 ≤ b := by nlinarith
  have l := congrArg (fun x => C*(k+1)*x) (Nat.sub_add_cancel bpos)
  have m := congrArg (fun x => x*b) (Nat.sub_add_cancel hC.le)
  nlinarith only [e,l,m]

lemma no_paired_powers {T W r v b t w B C k : ℕ}
    (ht : 1 < t) (hw : 0 < w) (wt : 3*w ≤ 2*t)
    (hB : 4 ≤ B) (hd : k+2 ≤ B) (hC : B < C) (hb : b = B*(k+2))
    (te : T = t^C) (we : W = w^B)
    (left : T-W=r^b) (eq : (T-W)*v^b+W^(k+2)=T^(k+2)) : False := by
  have decay : (k+3)*W ≤ t^B := by
    rw [we]
    exact (Nat.mul_le_mul_right _ (show k+3 ≤ B+1 by omega)).trans (scale_decay wt B hB)
  have wp : 0 < W := we ▸ (by positivity : 0 < w^B)
  have tp : 0 < T := by rw [te]; positivity
  have tb : t^B ≤ T := te ▸ Nat.pow_le_pow_right (by omega) hC.le
  have tw : 2*W ≤ T := by nlinarith
  obtain ⟨lo,hi⟩ := quotient_window wp tw eq
  have bp : 0 < b := by nlinarith
  have hb2 : 2 ≤ b := by nlinarith
  have big : t^B*T^k < v^(b-1) := by
    apply (Nat.pow_lt_pow_iff_left bp.ne').mp
    rw [te,← pow_mul,← pow_add,← pow_mul,← pow_mul,mul_comm (b-1),pow_mul v]
    rw [te] at lo
    calc
      _ ≤ t^(C*(k+1)*(b-1)) := Nat.pow_le_pow_right (by omega) (exp_threshold hd hC hb)
      _ = ((t^C)^(k+1))^(b-1) := by rw [← pow_mul,← pow_mul,mul_assoc]
      _ < _ := (Nat.pow_lt_pow_iff_left (by omega : b-1 ≠ 0)).mpr lo
  have rlt : (r^(k+1))^b < v^b := by
    rw [← pow_mul,mul_comm,pow_mul,← left]
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.sub_le T W) _) lo
  have rv := (Nat.pow_lt_pow_iff_left bp.ne').mp rlt
  have gap : (r^(k+1))^b + v^(b-1) ≤ v^b := by
    have a := Nat.mul_le_mul_left (r^(k+1)) (Nat.pow_le_pow_left rv.le (b-1))
    have l := Nat.mul_le_mul_right (v^(b-1)) (show r^(k+1)+1 ≤ v by omega)
    rw [← pow_succ',Nat.sub_add_cancel bp] at a
    rw [← pow_succ' v,Nat.sub_add_cancel bp] at l
    nlinarith
  rw [← pow_mul,mul_comm (k+1),pow_mul,← left] at gap
  have le := Nat.mul_le_mul_right (T^k) decay
  omega

lemma make_quotient {T W : ℕ} (lt : W < T) (d : ℕ) :
    ∃ Q : ℕ, (T-W)*Q+W^d=T^d ∧ ∀ p : ℕ, p ∣ T-W → Q ≡ d*W^(d-1) [MOD p] := by
  induction d with
  | zero => exact ⟨0,by simp,fun _ _ => by simp; exact Nat.ModEq.refl _⟩
  | succ d ih =>
    obtain ⟨Q,h,md⟩ := ih
    refine ⟨T*Q+W^d,?_,?_⟩
    · rw [pow_succ,pow_succ]
      nlinarith [congrArg (fun x => x*T) h,
        congrArg (fun x => x*W^d) (Nat.sub_add_cancel lt.le)]
    intro p hp
    have e : T ≡ W [MOD p] := (Nat.modEq_iff_dvd' lt.le).mpr hp |>.symm
    have a := (e.mul (md p hp)).add_right (W^d)
    rw [show W*(d*W^(d-1))+W^d=(d+1)*W^(d+1-1) by
      cases d with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; rw [pow_succ W k]; ring] at a
    exact a

lemma split_powers {T W b d x : ℕ} (lt : W < T) (cop : T.Coprime W)
    (cd : x.Coprime d) (eq : T^d=x^b+W^d) :
    ∃ r v : ℕ, T-W=r^b ∧ (T-W)*v^b+W^d=T^d := by
  obtain ⟨Q,h,md⟩ := make_quotient lt d
  have fac : (T-W)*Q = x^b := by omega
  have co : (T-W).Coprime Q := by
    apply Nat.coprime_of_dvd
    intro p hp hr hq
    have a := md p hr
    have e : p ∣ d*W^(d-1) := by
      rw [Nat.dvd_iff_mod_eq_zero,← show Q%p=(d*W^(d-1))%p from a]
      exact Nat.mod_eq_zero_of_dvd hq
    have px := hp.dvd_of_dvd_pow (show p ∣ x^b by rw [← fac]; exact dvd_mul_of_dvd_left hr _)
    have pw := ((Nat.coprime_sub_self_left lt.le).mpr cop).of_dvd_left hr
    have pd := (pw.pow_right _).dvd_of_dvd_mul_right e
    exact hp.not_dvd_one ((cd.of_dvd px pd).gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) (dvd_refl p))
  obtain ⟨r,hr⟩ := exists_eq_pow_of_mul_eq_pow (show IsUnit (gcd (T-W) Q) by
    change IsUnit (Nat.gcd _ _); rw [co.gcd_eq_one]; exact isUnit_one) fac
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (show IsUnit (gcd Q (T-W)) by
    change IsUnit (Nat.gcd _ _); rw [co.symm.gcd_eq_one]; exact isUnit_one)
      ((Nat.mul_comm _ _).trans fac)
  exact ⟨r,v,hr,by rw [← hv,h]⟩

set_option maxHeartbeats 600000 in
theorem shared_divisor {x z b c d : ℕ} (hx : 1 < x) (xz : x < z) (dvd : x ∣ z)
    (hb : 0 < b) (bc : b < c) (hd : 2 ≤ d) (db : d ∣ b) (dc : d ∣ c)
    (gap : d*(c-b) < c) (ratio : 3*c < 4*b)
    (eq : x^(b+c)+(x+z)^b=z^c) : ¬ x.Coprime d := by
  intro co
  obtain ⟨B,hB⟩ := db
  obtain ⟨C,hC⟩ := dc
  rw [hB,hC] at bc gap ratio
  have lt := Nat.lt_of_mul_lt_mul_left bc
  have bound : 4 ≤ B := by
    have r : 3*C < 4*B := Nat.lt_of_mul_lt_mul_left (a := d) (by nlinarith only [ratio])
    omega
  have le : d ≤ B := by
    rw [← Nat.mul_sub] at gap
    have e := Nat.lt_of_mul_lt_mul_left gap
    have h := Nat.mul_le_mul_left (d-1) (show 1 ≤ C-B by omega)
    have l := Nat.add_sub_of_le lt.le
    have s : d*(C-B) = (d-1)*(C-B)+(C-B) := by
      rw [← Nat.succ_mul,show (d-1).succ = d by omega]
    omega
  obtain ⟨t,rfl⟩ := dvd
  have ht : 1 < t := by
    by_contra! h
    exact xz.not_ge ((Nat.mul_le_mul_left x h).trans (by simp))
  obtain ⟨u,w,hu,hw,_,prod,hs⟩ :=
    split_scale hx ht hb (by omega : 0 < c-b) (by omega) eq
  have wt : 3*w ≤ 2*t := by
    by_cases h : w = 1
    · omega
    have : 2 ≤ w := by omega
    nlinarith only [prod,hu,this]
  have pc : (t^C).Coprime (w^B) := by
    have cp : t.Coprime (1+t) := Nat.coprime_add_self_right.mpr (by simp)
    rw [prod] at cp
    exact (cp.of_dvd_right (dvd_mul_left w u)).pow C B
  have e : (t^C)^d=x^b+(w^B)^d := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm C,Nat.mul_comm B,← hB,← hC,hs]
  have l : w^B < t^C := lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : w ≤ t) B)
    (Nat.pow_lt_pow_right ht lt)
  obtain ⟨r,v,hr,hv⟩ := split_powers l pc co e
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm] at hk
  subst d
  exact no_paired_powers ht hw wt bound le lt (hB.trans (Nat.mul_comm ..)) rfl rfl hr hv

theorem shared_prime {x z b c p : ℕ} (hx : 1 < x) (xz : x < z) (dvd : x ∣ z)
    (hb : 0 < b) (bc : b < c) (hp : p.Prime) (pb : p ∣ b) (pc : p ∣ c)
    (eq : x^(b+c)+(x+z)^b=z^c) : p ∣ x := by
  have nc : ¬ x.Coprime z := by
    intro co
    have d := Nat.dvd_gcd (dvd_refl x) dvd
    rw [co.gcd_eq_one] at d
    exact hx.ne' (Nat.eq_one_of_dvd_one d)
  obtain ⟨B,E,d,h,hB,hE,hd,_,cop,bd,cd,ineq,_,_⟩ :=
    exponent_parameters (by omega : 0 < x) xz hb bc nc eq
  have gd : Nat.gcd b c = d := by
    rw [bd,cd,Nat.gcd_mul_right,(Nat.coprime_self_add_right.mpr cop).gcd_eq_one,one_mul]
  have pl : p ≤ Nat.gcd b c :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hb) (Nat.dvd_gcd pb pc)
  have pd : p ≤ d := by omega
  have gap : p*(c-b) < c := by
    have ce : c = b+E*d := by rw [cd,bd,add_mul]
    rw [show c-b=E*d by omega,cd]
    have pe := Nat.mul_le_mul_left E pd
    rw [← mul_assoc, mul_comm p E]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hd
  have p2 := hp.two_le
  have pb' := Nat.le_of_dvd hb pb
  have ratio := shared_bound hx xz (by omega : 2 ≤ b) bc dvd (by omega) eq
  by_contra hpx
  exact shared_divisor hx xz dvd hb bc p2 pb pc gap ratio eq
    (hp.coprime_iff_not_dvd.mpr hpx).symm

#print axioms shared_prime
end MO262802
