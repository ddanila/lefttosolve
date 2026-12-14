import OMAReductions.R_oeis_a373443_R1_H2_R1_H1_R1_H1_R1

/-!
A373443. Source: Somu and Tran, Journal of Integer Sequences 27 (2024),
Table 1. Uses the practical multiplier and binary lift of R1.H2.R1.

The nonzero square classes of 8n+1 modulo seven give two roots below
14w, where w is a power of two and 128w² ≤ n < 512w². Both roots must
lie above 8w. If separated by 4w, the larger root shifted back by 7w
gives a practical representation. Thus the separation is 2w. Shifting
both roots back by 7w now forces two prime quotients. In particular
this excludes n ≥ 288w² in all three classes, without squarefreeness.
-/

namespace OMA.R_oeis_a373443_R1_H2_R1_H1_R1_H1_R1_H1_R1
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R1_H2_R1
open A373443Bridge A373443Lift A373443LiftBase

private def H (k : ℕ) := k*(2*k-1)
private theorem sigma (a : ℕ) :
    (∑ d ∈ (2^a).divisors, d) = 2*2^a-1 := by
  rw [Nat.sum_divisors_prime_pow (by norm_num)]
  simpa [pow_succ'] using geom_sum_mul_of_one_le (R := ℕ) (by omega : 1 ≤ 2) (a+1)

private theorem cover {n k m : ℕ} (hn : n ∈ S) (hp : IsPractical m)
    (hc : n ≡ H k [MOD m]) (hk : H k < n)
    (hb : n-H k ≤ m*((∑ d ∈ m.divisors, d)+1)) : False := by
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' hk.le).mp hc.symm
  have hqpos := Nat.pos_of_mul_pos_left (show 0 < m*q by omega)
  rw [hq] at hb
  exact hn.2 ⟨m*q,k,pracMul hp hqpos (Nat.le_of_mul_le_mul_left hb hp.1),by unfold H at *; omega⟩

private theorem band (n : ℕ) (h : 32 ≤ n) :
    ∃ a : ℕ, 32*(2^a)^2 ≤ n ∧ n < 128*(2^a)^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n < 128
    · exact ⟨0,by simpa,by simpa⟩
    obtain ⟨a,hl,hu⟩ := ih (n/4) (by omega) (by omega)
    exact ⟨a+1,by rw [pow_succ (2:ℕ) a,mul_pow]; omega,by rw [pow_succ (2:ℕ) a,mul_pow]; omega⟩

private theorem seven (a w : ℕ) (hw : w = 2^a) (hl : 32 ≤ w) :
    IsPractical (w*7) ∧ 110*w ≤ 7*((∑ d ∈ (w*7).divisors,d)+1) ∧
    15*w ≤ (∑ d ∈ (w*7).divisors,d)+1 := by
  subst w
  have cp : Nat.Coprime (2^a) 7 := (by decide : Nat.Coprime 2 7).pow_left a
  rw [Nat.Coprime.sum_divisors_mul cp,sigma,show (∑ d ∈ Nat.divisors 7,d) = 8 by decide]
  exact ⟨pracMul (twoPrac a) (by decide) (by rw [sigma]; omega),by omega,by omega⟩

private theorem floorH {x w : ℕ} (hw : 32 ≤ w) (h : x ≤ 8*w) :
    H x < 128*w^2 := by
  have h1 := Nat.mul_self_le_mul_self h
  have h2 := hex_add x
  unfold H
  by_cases hx : x = 0
  · subst x; simp; positivity
  nlinarith

private theorem gapH {x k w : ℕ} (hk : k ≤ x) (hx : x ≤ 16*w)
    (h : x ≤ k+10*w) : H x ≤ H k+440*w^2 := by
  unfold H
  have e : x = k+(x-k) := by omega
  have h0 : x-k ≤ 10*w := by omega
  have h1 : x+x+(x-k) ≤ 32*w+(x-k) := by omega
  have h2 := Nat.mul_le_mul_right (x-k) hx
  have h3 := Nat.mul_le_mul_left (10*w-(x-k)) (show x-k ≤ 22*w by omega)
  rw [Nat.sub_mul,Nat.sub_mul] at h3
  have h4 := Nat.mul_le_mul_right (x-k) h0
  have h5 := Nat.mul_le_mul_right (22*w) h0
  have h6 := Nat.sub_add_cancel h4
  have h7 := Nat.sub_add_cancel h5
  nlinarith only [hex_add x,hex_add k,h3,h4,h5,h6,h7,h2,hk,
    congrArg (fun z : ℕ => z*z) e,congrArg (fun z : ℕ => z*(x-k)) e]

private theorem bound {w n k a : ℕ} (hw : w = 2^a) (hl : 32 ≤ w)
    (hn : n ∈ S) (hc : n ≡ H k [MOD w*7])
    (h : n ≤ H k + 110*w^2) : n ≤ H k := by
  obtain ⟨hp,hs,_⟩ := seven a w hw hl
  by_contra! hlt
  apply cover hn hp hc hlt
  nlinarith [Nat.mul_le_mul_left w hs,Nat.sub_add_cancel hlt.le]

private theorem join7 {w n x k a : ℕ} (hw : w = 2^a)
    (hx : n ≡ H x [MOD w]) (hk : k ≡ x [MOD w]) (h : n ≡ H k [MOD 7]) :
    n ≡ H k [MOD w*7] := by
  have cp : Nat.Coprime w 7 := hw.symm ▸ (by decide : Nat.Coprime 2 7).pow_left a
  exact (Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨hx.trans (hex_congr hk.symm),h⟩

private theorem high {w n x k a : ℕ} (hw : w = 2^a) (hl : 32 ≤ w)
    (hn : n ∈ S) (hc : n ≡ H x [MOD 16*w]) (hx : x < 16*w)
    (hb : n ≤ H x) (hk : 2*w ≤ k) (hm : k ≡ x [MOD 2*w])
    (h : n ≡ H k [MOD 7]) : n ≤ H k := by
  by_cases he : x ≤ k
  · apply hb.trans
    unfold H
    gcongr
  have h2 : 2*w = 2^(1+a) := by rw [pow_add,← hw]; rfl
  have hx2 := hc.of_dvd (mul_dvd_mul (by decide : 2 ∣ 16) (dvd_refl w))
  by_cases hs : x ≤ k+10*w
  · apply bound h2 (by omega) hn (join7 h2 hx2 hm h)
    nlinarith [gapH (by omega : k ≤ x) hx.le hs]
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' (by omega : k ≤ x)).mp hm
  have hu' : u = 6 := by
    by_contra! hne
    rcases lt_or_gt_of_ne hne with e|e
    · have h5 := Nat.mul_le_mul_left (2*w) (show u ≤ 5 by omega); omega
    · have h7 := Nat.mul_le_mul_left (2*w) (show 7 ≤ u by omega); omega
  subst u
  have h4 : 4*w = 2^(2+a) := by rw [pow_add,← hw]; rfl
  have hm4 : k ≡ x [MOD 4*w] := by
    rw [Nat.modEq_iff_dvd' (by omega : k ≤ x),hu]
    exact ⟨3,by ring⟩
  apply bound h4 (by omega) hn (join7 h4
    (hc.of_dvd (mul_dvd_mul (by decide : 4 ∣ 16) (dvd_refl w))) hm4 h)
  unfold H at *
  nlinarith [hex_add x,Nat.mul_self_le_mul_self hx.le]


private theorem roots {w n a : ℕ} (x : ℕ) (hw : w = 2^a)
    (hr : n%7 = 0 ∨ n%7 = 1 ∨ n%7 = 3) :
    ∃ y z, y < z ∧ z < 14*w ∧ y ≡ x [MOD 2*w] ∧ z ≡ x [MOD 2*w] ∧
      n ≡ H y [MOD 7] ∧ n ≡ H z [MOD 7] := by
  have hh : ∃ i j, i%7 ≠ j%7 ∧ n ≡ H i [MOD 7] ∧ n ≡ H j [MOD 7] := by
    rcases hr with h|h|h
    · exact ⟨0,4,by decide,h,h⟩
    · exact ⟨1,3,by decide,h,h⟩
    · exact ⟨5,6,by decide,h,h⟩
  obtain ⟨i,j,hij,hi,hj⟩ := hh
  have cp : Nat.Coprime (2*w) 7 := by
    rw [hw,← pow_succ']
    exact (by decide : Nat.Coprime 2 7).pow_left _
  have aux (i : ℕ) : ∃ y, y < 14*w ∧ y ≡ x [MOD 2*w] ∧ y ≡ i [MOD 7] := by
    have hw' : 0 < w := by rw [hw]; positivity
    let y := Nat.chineseRemainder cp x i
    exact ⟨y.val,by rw [show 14*w=2*w*7 by ring]
                    exact Nat.chineseRemainder_lt_mul _ _ _ (by positivity) (by decide),y.property⟩
  obtain ⟨y,hy,hyx,hyi⟩ := aux i
  obtain ⟨z,hz,hzx,hzj⟩ := aux j
  have ne : y ≠ z := fun e => hij (hyi.symm.trans (e ▸ hzj))
  have ey := hi.trans (hex_congr hyi.symm)
  have ez := hj.trans (hex_congr hzj.symm)
  rcases ne.lt_or_gt with h|h
  · exact ⟨y,z,h,hz,hyx,hzx,ey,ez⟩
  · exact ⟨z,y,h,hy,hzx,hyx,ez,ey⟩

private theorem back {w n x z a : ℕ} (hw : w = 2^a)
    (hc : n ≡ H x [MOD 16*w]) (hz : z ≡ x [MOD 2*w]) (h : n ≡ H z [MOD 7])
    (hl : 7*w ≤ z) : n ≡ H (z-7*w) [MOD w*7] := by
  have hd : z-7*w ≡ z [MOD w] := by
    rw [Nat.modEq_iff_dvd' (Nat.sub_le _ _),Nat.sub_sub_self hl]
    exact dvd_mul_left _ _
  apply join7 hw (hc.of_dvd (dvd_mul_left _ 16)) (hd.trans (hz.of_dvd (dvd_mul_left _ 2)))
  apply h.trans
  apply hex_congr
  symm
  rw [Nat.modEq_iff_dvd' (Nat.sub_le _ _),Nat.sub_sub_self hl]
  exact dvd_mul_right _ _


private theorem pair {w n x a : ℕ} (hw : w = 2^a) (hl : 32 ≤ w)
    (hn : n ∈ S) (hc : n ≡ H x [MOD 16*w]) (hx : x < 16*w)
    (hb : n ≤ H x) (hlo : 128*w^2 ≤ n) (hr : n%7 = 0 ∨ n%7 = 1 ∨ n%7 = 3) :
    ∃ y, 8*w < y ∧ y < 12*w ∧ n ≤ H y ∧ n ≡ H y [MOD 2*w*7] ∧
      n ≡ H (y-7*w) [MOD w*7] ∧ n ≡ H (y-5*w) [MOD w*7] := by
  obtain ⟨y,z,hyz,hz,hyx,hzx,ey,ez⟩ := roots x hw hr
  obtain ⟨b,he⟩ := (Nat.modEq_iff_dvd' hyz.le).mp (hyx.trans hzx.symm)
  have hpos : 1 ≤ b := by
    by_contra! h
    have hb : b = 0 := by omega
    subst b
    omega
  have hle : y+2*w ≤ z := by have := Nat.mul_le_mul_left (2*w) hpos; omega
  have hhigh := high hw hl hn hc hx hb (by omega : 2*w ≤ z) hzx ez
  have h2 : 2*w = 2^(1+a) := by rw [pow_add,← hw]; rfl
  have hc' := join7 h2 (hc.of_dvd (mul_dvd_mul (by decide : 2 ∣ 16) (dvd_refl w))) hyx ey
  have hy : n ≤ H y := by
    apply bound h2 (by omega) hn hc'
    have hh : H z ≤ 392*w^2 := by
      unfold H
      nlinarith [hex_add z,Nat.mul_self_le_mul_self hz.le]
    nlinarith
  have lo : 8*w < y := by
    by_contra! h
    exact (floorH hl h).not_ge (hlo.trans hy)
  have hz' := back hw hc hzx ez (by omega)
  have hb2 : b ≤ 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left (2*w) (show 3 ≤ b by omega)
    omega
  have hb1 : b = 1 := by
    by_contra! h
    have : b = 2 := by omega
    subst b
    have hzy : y = z-7*w+3*w := by omega
    have hsmall : H y ≤ H (z-7*w)+110*w^2 := by
      unfold H
      nlinarith only [hex_add y,hex_add (z-7*w),congrArg (fun t : ℕ => t*t) hzy,
        Nat.mul_le_mul_right w (show z-7*w ≤ 7*w by omega),hzy,Nat.zero_le w]
    exact (floorH hl (by omega : z-7*w ≤ 8*w)).not_ge
      (hlo.trans (bound hw hl hn hz' (hy.trans hsmall)))
  subst b
  rw [show z-7*w=y-5*w by omega] at hz'
  exact ⟨y,lo,by omega,hy,hc',back hw hc hyx ey (by omega),hz'⟩

private theorem product {w a b c : ℕ} (hw : w = 2^a) (hl : 32 ≤ w)
    (hb : 2 ≤ b) (hbc : b ≤ c) (hu : b*c ≤ 34*w) : IsPractical (w*7*(b*c)) := by
  have hc : c ≤ 17*w := by nlinarith
  have hp := seven a w hw hl
  have hsmall : b ≤ 15*w := by nlinarith
  have h1 := pracMul hp.1 (show 0 < b by omega) (hsmall.trans hp.2.2)
  rw [← mul_assoc]
  apply pracMul h1 (by omega)
  by_cases h : b = 2
  · rw [h,show w*7*2=2*w*7 by ring]
    have := (seven (1+a) (2*w) (by rw [pow_add,← hw]; rfl) (by omega)).2.2
    omega
  have h2 := Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self _ h1.1.ne')
  nlinarith [Nat.mul_le_mul_left (w*7) (show 3 ≤ b by omega)]


private theorem primeGap {w a n k : ℕ} (hw : w = 2^a) (hl : 32 ≤ w)
    (hn : n ∈ S) (hc : n ≡ H k [MOD w*7]) (hk : H k < n)
    (hu : n ≤ H k+238*w^2) :
    ∃ q, q.Prime ∧ 15*w < q ∧ q ≤ 34*w ∧ n = H k + w*7*q := by
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' hk.le).mp hc.symm
  have en : n = H k + w*7*q := by omega
  have hpos : 0 < q := Nat.pos_of_mul_pos_left (show 0 < w*7*q by omega)
  have hlo : 15*w < q := by
    by_contra! h
    exact hn.2 ⟨_,k,pracMul (seven a w hw hl).1 hpos (h.trans (seven a w hw hl).2.2),
      by unfold H at en; omega⟩
  have hhi : q ≤ 34*w := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < w*7 by omega)
    nlinarith
  refine ⟨q,?_,hlo,hhi,en⟩
  by_contra h
  obtain ⟨b,c,hb,hc',e⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ q)).mp h
  have h1 : 2 ≤ b := by nlinarith
  have h2 : 2 ≤ c := by nlinarith
  have hp : IsPractical (w*7*q) := by
    rcases le_total b c with hbc|hbc
    · rw [← e]
      exact product hw hl h1 hbc (e ▸ hhi)
    · rw [← e,mul_comm b c]
      exact product hw hl h2 hbc (by rw [mul_comm,e]; exact hhi)
  exact hn.2 ⟨_,k,hp,by unfold H at en; omega⟩

private theorem closeGap {y w k : ℕ} (hk : y = k+7*w) (hy : y < 12*w) :
    H y ≤ H k+238*w^2 := by
  unfold H
  nlinarith only [hex_add y,hex_add k,congrArg (fun t : ℕ => t*t) hk,
    Nat.mul_le_mul_right w (show k ≤ 5*w by omega),hk,Nat.zero_le w]

private theorem diff {k w n p q : ℕ} (hw : 32 ≤ w)
    (ep : n = H k+w*7*p) (eq : n = H (k+2*w)+w*7*q) :
    7*q+8*k+8*w = 7*p+2 := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < w by omega)
  unfold H at *
  nlinarith only [hex_add k,hex_add (k+2*w),ep,eq]


private theorem binary {w n a : ℕ} (hw : w = 2^a)
    (hn : n ∈ S) (hu : n < 512*w^2) :
    ∃ x < 16*w, n ≡ H x [MOD 16*w] ∧ n ≤ H x := by
  obtain ⟨x,hx,hc⟩ := iterate_lift n 1 ⟨0,by decide,Nat.modEq_one⟩ (4+a)
  have he : 2^(4+a) = 16*w := by rw [pow_add,hw]; rfl
  rw [mul_one,he] at hx hc
  refine ⟨x,hx,hc,?_⟩
  by_contra! h
  apply cover hn (twoPrac (4+a)) (by rw [he]; exact hc) h
  rw [sigma,he,Nat.sub_add_cancel (by omega : 1 ≤ 2*(16*w))]
  nlinarith [Nat.sub_le n (H x)]

/-- Discriminants that are zero or nonsquares modulo seven. -/
def H1 : Prop := ∀ n ∈ S, (¬ ∃ r : ℕ, 8*n+1 ≡ r^2 [MOD 9]) →
    Squarefree (8*n+1) → n%5 ≠ 0 → n%5 ≠ 1 →
    n%7 ≠ 0 → n%7 ≠ 1 → n%7 ≠ 3 → n ≤ 1332329

/-- Two nearby hexagonal numbers must leave seven times the same
power of two times primes with a prescribed difference. -/
def H2 : Prop := ∀ n ∈ S, (¬ ∃ r : ℕ, 8*n+1 ≡ r^2 [MOD 9]) →
    Squarefree (8*n+1) → n%5 ≠ 0 → n%5 ≠ 1 → ∀ a k p q : ℕ,
    let w := 2^a
    32 ≤ w → 128*w^2 ≤ n → n < 288*w^2 → 8*n+1 ≡ 16*w^2 [MOD 7] →
    w < k → k < 5*w →
    n ≤ (k+7*w)*(2*(k+7*w)-1) → n ≡ (k+7*w)*(2*(k+7*w)-1) [MOD 2*w*7] →
    p.Prime → q.Prime → 15*w < q → q < p → p ≤ 34*w →
    7*q+8*k+8*w = 7*p+2 →
    n = k*(2*k-1)+w*7*p →
    n = (k+2*w)*(2*(k+2*w)-1)+w*7*q → n ≤ 1332329

theorem main : H1 → H2 → OMA.R_oeis_a373443_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hn h9 hs h0 h5
  by_cases hr : n%7 = 0 ∨ n%7 = 1 ∨ n%7 = 3
  swap
  · exact h1 n hn h9 hs h0 h5 (by omega) (by omega) (by omega)
  by_contra! hlarge
  obtain ⟨b,hlo,hhi⟩ := band n (by omega)
  cases b with
  | zero => norm_num at hhi; omega
  | succ a =>
    let w := 2^a
    rw [pow_succ' (2:ℕ) a,mul_pow] at hlo hhi
    have hu : n < 512*w^2 := by unfold w; omega
    have hl : 128*w^2 ≤ n := by unfold w; omega
    have hw : 32 ≤ w := by
      by_contra! h
      nlinarith [Nat.mul_self_lt_mul_self h]
    obtain ⟨x,hx,hc,hb⟩ := binary (a := a) rfl hn hu
    obtain ⟨y,hy,hy',hn',hc',hp,hq⟩ := pair (a := a) rfl hw hn hc hx hb hl hr
    let k := y-7*w
    have hk : y = k+7*w := by unfold k; omega
    have hk' : y-5*w = k+2*w := by omega
    rw [hk'] at hq
    have hgap := hn'.trans (closeGap hk hy')
    have hmono : H k ≤ H (k+2*w) := by unfold H; gcongr <;> omega
    obtain ⟨p,hp',_,hpu,ep⟩ := primeGap (a := a) rfl hw hn hp
      ((floorH hw (by omega)).trans_le hl) hgap
    obtain ⟨q,hq',hql,_,eq⟩ := primeGap (a := a) rfl hw hn hq
      ((floorH hw (by omega)).trans_le hl) (hgap.trans (Nat.add_le_add_right hmono _))
    have hd := diff (k := k) hw ep eq
    rw [hk] at hn' hc'
    have hupper : n < 288*w^2 := by
      have hyh : k+7*w < 12*w := by omega
      unfold H at hn'
      nlinarith [hex_add (k+7*w),Nat.mul_self_lt_mul_self hyh]
    have hmod : 8*n+1 ≡ 16*w^2 [MOD 7] := by
      have e : 4*k+4*w ≡ 1 [MOD 7] := by unfold Nat.ModEq; omega
      have he : (4*k-1)+4*w ≡ 0 [MOD 7] := by unfold Nat.ModEq at e ⊢; omega
      have he' : (4*k-1)^2 ≡ (4*w)^2 [MOD 7] := by
        have h1 := he.mul_right (4*k-1)
        have h2 := he.mul_right (4*w)
        rw [add_mul,zero_mul,← sq,mul_comm (4*w)] at h1
        rw [add_mul,zero_mul,← sq] at h2
        exact Nat.ModEq.add_right_cancel' _ (h1.trans ((show (4*w)^2+(4*k-1)*(4*w) ≡ 0 [MOD 7] by rw [add_comm]; exact h2).symm :
          (0:ℕ) ≡ (4*w)^2+(4*k-1)*(4*w) [MOD 7]))
      have hk1 : 8*H k+1 = (4*k-1)^2 := by
        have eq1 : 4*k-1+1 = 4*k := by omega
        unfold H
        nlinarith [hex_add k,congrArg (fun t : ℕ => t*t) eq1]
      rw [← hk1, mul_pow] at he'
      have hn7 : n ≡ H k [MOD 7] := by
        rw [ep]
        exact Nat.ModEq.add_left (H k) (Nat.modEq_zero_iff_dvd.mpr
          (dvd_mul_of_dvd_left (dvd_mul_left 7 w) p)) |>.trans (by simp [Nat.ModEq])
      exact ((hn7.mul_left 8).add_right 1).trans he'
    exact hlarge.not_ge (h2 n hn h9 hs h0 h5 a k p q hw hl hupper hmod (by change w < k; omega)
      (by change k < 5*w; omega) hn' hc' hp' hq' hql (by omega) hpu hd ep eq)

end OMA.R_oeis_a373443_R1_H2_R1_H1_R1_H1_R1_H1_R1
