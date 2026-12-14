import OMAReductions.R_oeis_a373443_R1_H2_R1_H1_R1

/-! A373443: a compatible pair of roots modulo 5 in a dyadic interval.
Uses the multiplier and lifting lemmas of the merged R1.H2.R1 reduction.
Source: Somu and Tran, Journal of Integer Sequences 27 (2024), Table 1.

Normalize by 32v² ≤ n < 128v² with v a power of two. Take the root x
modulo 8v. Unless H(x) already works, it is at least n. A nonzero
square discriminant modulo 5 supplies a pair of shifts x - iv which
solve the congruence modulo 5. Even shifts give the practical base
10v, others give 5v. The gap between two successive usable shifts
controls the remainder after the smaller root.

This covers the entire class 8n+1 ≡ 4v² modulo 5. In the other unit
square class, any exception forces x > 6v, a congruence modulo 40v,
and a prime quotient between 11v and 16v at shift three. H1 handles
the non-unit-square complement and H2 the forced prime configuration. -/
namespace OMA.R_oeis_a373443_R1_H2_R1_H1_R1_H1_R1
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R1_H2_R1
open A373443Bridge A373443Lift A373443LiftBase

private def H (k : ℕ) := k*(2*k-1)
private def Hit (x v n i : ℕ) := n ≡ H (x+(5-i%5)*v) [MOD 5]

private theorem choices (x v n : ℕ) (hv : ¬ 5 ∣ v)
    (hd : 8*n+1 ≡ 4*v^2 [MOD 5]) :
    Hit x v n 4 ∨ (Hit x v n 2 ∧ Hit x v n 6) ∨
    (Hit x v n 1 ∧ Hit x v n 5 ∧ Hit x v n 6) ∨
    (Hit x v n 2 ∧ Hit x v n 3 ∧ Hit x v n 7) := by
  have table : ∀ a b c : Fin 5, ¬ 5 ∣ b.val →
      8*c.val+1 ≡ 4*b.val^2 [MOD 5] →
      let f := fun i : ℕ => c.val ≡ H (a.val+(5-i%5)*b.val) [MOD 5]
      f 4 ∨ (f 2 ∧ f 6) ∨ (f 1 ∧ f 5 ∧ f 6) ∨ (f 2 ∧ f 3 ∧ f 7) := by decide +kernel
  have hx := Nat.mod_modEq x 5
  have hy := Nat.mod_modEq v 5
  have hz := Nat.mod_modEq n 5
  have h := table (Fin.ofNat 5 x) (Fin.ofNat 5 v) (Fin.ofNat 5 n)
    (by change ¬ 5 ∣ v%5; omega)
    ((((hz.mul_left 8).add_right 1).trans hd).trans ((hy.pow 2).mul_left 4).symm)
  have imp (i : ℕ) (e : n%5 ≡ H (x%5+(5-i%5)*(v%5)) [MOD 5]) : Hit x v n i :=
    hz.symm.trans (e.trans (hex_congr (hx.add (hy.mul_left _))))
  rcases h with h | ⟨a,b⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · exact .inl (imp 4 h)
  · exact .inr (.inl ⟨imp 2 a,imp 6 b⟩)
  · exact .inr (.inr (.inl ⟨imp 1 a,imp 5 b,imp 6 c⟩))
  · exact .inr (.inr (.inr ⟨imp 2 a,imp 3 b,imp 7 c⟩))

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

private theorem shifted {n x v i w a : ℕ} (hn : n ∈ S)
    (hc : n ≡ H x [MOD 8*v]) (hit : Hit x v n i)
    (hw : w = 2^a) (hv : 5 ≤ w) (hdiv : w ∣ 8*v) (hm : w ∣ i*v)
    (hi : i*v ≤ x) (hk : H (x-i*v) < n) (hb : n-H (x-i*v) ≤ 55*w^2) : False := by
  have hc5 : n ≡ H (x-i*v) [MOD 5] := by
    refine hit.trans (hex_congr ?_)
    apply (Nat.modEq_iff_dvd' (show x-i*v ≤ x+(5-i%5)*v by omega)).mpr _ |>.symm
    rw [show x+(5-i%5)*v-(x-i*v) = (5-i%5+i)*v by rw [add_mul]; omega]
    exact dvd_mul_of_dvd_left (by omega) _
  have hcw : n ≡ H (x-i*v) [MOD w] :=
    (hc.of_dvd hdiv).trans (hex_congr ((Nat.modEq_iff_dvd' (Nat.sub_le x (i*v))).mpr
      (by rwa [Nat.sub_sub_self hi])).symm)
  subst w
  have hcp : Nat.Coprime (2^a) 5 := (by decide : Nat.Coprime 2 5).pow_left a
  apply cover hn (pracMul (twoPrac a) (by decide : 0 < 5) (by rw [sigma]; omega))
    ((Nat.modEq_and_modEq_iff_modEq_mul hcp).mp ⟨hcw,hc5⟩) hk
  rw [Nat.Coprime.sum_divisors_mul hcp,sigma,show (∑ d ∈ Nat.divisors 5,d) = 6 by decide]
  have h : 11*2^a ≤ (2*2^a-1)*6+1 := by omega
  nlinarith

private theorem below {k v n : ℕ} (h : k < 4*v) (hl : 32*v^2 ≤ n) : H k < n := by
  unfold H
  nlinarith [hex_add k,Nat.mul_self_lt_mul_self h]

private theorem gap {k r v n : ℕ} (hu : n ≤ H (k+r*v))
    (hr : 2*r*(2*k+r*v) ≤ 55*v) : n-H k ≤ 55*v^2 := by
  unfold H at *
  apply Nat.sub_le_iff_le_add.mpr
  nlinarith only [hu,hex_add (k+r*v),hex_add k,Nat.mul_le_mul_right v hr,
    Nat.zero_le (r*v)]

private theorem other (x v n : ℕ) (hv : ¬ 5 ∣ v)
    (hd : 8*n+1 ≡ v^2 [MOD 5]) :
    Hit x v n 4 ∨ (Hit x v n 3 ∧ Hit x v n 6) ∨ (Hit x v n 2 ∧ Hit x v n 5) ∨
    (Hit x v n 3 ∧ Hit x v n 5 ∧ 4*x ≡ v+1 [MOD 5]) := by
  have table : ∀ a b c : Fin 5, ¬ 5 ∣ b.val →
      8*c.val+1 ≡ b.val^2 [MOD 5] →
      let f := fun i : ℕ => c.val ≡ H (a.val+(5-i%5)*b.val) [MOD 5]
      f 4 ∨ (f 3 ∧ f 6) ∨ (f 2 ∧ f 5) ∨
      (f 3 ∧ f 5 ∧ 4*a.val ≡ b.val+1 [MOD 5]) := by decide +kernel
  have hx := Nat.mod_modEq x 5
  have hy := Nat.mod_modEq v 5
  have hz := Nat.mod_modEq n 5
  have h := table (Fin.ofNat 5 x) (Fin.ofNat 5 v) (Fin.ofNat 5 n)
    (by change ¬ 5 ∣ v%5; omega)
    ((((hz.mul_left 8).add_right 1).trans hd).trans (hy.pow 2).symm)
  have imp (i : ℕ) (e : n%5 ≡ H (x%5+(5-i%5)*(v%5)) [MOD 5]) : Hit x v n i :=
    hz.symm.trans (e.trans (hex_congr (hx.add (hy.mul_left _))))
  rcases h with h | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b,c⟩
  · exact .inl (imp 4 h)
  · exact .inr (.inl ⟨imp 3 a,imp 6 b⟩)
  · exact .inr (.inr (.inl ⟨imp 2 a,imp 5 b⟩))
  · exact .inr (.inr (.inr ⟨imp 3 a,imp 5 b,
      ((hx.mul_left 4).symm.trans c).trans (hy.add_right 1)⟩))

theorem dyadic {n a : ℕ} (ha : 5 ≤ 2^a)
    (hl : 32*(2^a)^2 ≤ n) (hu : n < 128*(2^a)^2)
    (hd : 8*n+1 ≡ 4*(2^a)^2 [MOD 5] ∨ 8*n+1 ≡ (2^a)^2 [MOD 5]) (hn : n ∈ S) :
    let v := 2^a
    8*n+1 ≡ v^2 [MOD 5] ∧ ∃ x : ℕ, 6*v < x ∧ x < 8*v ∧ 4*x ≡ v+1 [MOD 5] ∧
      n ≡ H x [MOD 40*v] ∧ n ≤ H x ∧ H (x-3*v) + 55*v^2 < n := by
  let v := 2^a
  have hv : 5 ≤ v := ha
  change 32*v^2 ≤ n at hl
  change n < 128*v^2 at hu
  obtain ⟨x,hx,hc⟩ := iterate_lift n 1 ⟨0,by decide,Nat.modEq_one⟩ (3+a)
  rw [mul_one,pow_add] at hx hc
  change x < 8*v at hx
  change n ≡ H x [MOD 8*v] at hc
  have hb : n ≤ H x := by
    by_contra! h
    apply cover hn (twoPrac (3+a)) (by rw [pow_add]; exact hc) h
    rw [sigma,pow_add]
    change n-H x ≤ 8*v*(2*(8*v)-1+1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*(8*v))]
    nlinarith [Nat.sub_le n (H x)]
  have xl : 4*v ≤ x := le_of_not_gt fun h => (below h hl).not_ge hb
  have even (i : ℕ) (hit : Hit x v n i) (hi : 2 ∣ i) (hle : i*v ≤ x)
      (hk : H (x-i*v) < n) : False := by
    apply shifted hn hc hit (show 2*v = 2^(1+a) by rw [pow_add]; rfl)
      (by omega) (Nat.mul_dvd_mul_right (by decide : 2 ∣ 8) v)
      (Nat.mul_dvd_mul_right hi v) hle hk
    nlinarith [Nat.sub_le n (H (x-i*v))]
  have short (i : ℕ) (hit : Hit x v n i) (hle : i*v ≤ x)
      (hk : H (x-i*v) < n) (hgap : n-H (x-i*v) ≤ 55*v^2) : False :=
    shifted hn hc hit (show v = 2^a from rfl) hv (dvd_mul_left _ _) (dvd_mul_left _ _) hle hk hgap
  have hv5 : ¬ 5 ∣ v := by
    intro h
    exact (by decide : ¬ 5 ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h)
  rcases hd with hd | hd
  · exfalso
    rcases choices x v n hv5 hd with h4 | ⟨h2,h6⟩ | ⟨h1,h5,h6⟩ | ⟨h2,h3,h7⟩
    · exact even 4 h4 (by decide) xl (below (by omega) hl)
    · by_cases h : x < 6*v
      · exact even 2 h2 (by decide) (by omega) (below (by omega) hl)
      exact even 6 h6 (by decide) (by omega) (below (by omega) hl)
    · by_cases h : x < 6*v
      · by_cases hsmall : H (x-1*v) < n
        · apply short 1 h1 (by omega) hsmall
          exact gap (r := 1) (by rwa [Nat.sub_add_cancel (by omega : 1*v ≤ x)]) (by omega)
        have hbig : 5*v ≤ x := by
          by_contra! e
          exact hsmall (below (by omega) hl)
        apply short 5 h5 hbig (below (by omega) hl)
        apply gap (r := 4) _ (by omega)
        rw [show x-5*v+4*v = x-1*v by omega]
        omega
      exact even 6 h6 (by decide) (by omega) (below (by omega) hl)
    · by_cases hsmall : H (x-2*v) < n
      · exact even 2 h2 (by decide) (by omega) hsmall
      by_cases hmid : H (x-3*v) < n
      · apply short 3 h3 (by omega) hmid
        apply gap (r := 1) _ (by omega)
        rw [show x-3*v+1*v = x-2*v by omega]
        omega
      have hbig : 7*v ≤ x := by
        by_contra! e
        exact hmid (below (by omega) hl)
      apply short 7 h7 hbig (below (by omega) hl)
      apply gap (r := 4) _ (by omega)
      rw [show x-7*v+4*v = x-3*v by omega]
      omega
  rcases other x v n hv5 hd with h4 | ⟨h3,h6⟩ | ⟨h2,h5⟩ | ⟨h3,h5,he⟩
  · exact (even 4 h4 (by decide) xl (below (by omega) hl)).elim
  · exfalso
    by_cases h : x < 6*v
    · apply short 3 h3 (by omega) (below (by omega) hl)
      exact gap (r := 3) (by rwa [Nat.sub_add_cancel (by omega : 3*v ≤ x)]) (by omega)
    exact even 6 h6 (by decide) (by omega) (below (by omega) hl)
  · exfalso
    by_cases h : H (x-2*v) < n
    · exact even 2 h2 (by decide) (by omega) h
    have hbig : 6*v ≤ x := by
      by_contra! e
      exact h (below (by omega) hl)
    apply short 5 h5 (by omega) (below (by omega) hl)
    apply gap (r := 3) _ (by omega)
    rw [show x-5*v+3*v = x-2*v by omega]
    omega
  have hm : H (x-3*v) < n := by
    by_contra! h
    have hbig : 7*v ≤ x := by
      by_contra! e
      exact h.not_gt (below (by omega) hl)
    apply short 5 h5 (by omega) (below (by omega) hl)
    apply gap (r := 2) _ (by omega)
    rw [show x-5*v+2*v = x-3*v by omega]
    omega
  have hbig : 6*v < x := by
    by_contra! h
    apply short 3 h3 (by omega) hm
    exact gap (r := 3) (by rwa [Nat.sub_add_cancel (by omega : 3*v ≤ x)]) (by omega)
  have h5x : n ≡ H x [MOD 5] := by
    apply h5.trans
    exact hex_congr ((Nat.modEq_iff_dvd' (show x ≤ x+(5-5%5)*v by omega)).mpr
      (by simp)).symm
  have hcop : Nat.Coprime (8*v) 5 :=
    ((by decide : Nat.Coprime 8 5).mul_left ((Nat.prime_five.coprime_iff_not_dvd.mpr hv5).symm))
  refine ⟨hd,x,hbig,hx,he,?_,hb,?_⟩
  · rw [show 40*v = 8*v*5 by ring]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hc,h5x⟩
  · by_contra! h
    exact short 3 h3 (by omega) hm ((Nat.sub_le_iff_le_add).mpr (by simpa [add_comm] using h))

private theorem composite {v q : ℕ} (a : ℕ) (hv : v = 2^a) (hv5 : 5 ≤ v)
    (hl : 2 ≤ q) (hu : q ≤ 16*v) (h : ¬ q.Prime) : IsPractical (v*5*q) := by
  obtain ⟨b,c,hb,hc,e⟩ := (Nat.not_prime_iff_exists_mul_eq hl).mp h
  have b2 : 2 ≤ b := by nlinarith
  have c2 : 2 ≤ c := by nlinarith
  have h1 : IsPractical (v*5) := by
    subst v
    exact pracMul (twoPrac a) (by decide) (by rw [sigma]; omega)
  have bound : 11*v ≤ (∑ d ∈ (v*5).divisors,d)+1 := by
    subst v
    have cp : Nat.Coprime (2^a) 5 := (by decide : Nat.Coprime 2 5).pow_left a
    rw [Nat.Coprime.sum_divisors_mul cp,sigma,show (∑ d ∈ Nat.divisors 5,d) = 6 by decide]
    omega
  have h2 := pracMul h1 (show 0 < b by omega) (by nlinarith)
  have low : v*5*b ≤ ∑ d ∈ (v*5*b).divisors,d :=
    Finset.single_le_sum (f := id) (by simp) (Nat.mem_divisors_self _ h2.1.ne')
  rw [← e,← mul_assoc]
  exact pracMul h2 (by omega) (by nlinarith)

private theorem forced {n a x : ℕ} (hn : n ∈ S) (hv : 5 ≤ 2^a)
    (hx : 6*2^a < x) (hx' : x < 8*2^a) (he : 4*x ≡ 2^a+1 [MOD 5])
    (hc : n ≡ H x [MOD 40*2^a]) (hb : n ≤ H x)
    (hgap : H (x-3*2^a)+55*(2^a)^2 < n) :
    ∃ q : ℕ, q.Prime ∧ 11*2^a < q ∧ q ≤ 16*2^a ∧ n = H (x-3*2^a) + 2^a*5*q := by
  let v := 2^a
  let k := x-3*v
  have e : x = k+3*v := by unfold k v; omega
  have eq : H x = H k + 3*v*(4*k+6*v-1) := by
    have eq1 : 4*k+6*v-1+1 = 4*k+6*v := by unfold v; omega
    unfold H
    nlinarith only [hex_add x,hex_add k,congrArg (fun y : ℕ => y*y) e,e,
      congrArg (fun y : ℕ => 3*v*y) eq1]
  change 4*x ≡ v+1 [MOD 5] at he
  have h5 : 5 ∣ 4*k+6*v-1 := by
    unfold Nat.ModEq at he
    omega
  have hh : H k ≡ H x [MOD v*5] := by
    rw [eq]
    apply (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
    rw [Nat.add_sub_cancel_left]
    exact mul_dvd_mul (dvd_mul_left _ _) h5
  have hd : v*5 ∣ 40*2^a := ⟨8,by unfold v; ring⟩
  change H k+55*v^2 < n at hgap
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' (show H k ≤ n by omega)).mp
    (hh.trans (hc.of_dvd hd).symm)
  have en : n = H k + v*5*q := by omega
  have big : 11*v < q := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left (v*5) h]
  have small : q ≤ 16*v := by
    by_contra! h
    change x < 8*v at hx'
    have hm : 4*k+6*v-1 ≤ 26*v := by omega
    nlinarith [Nat.mul_le_mul_left (3*v) hm,Nat.mul_le_mul_left (v*5) h]
  refine ⟨q,?_,big,small,en⟩
  by_contra h
  exact hn.2 ⟨v*5*q,k,composite a rfl hv (by change 11*2^a < q at big; omega) small h,
    en.trans (Nat.add_comm _ _)⟩

private theorem band (n : ℕ) (h : 32 ≤ n) :
    ∃ a : ℕ, 32*(2^a)^2 ≤ n ∧ n < 128*(2^a)^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n < 128
    · exact ⟨0,by simpa,by simpa⟩
    obtain ⟨a,hl,hu⟩ := ih (n/4) (by omega) (by omega)
    exact ⟨a+1,by rw [pow_succ (2:ℕ) a,mul_pow]; omega,by rw [pow_succ (2:ℕ) a,mul_pow]; omega⟩

def H1 : Prop := ∀ n ∈ S, (¬ ∃ r : ℕ, 8*n+1 ≡ r^2 [MOD 9]) →
    Squarefree (8*n+1) → n%5 ≠ 0 → n%5 ≠ 1 → n ≤ 1332329

def H2 : Prop := ∀ n ∈ S, (¬ ∃ r : ℕ, 8*n+1 ≡ r^2 [MOD 9]) →
    Squarefree (8*n+1) → ∀ a x q : ℕ,
    let v := 2^a
    5 ≤ v → 32*v^2 ≤ n → n < 128*v^2 → 8*n+1 ≡ v^2 [MOD 5] →
    6*v < x → x < 8*v → 4*x ≡ v+1 [MOD 5] →
    n ≡ x*(2*x-1) [MOD 40*v] → n ≤ x*(2*x-1) →
    q.Prime → 11*v < q → q ≤ 16*v →
    n = (x-3*v)*(2*(x-3*v)-1)+v*5*q → n ≤ 1332329

theorem main : H1 → H2 → OMA.R_oeis_a373443_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hn h9 hs
  by_cases h : n%5 ≠ 0 ∧ n%5 ≠ 1
  · exact h1 n hn h9 hs h.1 h.2
  by_contra! hlarge
  obtain ⟨a,hl,hu⟩ := band n (by omega)
  have hv : 5 ≤ 2^a := by
    by_contra! hsmall
    nlinarith [Nat.mul_self_lt_mul_self hsmall]
  have h5 : ¬ 5 ∣ 2^a := fun hdiv =>
    (by decide : ¬ 5 ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow hdiv)
  have hm : 8*n+1 ≡ 4*(2^a)^2 [MOD 5] ∨ 8*n+1 ≡ (2^a)^2 [MOD 5] := by
    have hm := (Nat.mod_modEq (2^a) 5).pow 2
    have ht : (2^a%5)^2%5 = 1 ∨ (2^a%5)^2%5 = 4 := by
      have ha : 2^a%5 = 1 ∨ 2^a%5 = 2 ∨ 2^a%5 = 3 ∨ 2^a%5 = 4 := by omega
      rcases ha with e|e|e|e <;> rw [e] <;> decide
    unfold Nat.ModEq at *
    omega
  obtain ⟨hd,x,hx,hx',he,hc,hb,hg⟩ := dyadic hv hl hu hm hn
  obtain ⟨q,hq,hlq,huq,en⟩ := forced hn hv hx hx' he hc hb hg
  exact hlarge.not_ge (h2 n hn h9 hs a x q hv hl hu hd hx hx' he hc hb hq hlq huq en)

end OMA.R_oeis_a373443_R1_H2_R1_H1_R1_H1_R1
