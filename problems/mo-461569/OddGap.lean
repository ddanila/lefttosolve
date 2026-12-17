import Mathlib

/-!
# A quadratic exponent gap for the positive branch of MO 461569

The statement in the first child of #296082 allows any odd m ≥ 3 and b > 2m.
We prove b ≥ 6m², b ≥ 3223 and m ≥ 21. The remaining large exponents are open.

DigitLift proves the bound for a root of t(t+1) = u + 10^b/4 divisible by 10.
DecimalGap uses the order of ten modulo primes to select that root.
-/
namespace DigitLift
open PowerSeries

private def C : PowerSeries ℤ := PowerSeries.mk (fun n => (catalan n : ℤ))

private theorem fixC : C * C * X + 1 = C := by
  ext n
  cases n with
  | zero => simp [C]
  | succ n =>
    rw [map_add, coeff_one, if_neg n.succ_ne_zero, add_zero, coeff_succ_mul_X, coeff_mul]
    simp [C,catalan_succ']

/-- Truncate the formal solution u C(−u) after the term of degree k. -/
private noncomputable def S (u : ℤ) (k : ℕ) := u * ((trunc k C).eval (-u))

private theorem approx (u : ℤ) (k : ℕ) : u^(k+1) ∣ S u k * (S u k + 1) - u := by
  let p := trunc k C
  have ht : trunc k ((p : PowerSeries ℤ) * (p : PowerSeries ℤ) * X + 1 - (p : PowerSeries ℤ)) = 0 := by
    rw [map_sub,map_add,← trunc_trunc_mul ((p : PowerSeries ℤ) * (p : PowerSeries ℤ)), show
      trunc k ((p : PowerSeries ℤ) * (p : PowerSeries ℤ)) = trunc k (C*C) from trunc_trunc_mul_trunc C C,
      trunc_trunc_mul,←map_add,fixC]
    simp [p]
  have hd : Polynomial.X^k ∣ p*p*Polynomial.X + 1 - p := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro i hi
    have h := congrArg (fun q : Polynomial ℤ => q.coeff i) ht
    rw [coeff_trunc,if_pos hi,Polynomial.coeff_zero] at h
    rw [← Polynomial.coeff_coe]
    simpa using h
  obtain ⟨q,hq⟩ := hd
  have hh := congrArg (Polynomial.eval (-u)) hq
  simp only [Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.eval_pow,show (-u)^k=(-1)^k*u^k by rw [←mul_pow,neg_one_mul]] at hh
  refine ⟨-((-1)^k * q.eval (-u)),?_⟩
  change u*p.eval (-u)*(u*p.eval (-u)+1)-u = _
  linear_combination -u * hh

private theorem step (u : ℤ) (k : ℕ) :
    S u (k+1) = S u k + u * catalan k * (-u)^k := by
  unfold S
  rw [trunc_succ,Polynomial.eval_add,Polynomial.eval_monomial]
  simp only [C,coeff_mk]
  ring

private theorem bound {u : ℤ} (hu : 1 ≤ u) (k : ℕ) :
    |S u k| ≤ 4^k*u^k := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    rw [step]
    apply (abs_add_le _ _).trans
    have hc : (catalan k : ℤ) ≤ 4^k := by
      exact_mod_cast (show catalan k ≤ 4^k by
        rw [catalan_eq_centralBinom_div]
        exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow k))
    rw [abs_mul,abs_pow,abs_neg,abs_mul,abs_of_nonneg (by omega : 0 ≤ u),
      abs_of_nonneg (by positivity : 0 ≤ (catalan k : ℤ)),pow_succ,pow_succ]
    have h := mul_le_mul_of_nonneg_right hc (show 0 ≤ u*u^k by positivity)
    linarith only [ih,h,abs_nonneg (S u k),mul_le_mul_of_nonneg_right hu (show 0 ≤ (4:ℤ)^k*u^k by positivity)]

private theorem neg {u : ℤ} (hu : 1 ≤ u) {k : ℕ} (he : Even k)
    (hk : 4^k ≤ u) : S u k ≤ 0 := by
  cases k with
  | zero => simp [S]
  | succ k =>
    have ho : Odd k := by obtain ⟨j,hj⟩ := he; exact ⟨j-1,by omega⟩
    have hc : (1:ℤ) ≤ catalan k := by
      exact_mod_cast (show 1 ≤ catalan k by
        have h := succ_mul_catalan_eq_centralBinom k
        by_contra! h0
        rw [show catalan k = 0 by omega,mul_zero] at h
        have := Nat.centralBinom_pos k
        omega)
    rw [step,ho.neg_pow]
    rw [pow_succ] at hk
    have h : (4:ℤ)^k ≤ u * catalan k := by nlinarith
    linarith only [(le_abs_self (S u k)).trans (bound hu k),
      mul_le_mul_of_nonneg_right h (show 0 ≤ u^k by positivity)]

private theorem lift {u t : ℤ} (ht : 10 ∣ t) (hu : 10 ∣ u)
    {m k : ℕ} (hm : u ∣ 10^m)
    (h : u^(k+1) ∣ t*(t+1)-u) : u^(k+1) ∣ t-S u k := by
  have hs : 10 ∣ S u k := dvd_mul_of_dvd_left hu _
  have co : IsCoprime (10:ℤ) (t+S u k+1) := by
    obtain ⟨a,ha⟩ := dvd_add ht hs
    exact ⟨-a,1,by rw [ha];ring⟩
  apply ((co.pow_left.of_isCoprime_of_dvd_left hm).pow_left).dvd_of_dvd_mul_right
  convert dvd_sub h (approx u k) using 1
  ring

private theorem exclude {t u : ℤ} {m k : ℕ} (ht : 10 ∣ t) (hu : 10 ∣ u)
    (hp : 0 < t) (hm : u ∣ 10^m) (he : Even k) (hk : 4*4^k ≤ u)
    (hs : 2*t ≤ u^(k+1)) (h : u^(k+1) ∣ t*(t+1)-u) : False := by
  have hu1 : 1 ≤ u := by have := pow_pos (show (0:ℤ) < 4 by decide) k; omega
  have hn := neg hu1 he (by omega)
  have hlo := Int.le_of_dvd (show 0 < t-S u k by omega) (lift ht hu hm h)
  have hhi := mul_le_mul_of_nonneg_right hk (show 0 ≤ u^k by positivity)
  have ha := bound hu1 k
  rw [abs_of_nonpos hn] at ha
  rw [pow_succ] at hlo hs
  linarith

private theorem scale {a : ℤ} (ha : 100000 ≤ a) (l : ℕ) (hl : 3 ≤ l) :
    2*16^l*a^2 ≤ a^l := by
  induction l,hl using Nat.le_induction with
  | base => nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg a)]
  | succ l hl ih =>
    rw [pow_succ 16 l,pow_succ a l]
    linarith only [mul_le_mul_of_nonneg_left (show 16 ≤ a by omega)
      (show 0 ≤ a^l by positivity),ih]

private theorem ratio (m k : ℕ) (hk : k+3 ≤ 3*m) : 16*4*4^k ≤ (10:ℤ)^(m*2) := by
  calc
    _ = (4:ℤ)^(k+3) := by rw [pow_add];ring
    _ ≤ 4^(3*m) := pow_le_pow_right₀ (by decide) hk
    _ ≤ 10^(m*2) := by
      rw [mul_comm m 2,pow_mul,pow_mul]
      exact pow_le_pow_left₀ (by decide) (by decide) _

/-- One even truncation rules out a full interval of leading exponents. -/
private theorem block {m b k : ℕ} {u t : ℤ} (hm : 5 ≤ m)
    (hu : 16*u = 10^(m*2)) (ht : 10 ∣ t) (hp : 0 < t)
    (eq : 4*(t*(t+1)-u) = 10^b)
    (he : Even k) (hk : k+3 ≤ 3*m) (hl : 2 ≤ k)
    (lo : m*2*(k+1) ≤ b) (hi : b < m*2*(k+3)) : False := by
  have ha : (100000:ℤ) ≤ 10^m := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 10) hm
  have h10 : (10:ℤ) ∣ u := by
    have := dvd_trans (by decide : (160:ℤ) ∣ 10^5)
      (pow_dvd_pow (10:ℤ) (show 5 ≤ m*2 by omega))
    omega
  have hr := ratio m k hk
  have hu0 : 0 < u := by have := pow_pos (show (0:ℤ) < 10 by decide) (m*2); omega
  apply exclude ht h10 hp (show u ∣ 10^(m*2) by rw [←hu];exact dvd_mul_left _ _) he (by omega)
  · have hs := scale ha (k+1) (by omega)
    have hpow : 2*(10:ℤ)^(m*(k+3)) ≤ u^(k+1) := by
      apply le_of_mul_le_mul_left _ (show (0:ℤ) < 16^(k+1) by positivity)
      rw [←mul_pow,hu,pow_mul _ m 2, ← pow_mul _ 2 (k+1), pow_mul _ m (k+3)]
      have h := mul_le_mul_of_nonneg_right hs (show 0 ≤ ((10:ℤ)^m)^(k+1) by positivity)
      rw [show k+3=k+1+2 by omega, pow_add _ (k+1) 2, mul_comm 2 (k+1),pow_mul _ (k+1) 2]
      linarith
    have hupper := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 10) hi.le
    rw [show m*2*(k+3)=m*(k+3)*2 by ring,pow_mul] at hupper
    have hlo := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 10)
      (show m*2 ≤ b by nlinarith)
    have hh : t ≤ 10^(m*(k+3)) := by by_contra! h; have := mul_self_lt_mul_self (show (0:ℤ) ≤ 10^(m*(k+3)) by positivity) h; nlinarith only [this,hlo,hu,hupper,hp,eq]
    omega
  · have := pow_dvd_pow (10:ℤ) lo
    rw [pow_mul _ (m*2),←hu,mul_pow] at this
    obtain ⟨z,hz⟩ := this
    refine ⟨4*16^k*z,?_⟩
    rw [pow_succ 16] at hz
    linarith only [eq,hz]

/-- Below 6m, the first two congruences already force t = u. -/
private theorem small {m b : ℕ} {u t : ℤ} (hm : 5 ≤ m)
    (hu : 16*u = 10^(m*2)) (ht : 10 ∣ t) (hp : 0 < t)
    (eq : 4*(t*(t+1)-u) = 10^b)
    (lo : m*2 < b) (hi : b < m*6) : False := by
  have ha : (100000:ℤ) ≤ 10^m := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 10) hm
  have h10 : (10:ℤ) ∣ u := by
    have := dvd_trans (by decide : (160:ℤ) ∣ 10^5)
      (pow_dvd_pow (10:ℤ) (show 5 ≤ m*2 by omega))
    omega
  have hu0 : 1 ≤ u := by have := pow_pos (show (0:ℤ) < 10 by decide) (m*2); omega
  have hmul : u ∣ (10:ℤ)^(m*2) := by rw [←hu];exact dvd_mul_left _ _
  have he : t=u := by
    by_cases h : b < m*4
    · have hdiv : 10*u ∣ t*(t+1)-u := by
        obtain ⟨z,hz⟩ := pow_dvd_pow (10:ℤ) (show m*2+1 ≤ b by omega)
        rw [pow_succ,← hu] at hz
        exact ⟨4*z,by linarith only [eq,hz]⟩
      have hd : u ∣ t := by
        have hh := lift ht h10 hmul (k:=0) (by rw [pow_one];exact dvd_trans (dvd_mul_left _ _) hdiv)
        simpa [S] using hh
      have hx : 10*u ∣ t-u := by
        rw [show t-u=t*(t+1)-u-t*t by ring]
        exact dvd_sub hdiv (mul_dvd_mul ht hd)
      have hy := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 10) h.le
      rw [show m*4=m*2*2 by ring,pow_mul,←hu] at hy
      have ht' : t < 10*u := by
        by_contra! hge
        nlinarith [mul_self_le_mul_self (show 0 ≤ 10*u by omega) hge]
      rcases lt_trichotomy t u with hlt | htu | hgt
      · have := Int.le_of_dvd (show 0 < -(t-u) by omega) (dvd_neg.mpr hx); omega
      · exact htu
      · have := Int.le_of_dvd (show 0 < t-u by omega) hx; omega
    · have hdiv : u^2 ∣ t*(t+1)-u := by
        obtain ⟨z,hz⟩ := pow_dvd_pow (10:ℤ) (show m*2*2 ≤ b by omega)
        rw [pow_mul,←hu] at hz
        exact ⟨64*z, by linarith only [eq,hz]⟩
      have hx := lift ht h10 hmul (k:=1) hdiv
      change u^2 ∣ t-S u 1 at hx
      rw [show S u 1 = u by rw [step u 0];simp [S]] at hx
      have hy := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 10) hi.le
      rw [show m*6=m*3*2 by ring,pow_mul] at hy
      have hlo := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 10) lo.le
      have htt : t ≤ 10^(m*3) := by
        by_contra! hg
        have := mul_self_lt_mul_self (show (0:ℤ) ≤ 10^(m*3) by positivity) hg
        nlinarith only [this,hlo,hu,hy,hp,eq]
      have hbig : 10^(m*3) < u^2 := by
        have hsq := congrArg (· ^ 2) hu
        rw [pow_mul] at hsq ⊢
        nlinarith only [hsq,mul_lt_mul_of_pos_right (show (256:ℤ) < 10^m by omega)
          (show (0:ℤ) < (10^m)^3 by positivity)]
      rcases lt_trichotomy t u with hlt | htu | hgt
      · have := Int.le_of_dvd (show 0 < -(t-u) by omega) (dvd_neg.mpr hx); nlinarith
      · exact htu
      · have := Int.le_of_dvd (show 0 < t-u by omega) hx; omega
  subst t
  have h64 : 64*(10:ℤ)^b = 10^(m*4) := by
    rw [show m*4=m*2*2 by ring,pow_mul,←hu]
    linarith
  have hpos : (0:ℤ) < 10^b := by positivity
  by_cases h : m*4 ≤ b+1
  · have := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 10) h
    rw [pow_succ] at this
    omega
  have := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 10) (show b+2 ≤ m*4 by omega)
  rw [pow_add] at this
  linarith

private theorem growth {m b : ℕ} {u t : ℤ} (hm : 5 ≤ m)
    (hu : 16*u = 10^(m*2)) (ht : 10 ∣ t) (hp : 0 < t)
    (eq : 4*(t*(t+1)-u) = 10^b)
    (ho : m%2=1) (lo : m*2 < b) : m*2*(3*m) ≤ b := by
  by_contra! h
  by_cases hh : b < m*6
  · exact small hm hu ht hp eq lo hh
  let j := (b-m*2)/(m*4)
  have lj : j*(m*4) ≤ b-m*2 := Nat.div_mul_le_self _ _
  have uj : b-m*2 < (j+1)*(m*4) := Nat.lt_mul_div_succ _ (by omega) |>.trans_eq (mul_comm _ _)
  have j1 : 1 ≤ j := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro hj
    rw [hj] at uj
    omega
  have j2 : j+j+3 ≤ 3*m := by
    by_contra! hj
    have hg : 3*m ≤ j+j+1 := by omega
    nlinarith [Nat.sub_add_cancel lo.le, Nat.mul_le_mul_right (m*2) hg]
  apply block hm hu ht hp eq (show Even (j+j) from ⟨j,rfl⟩) (by omega) (by omega)
  · nlinarith [Nat.sub_add_cancel lo.le]
  · nlinarith [Nat.sub_add_cancel lo.le]
end DigitLift
open scoped NumberTheorySymbols
namespace DecimalGap

private def ev : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | n+1, a, b =>
    if b = 1 then 1
    else if a = 0 then 0
    else if a%2 = 0 then
      if b%8 = 3 ∨ b%8 = 5 then -ev n (a/2) b else ev n (a/2) b
    else if a%4 = 3 ∧ b%4 = 3 then -ev n (b%a) a else ev n (b%a) a

private theorem ev_ok (n a b : ℕ) (hb : b%2 = 1) (nz : ev n a b ≠ 0) :
    ev n a b = J(a | b) := by
  induction n generalizing a b with
  | zero => exact (nz rfl).elim
  | succ n ih =>
    rw [ev] at nz ⊢
    split_ifs at nz ⊢ with h1 h0 h2 h8 h4
    · simp [h1]
    · contradiction
    · rw [← jacobiSym.even_odd (by omega : (a:ℤ)%2 = 0) hb, if_pos h8,
        ih _ _ hb (by simpa using nz), Int.natCast_ediv, Nat.cast_ofNat]
    · rw [← jacobiSym.even_odd (by omega : (a:ℤ)%2 = 0) hb, if_neg h8,
        ih _ _ hb nz, Int.natCast_ediv, Nat.cast_ofNat]
    · rw [← jacobiSym.quadratic_reciprocity_if (by omega : a%2=1) hb, if_pos h4,
        ih _ _ (by omega) (by simpa using nz), Int.natCast_mod, ← jacobiSym.mod_left]
    · rw [← jacobiSym.quadratic_reciprocity_if (by omega : a%2=1) hb, if_neg h4,
        ih _ _ (by omega) nz, Int.natCast_mod, ← jacobiSym.mod_left]
private def hit (p b : ℕ) := ev 64 (p%b) b == -1

private lemma hit_ok {p b : ℕ} (h : hit p b = true) (hb : b%2=1) :
    J(p | b) = -1 := by
  have he : ev 64 (p%b) b = -1 := beq_iff_eq.mp h
  rw [← show J(↑(p%b) | b) = J(p | b) by rw [Int.natCast_mod, ← jacobiSym.mod_left],
      ← ev_ok 64 _ _ hb (by omega), he]
private def avoid (ps : List ℕ) (a b : ℕ) : Bool :=
  ps.any fun p => hit (10^a+4*10^b+4) p

private theorem avoid_false {x a b L : ℕ} (e : x^2 = 10^a+4*10^b+4)
    {ps : List ℕ} (hs : ∀ p ∈ ps, p%2 = 1 ∧ 10^L%p = 1%p) :
    avoid ps (a%L) (b%L) = false := by
  by_contra h
  have h : avoid ps (a%L) (b%L) = true := by cases he : avoid ps (a%L) (b%L) <;> simp_all
  obtain ⟨p,hp,ht⟩ := List.any_eq_true.mp h
  obtain ⟨ho,hh⟩ := hs p hp
  have per (n : ℕ) : 10^n ≡ 10^(n%L) [MOD p] := by
    have H : 10^L ≡ 1 [MOD p] := hh
    have t := (H.pow (n/L)).mul_left (10^(n%L))
    rwa [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at t
  have t := ((per a).add ((per b).mul_left 4)).add (Nat.ModEq.refl 4)
  rw [← e] at t
  have j := hit_ok ht ho
  have j' : J(↑(x^2 : ℕ) | p) = -1 := by
    rw [← j]; apply jacobiSym.mod_left'
    unfold Nat.ModEq at t
    rw [← Int.natCast_mod, ← Int.natCast_mod, t]
  rw [Nat.cast_pow, jacobiSym.pow_left] at j'
  nlinarith [sq_nonneg J(↑x | p)]

private def ps := [11,17,73,101,137,353,449,641,1409]

private theorem table : ∀ i j : Fin 32, avoid ps i.val j.val = false →
    i.val%2=0 ∧ (j.val%2=1 → i.val%16=2*j.val%16) := by decide +kernel

private theorem residue {x a b : ℕ} (e : x^2 = 10^a+4*10^b+4) :
    a%2=0 ∧ (b%2=1 → a%16=2*b%16) := by
  have t := table ⟨_,Nat.mod_lt a (by decide)⟩ ⟨_,Nat.mod_lt b (by decide)⟩
    (avoid_false e (by decide +kernel))
  simp only at t
  omega

private lemma primeOrder {p y k : ℕ} (hp : Nat.Prime p) (hy : 2 ∣ y) (hd : p ∣ y^(2^k)+1) :
    p ≡ 1 [MOD 2^(k+1)] := by
  have : Fact p.Prime := ⟨hp⟩
  have ho : p ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ y^(2^k) := dvd_pow hy (by positivity)
    omega
  have hy4 : (y : ZMod p)^(2^k) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at this
    exact this
  have ne : (-1:ZMod p) ≠ 1 := by
    intro he
    have h : ((2:ℕ):ZMod p) = 0 := by
      rw [show (2:ℕ)=1+1 by decide,Nat.cast_add,Nat.cast_one,← he]
      have h := congrArg (fun z : ZMod p => z + 1) he
      simp only [neg_add_cancel] at h
      rw [he]; exact h.symm
    exact ho ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have hz : (y : ZMod p) ≠ 0 := by
    intro h; rw [h,zero_pow (by positivity : 2^k ≠ 0)] at hy4
    exact (by simp : (0 : ZMod p) ≠ -1) hy4
  have h8 : (y:ZMod p)^(2^(k+1)) = 1 := by rw [pow_succ 2 k,pow_mul,hy4,neg_one_sq]
  have ord : orderOf (y:ZMod p) = 2^(k+1) :=
    orderOf_eq_prime_pow (p:=2) (n:=k) (by change (y:ZMod p)^(2^k) ≠ 1; rwa [hy4]) h8
  have hdiv := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hz)
  rw [ord] at hdiv
  exact ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr hdiv).symm

private theorem allOrder {y k : ℕ} (hy : 2 ∣ y) (d : ℕ) (hd : d ∣ y^(2^k)+1) : d ≡ 1 [MOD 2^(k+1)] := by
  induction d using Nat.recOnMul with
  | zero => simp at hd
  | one => exact Nat.ModEq.refl _
  | prime p hp => exact primeOrder hp hy hd
  | mul a b ha hb =>
    simpa using (ha ((dvd_mul_right a b).trans hd)).mul (hb ((dvd_mul_left b a).trans hd))

private theorem all16 {y : ℕ} (hy : 2 ∣ y) (d : ℕ) (hd : d ∣ y^8+1) : d%16=1 :=
  allOrder (k:=3) hy d hd

/-- Euler's criterion keeps the next bit of the divisor, including for
composite divisors, by multiplicativity of the Jacobi symbol. -/
private theorem signedOrder {y k : ℕ} (hy : 2 ∣ y) (d : ℕ) (hd : d ∣ y^(2^k)+1) :
    ∃ a : ℕ, d = 1 + 2^(k+1)*a ∧ jacobiSym y d = (-1:ℤ)^a := by
  induction d using Nat.recOnMul with
  | zero => simp at hd
  | one => exact ⟨0, by simp⟩
  | prime p hp =>
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' hp.one_lt.le).mp (primeOrder hp hy hd).symm
    rw [pow_succ'] at ha
    have pe : p = 1 + 2 * 2^k * a := by rw [← ha]; have := hp.one_lt; omega
    have po : p ≠ 2 := by rw [mul_assoc] at pe; omega
    refine ⟨a, by rw [pow_succ']; exact pe, ?_⟩
    have ht : (y : ZMod p)^(2^k) = -1 := by
      apply eq_neg_of_add_eq_zero_left
      simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have hn : (y : ZMod p) ≠ 0 := by
      intro h
      rw [h, zero_pow (by positivity : 2^k ≠ 0)] at ht
      simp at ht
    have hn' : ((y:ℤ) : ZMod p) ≠ 0 := by simpa
    have eq := legendreSym.eq_pow p (y:ℤ)
    rw [show p/2 = 2^k*a by rw [mul_assoc] at pe; omega, Int.cast_natCast, pow_mul, ht] at eq
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    have ne : (-1:ZMod p) ≠ 1 := by
      intro he
      have hh : ((2:ℕ) : ZMod p) = 0 := by
        rw [show (2:ℕ) = 1+1 by decide,Nat.cast_add,Nat.cast_one,← he]
        exact (congrArg (fun z : ZMod p => z + -1) he).trans (add_neg_cancel _)
      exact po ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
        ((ZMod.natCast_eq_zero_iff _ _).mp hh))
    have hh := legendreSym.sq_one p hn'
    have hh' : ((-1:ℤ)^a)^2 = 1 := by rw [←pow_mul,mul_comm,pow_mul]; simp
    have eq2 : (legendreSym p (y:ℤ) : ZMod p) = (((-1:ℤ)^a : ℤ) : ZMod p) := by simpa using eq
    rcases sq_eq_one_iff.mp hh with h|h <;> rcases sq_eq_one_iff.mp hh' with h'|h' <;>
      simp_all only [Int.cast_one, Int.cast_neg, Ne.symm ne]
  | mul u v hu hv =>
    have nz := Nat.pos_of_dvd_of_pos hd (by positivity)
    obtain ⟨a,ha,sa⟩ := hu ((dvd_mul_right u v).trans hd)
    obtain ⟨b,hb,sb⟩ := hv ((dvd_mul_left v u).trans hd)
    refine ⟨a+b+2^(k+1)*a*b, by rw [ha,hb]; ring, ?_⟩
    rw [jacobiSym.mul_right' _ (by aesop) (by aesop), sa, sb, pow_add, pow_add,
      pow_succ', mul_assoc, mul_assoc, pow_mul, pow_mul, pow_mul, neg_one_sq, one_pow, one_pow, one_pow, mul_one]

private theorem tenSymbol {s : ℕ} (h8 : s%8=1) (h5 : s%5=1) : jacobiSym 10 s = 1 := by
  have odd : s%2=1 := by omega
  rw [← jacobiSym.even_odd (by decide : (10:ℤ)%2=0) odd, if_neg (by omega)]
  change jacobiSym ((5:ℕ):ℤ) s = 1
  rw [← jacobiSym.quadratic_reciprocity_if (by decide : 5%2=1) odd, if_neg (by omega)]
  rw [jacobiSym.mod_left, ← Int.natCast_mod, h5]
  simp

private theorem phase {s w m b : ℕ} (hm : 7 ≤ m) (hb : m < b) (hw : 2 ∣ w)
    (prod : s*w = 2^(m-2)*(10^(b-m)+1))
    (lin : 5^m*w+1 = s + 2*(2^(m-2)*5^m)) : ¬2^(m-3) ∣ b-m := by
  rintro ⟨i,hi⟩
  have iy : 2 ∣ 10^i := dvd_pow (by decide) (by intro h; rw [h,mul_zero] at hi; omega)
  rw [hi,mul_comm _ i,pow_mul] at prod
  have so : s%2 = 1 := by
    have := dvd_mul_of_dvd_right hw (5^m)
    omega
  have cop : Nat.Coprime s (2^(m-2)) :=
    ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ s)).symm.pow_right _
  have sd := cop.dvd_of_dvd_mul_left (prod ▸ dvd_mul_right s w)
  have s8 : s%8=1 := by
    have d := allOrder (k:=m-3) iy s sd
    exact d.of_dvd (show 8 ∣ 2^(m-3+1) from pow_dvd_pow 2 (by omega : 3 ≤ m-3+1))
  have s5 : s%5=1 := by
    have div : 5 ∣ 5^m := dvd_pow_self _ (by omega)
    have a := dvd_mul_of_dvd_left div w
    have c := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right div (2^(m-2))) 2
    omega
  obtain ⟨a,ha,sa⟩ := signedOrder (k:=m-3) iy s sd
  rw [Nat.cast_pow, Nat.cast_ofNat, jacobiSym.pow_left, tenSymbol s8 s5, one_pow] at sa
  obtain ⟨t,ht⟩ := (neg_one_pow_eq_one_iff_even (by decide : (-1:ℤ) ≠ 1)).mp sa.symm
  have ss : s ≡ 1 [MOD 2^(m-2+1)] := by
    rw [ha, ht, show m-3+1=m-2 by omega]
    symm
    apply (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
    rw [Nat.add_sub_cancel_left, pow_succ]
    exact ⟨t, by ring⟩
  have linmod : 5^m*w+1 ≡ 1 [MOD 2^(m-2+1)] := by
    rw [lin]
    have zero : 2*(2^(m-2)*5^m) ≡ 0 [MOD 2^(m-2+1)] :=
      Nat.modEq_zero_iff_dvd.mpr (by rw [pow_succ',←mul_assoc]; exact dvd_mul_right _ _)
    simpa using ss.add zero
  have wd : 2^(m-2+1) ∣ w := by
    apply ((by decide : Nat.Coprime 2 5).pow_left (m-2+1) |>.pow_right m).dvd_of_dvd_mul_left
    exact Nat.modEq_zero_iff_dvd.mp (linmod.add_right_cancel' 1)
  have dv := dvd_mul_of_dvd_right wd s
  rw [prod,pow_succ] at dv
  have := Nat.dvd_of_mul_dvd_mul_left (show 0 < (2:ℕ)^(m-2) by positivity) dv
  have := dvd_pow iy (show 2^(m-3) ≠ 0 by positivity)
  omega

private theorem split16 {y n s w : ℕ} (hy : 2 ∣ y) (e : s*w = 2^n*(y^8+1))
    (ho : s%2 = 1) : s%16=1 ∧ w%16=2^n%16 := by
  have hc : Nat.Coprime s (2^n) :=
    ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ s)).symm.pow_right n
  have hw : 2^n ∣ w := hc.symm.dvd_of_dvd_mul_left (e.symm ▸ dvd_mul_right _ _)
  have hs : s ∣ y^8+1 := hc.dvd_of_dvd_mul_left (e ▸ dvd_mul_right _ _)
  obtain ⟨z,rfl⟩ := hw
  have hz : z ∣ y^8+1 := by
    rw [mul_left_comm] at e
    exact ⟨s,by rw [mul_comm]; exact (Nat.eq_of_mul_eq_mul_left (by positivity) e).symm⟩
  exact ⟨all16 hy s hs,by rw [Nat.mul_mod,all16 hy z hz,mul_one,Nat.mod_mod]⟩

private theorem parity {y m z w : ℕ} (hy : 2 ∣ y) (hm : 3 ≤ m) (ho : m%2=1)
    (e : z*w = 2^(m-2)*(y^8+1))
    (h : 5^m*w+1 = z + 2*(2^(m-2)*5^m)) : 5 ≤ m ∧ 2 ∣ w := by
  by_cases hm3 : m=3
  · subst m
    norm_num at h
    have hh : z%2=1 ∨ w%2=1 := by omega
    have he := congrArg (· % 16) h
    rw [Nat.mul_mod 125, Nat.add_mod z] at he
    rcases hh with hh|hh
    · have hp := split16 hy e hh
      rw [hp.1,hp.2] at he
      norm_num at he
    · rw [mul_comm] at e
      have hp := split16 hy e hh
      rw [hp.1,hp.2] at he
      norm_num at he
  have hm5 : 5 ≤ m := by omega
  refine ⟨hm5,?_⟩
  by_contra hw
  rw [mul_comm] at e
  have hp := split16 hy e (by omega)
  have hz : 8 ∣ 2^(m-2) := pow_dvd_pow 2 (show 3 ≤ m-2 by omega)
  have h5 : 5^m%8=5 := by
    conv_lhs => arg 1; arg 2; rw [← Nat.mod_add_div m 2]
    rw [ho,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (5^2)]
    norm_num
  have hd := dvd_mul_of_dvd_left hz (5^m)
  have he := congrArg (· % 8) h
  rw [Nat.add_mod (5^m*w),Nat.mul_mod (5^m),h5] at he
  omega

/-- Restrict the original odd exponent equation, without an upper bound on m. -/
theorem cutoffPhase {x m b : ℕ} (hx : 375501 < x)
    (hm : 3 ≤ m) (ho : m%2=1) (hb : m*2 < b) (hd : 4 ∣ b-m)
    (h5 : 5^(m*2) ∣ x-2) (e : x^2 = 10^(m*2)+4*10^b+4) :
    7 ≤ m ∧ 8 ∣ b-m ∧ m*2*(3*m) ≤ b ∧ ¬2^(m-3) ∣ b-m := by
  have hd8 : 8 ∣ b-m := by
    have := (residue e).2 (by omega)
    omega
  have hq : 5^m ∣ x-2 := (pow_dvd_pow 5 (show m ≤ m*2 by omega)).trans h5
  have hm4 : 4 ∣ 10^m := dvd_trans (by decide : 4 ∣ (10:ℕ)^3) (pow_dvd_pow _ hm)
  have hx4 : 4 ∣ x+2 := by
    have he := congrArg (· % 8) e
    have ha : 8 ∣ 10^(m*2) := dvd_trans (by decide : 8 ∣ (10:ℕ)^3) (pow_dvd_pow _ (by omega))
    have hc : 8 ∣ 4*10^b := dvd_mul_of_dvd_right
      (dvd_trans (by decide : 8 ∣ (10:ℕ)^3) (pow_dvd_pow _ (by omega))) _
    rw [Nat.pow_mod x] at he
    have t : x%8 < 8 := Nat.mod_lt _ (by decide)
    generalize ux : x%8 = u at he t
    interval_cases u <;> norm_num at he <;> omega
  have hl : 10^m < x := by
    rw [pow_mul] at e
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hW : 4*5^m ∣ x+10^m-2 := by
    rw [Nat.sub_add_comm (show 2 ≤ x by omega)]
    exact ((by decide : Nat.Coprime 4 5).pow_right m).mul_dvd_of_dvd_of_dvd
      (by omega) (dvd_add hq (pow_dvd_pow_of_dvd (by decide : 5 ∣ (10:ℕ)) m))
  obtain ⟨w,hw⟩ := hW
  obtain ⟨s,hs⟩ := (by omega : 4 ∣ x+2-10^m)
  obtain ⟨j,hj⟩ := hd8
  have y2 : 2 ∣ 10^j := dvd_pow (by decide) (by omega)
  have ht : 10^m = 4*(2^(m-2)*5^m) := by
    rw [← mul_assoc,show 4*(2:ℕ)^(m-2) = 2^m by
      rw [show (4:ℕ)=2^2 by decide, ← pow_add,show 2+(m-2)=m by omega], ← mul_pow]
    rfl
  have hs' : x+2 = 10^m+4*s := by omega
  have hw' : x+10^m = 2+4*5^m*w := by omega
  have prod : s*w = 2^(m-2)*((10^j)^8+1) := by
    have hprod : (4*s)*(4*5^m*w) = 4*10^m*((10^j)^8+1) := by
      have hb1 : (10:ℕ)^b=10^m*(10^j)^8 := by rw [←pow_mul,←pow_add,show m+j*8=b by omega]
      rw [pow_mul,hb1] at e
      zify at e hs' hw' ⊢
      linear_combination e - (4*5^m*(w:ℤ))*hs' - ((x:ℤ)+2-10^m)*hw'
    rw [ht] at hprod
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 16*(5:ℕ)^m by positivity)
    convert hprod using 1 <;> ring
  obtain ⟨hm5,hw2⟩ := parity y2 hm ho prod (by nlinarith only [hs',hw',ht])
  have hm7 : 7 ≤ m := by
    by_contra! h
    have hm' : m=5 := by omega
    have hh : 5^m*w+1 = s + 2*(2^(m-2)*5^m) := by nlinarith only [hs',hw',ht]
    rw [hm'] at hh prod
    norm_num at hh
    have hh1 : s%2=1 := by omega
    have hh2 := split16 y2 prod hh1
    have hh3 := congrArg (· % 16) hh
    rw [Nat.mul_mod 3125, Nat.add_mod s,hh2.1,hh2.2] at hh3
    norm_num at hh3
  have hm8 : 8 ∣ 10^m := dvd_trans (by decide : 8 ∣ (10:ℕ)^3) (pow_dvd_pow _ hm)
  have hw8 : 8 ∣ 4*5^m*w := by
    obtain ⟨i,hi⟩ := hw2
    exact ⟨5^m*i,by rw [hi];ring⟩
  have h40 : 40 ∣ x-2 := by
    have := (pow_dvd_pow 5 (show 1 ≤ m by omega)).trans hq
    norm_num at this
    omega
  obtain ⟨t,htt⟩ := h40
  have hxt : x = 2+40*t := by omega
  obtain ⟨u,hu⟩ := dvd_trans (by decide : 16 ∣ (10:ℕ)^4)
    (pow_dvd_pow 10 (show 4 ≤ m*2 by omega))
  have ph := phase (s:=s) hm7 (show m < b by omega) hw2
    (by rw [hj,mul_comm 8,pow_mul]; exact prod) (by nlinarith only [hs',hw',ht])
  refine ⟨hm7,⟨j,hj⟩,?_,ph⟩
  apply DigitLift.growth (u:=u) (t:=10*(t:ℤ)) hm5 (by exact_mod_cast hu.symm)
    (dvd_mul_right _ _) (by omega) _ ho hb
  zify at e hu hxt
  rw [hxt,hu] at e
  linarith only [e]

theorem cutoff {x m b : ℕ} (hx : 375501 < x)
    (hm : 3 ≤ m) (ho : m%2=1) (hb : m*2 < b) (hd : 4 ∣ b-m)
    (h5 : 5^(m*2) ∣ x-2) (e : x^2 = 10^(m*2)+4*10^b+4) :
    7 ≤ m ∧ 8 ∣ b-m ∧ m*2*(3*m) ≤ b := by
  obtain ⟨h,i,j,_⟩ := cutoffPhase hx hm ho hb hd h5 e
  exact ⟨h,i,j⟩

private theorem comparePower {a b x : ℕ} (h : a*2 ≤ b) (hx : 10^b < x^2) : 10^a < x := by
  by_contra! hle
  have hh := Nat.pow_le_pow_left hle 2
  rw [←pow_mul] at hh
  exact (not_lt_of_ge (hh.trans (Nat.pow_le_pow_right (by decide) h))) hx

theorem lower_bound {x m b : ℕ} (hx : 375501 < x)
    (hm : 3 ≤ m) (ho : m%2=1) (hb : m*2 < b) (hd : 4 ∣ b-m)
    (h5 : 5^(m*2) ∣ x-2) (e : x^2 = 10^(m*2)+4*10^b+4) :
    6*m^2 ≤ b ∧ 295 ≤ b ∧ 10^147 < x := by
  obtain ⟨hm7,hd8,hg⟩ := cutoff hx hm ho hb hd h5 e
  have hb' : 6*m^2 ≤ b := by linarith
  have h295 : 295 ≤ b := by
    by_cases h : m=7
    · subst m; norm_num at hb'; omega
    have := Nat.pow_le_pow_left (show 8 ≤ m by omega) 2
    omega
  refine ⟨hb',h295,comparePower (b:=b) (by omega) ?_⟩
  rw [e]
  linarith only [Nat.zero_le (10^(m*2)), Nat.zero_le (10^b)]


/-- Test only residues that disagree in the next bit. -/
private theorem liftBit {x a b : ℕ} (e : x^2 = 10^a+4*10^b+4)
    (ps : List ℕ) (L r step count : ℕ)
    (per : ∀ p ∈ ps, p%2 = 1 ∧ 10^L%p = 1%p)
    (tab : ∀ i : Fin count, avoid ps (a%L) (r+step*i.val) = true)
    (bound : b%L/step < count) (bad : r+step*(b%L/step) = b%L) : False := by
  have hit := tab ⟨_,bound⟩
  change avoid ps (a%L) (r+step*(b%L/step)) = true at hit
  rw [bad, avoid_false e per] at hit
  exact Bool.false_ne_true hit

private theorem lift7 {x b : ℕ} (e : x^2 = 10^14+4*10^b+4)
    (h8 : b%8 = 7) : b%32 = 7 := by
  have h16 : b%16 = 7 := by
    by_contra bad
    exact liftBit e [1409] 32 15 16 2
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h32 : b%32 = 7 := by
    by_contra bad
    exact liftBit e [97, 577, 19] 576 23 32 18
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  exact h32

private theorem lift9 {x b : ℕ} (e : x^2 = 10^18+4*10^b+4)
    (h8 : b%8 = 1) : b%128 = 9 := by
  have h16 : b%16 = 9 := by
    by_contra bad
    exact liftBit e [353, 449] 32 1 16 2
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h32 : b%32 = 9 := by
    by_contra bad
    exact liftBit e [769] 192 25 32 6
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h64 : b%64 = 9 := by
    by_contra bad
    exact liftBit e [12289, 3457] 384 41 64 6
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h128 : b%128 = 9 := by
    by_contra bad
    exact liftBit e [15361] 256 73 128 2
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  exact h128

private theorem lift11 {x b : ℕ} (e : x^2 = 10^22+4*10^b+4)
    (h8 : b%8 = 3) : b%512 = 11 := by
  have h16 : b%16 = 11 := by
    by_contra bad
    exact liftBit e [1409] 32 3 16 2
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h32 : b%32 = 11 := by
    by_contra bad
    exact liftBit e [769, 37] 192 27 32 6
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h64 : b%64 = 11 := by
    by_contra bad
    exact liftBit e [12289, 19, 1153] 1152 43 64 18
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h128 : b%128 = 11 := by
    by_contra bad
    exact liftBit e [41, 257, 3541, 10753, 40961] 2560 75 128 20
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h256 : b%256 = 11 := by
    by_contra bad
    exact liftBit e [39937, 10753] 3072 139 256 12
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h512 : b%512 = 11 := by
    by_contra bad
    exact liftBit e [37, 39937] 3072 267 512 6
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  exact h512

set_option maxHeartbeats 1600000 in
private theorem lift13 {x b : ℕ} (e : x^2 = 10^26+4*10^b+4)
    (h8 : b%8 = 5) : b%2048 = 13 := by
  have h16 : b%16 = 13 := by
    by_contra bad
    exact liftBit e [1409] 32 5 16 2
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h32 : b%32 = 13 := by
    by_contra bad
    exact liftBit e [19841] 64 29 32 2
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h64 : b%64 = 13 := by
    by_contra bad
    exact liftBit e [15361, 257] 256 45 64 4
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h128 : b%128 = 13 := by
    by_contra bad
    exact liftBit e [193, 10753, 39937, 64513] 3072 77 128 24
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h256 : b%256 = 13 := by
    by_contra bad
    exact liftBit e [7841, 32257, 113, 29] 3584 141 256 14
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h512 : b%512 = 13 := by
    by_contra bad
    exact liftBit e [64513] 3072 269 512 6
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h1024 : b%1024 = 13 := by
    by_contra bad
    exact liftBit e [577, 7, 61441, 184321] 18432 525 1024 18
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h2048 : b%2048 = 13 := by
    by_contra bad
    exact liftBit e [193, 7841, 32257, 86017] 86016 1037 2048 42
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  exact h2048

theorem stronger {x m b : ℕ} (hx : 375501 < x)
    (hm : 3 ≤ m) (ho : m%2=1) (hb : m*2 < b) (hd : 4 ∣ b-m)
    (h5 : 5^(m*2) ∣ x-2) (e : x^2 = 10^(m*2)+4*10^b+4) :
    15 ≤ m ∧ 1351 ≤ b ∧ 10^675 < x := by
  obtain ⟨hm7,hd8,hg,ph⟩ := cutoffPhase hx hm ho hb hd h5 e
  have hm15 : 15 ≤ m := by
    by_contra! h
    rcases (by omega : m=7 ∨ m=9 ∨ m=11 ∨ m=13) with rfl|rfl|rfl|rfl
    · have := lift7 e (by omega)
      norm_num at ph
      omega
    · have := lift9 e (by omega)
      norm_num at ph
      omega
    · have := lift11 e (by omega)
      norm_num at ph
      omega
    · have := lift13 e (by omega)
      norm_num at ph
      omega
  have h1351 : 1351 ≤ b := by
    have := Nat.pow_le_pow_left hm15 2
    have : 1350 ≤ b := by nlinarith
    omega
  refine ⟨hm15,h1351,comparePower (b:=b) (by omega) ?_⟩
  rw [e]
  linarith only [Nat.zero_le (10^(m*2)), Nat.zero_le (10^b)]

#print axioms cutoffPhase
#print axioms stronger
/-- Lift a pair of residues to all possible pairs at a multiple of the period. -/
private theorem nextPeriod {x a b L : ℕ} (e : x^2 = 10^a+4*10^b+4)
    {prev : List (ℕ × ℕ)} (mem : (a%L,b%L) ∈ prev)
    (n : ℕ) (ps : List ℕ) (out : List (ℕ × ℕ))
    (hl : 0 < L) (hn : 0 < n)
    (per : ∀ p ∈ ps, p%2 = 1 ∧ 10^(L*n)%p = 1%p)
    (table : ∀ r ∈ prev, ∀ i j : Fin n,
      avoid ps (r.1+L*i.val) (r.2+L*j.val) = false →
        (r.1+L*i.val,r.2+L*j.val) ∈ out) :
    (a%(L*n),b%(L*n)) ∈ out := by
  have lift (z : ℕ) : ∃ i : Fin n, z%(L*n) = z%L+L*i.val := by
    have h := Nat.mod_lt z (Nat.mul_pos hl hn)
    refine ⟨⟨z%(L*n)/L, (Nat.div_lt_iff_lt_mul hl).mpr (by rwa [mul_comm n])⟩, ?_⟩
    simpa only [Nat.mod_mod_of_dvd z (dvd_mul_right L n)] using
      (Nat.mod_add_div (z%(L*n)) L).symm
  obtain ⟨i,hi⟩ := lift a
  obtain ⟨j,hj⟩ := lift b
  have ok := avoid_false e per
  rw [hi,hj] at ok ⊢
  exact table _ mem i j ok


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem phase8 {x m b : ℕ} (e : x^2 = 10^(m*2)+4*10^b+4)
    (odd : m%2=1) (hm : m < b) (hd : 8 ∣ b-m) : 16 ∣ b-m := by
  by_contra bad
  have seed : ∀ j : Fin 16, avoid [1409, 641, 353] ((2*(2*j.val+1)+16)%32) (2*j.val+1) = false →
      (((2*(2*j.val+1)+16)%32),2*j.val+1) ∈ ([(6, 27)] : List (ℕ × ℕ)) :=
    by decide +kernel
  have r0 : ((m*2)%32, b%32) ∈ ([(6, 27)] : List (ℕ × ℕ)) := by
    have ok := avoid_false (L:=32) (ps:=[1409, 641, 353]) e (by decide +kernel)
    have h : b%32 = 2*(b%32/2)+1 := by omega
    have h' : (m*2)%32 = (2*(b%32)+16)%32 := by omega
    rw [h',h] at ok ⊢
    exact seed ⟨b%32/2, by omega⟩ ok
  have r1 := nextPeriod e r0 3 [37, 97, 206209] []
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil r1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem phase16 {x m b : ℕ} (e : x^2 = 10^(m*2)+4*10^b+4)
    (odd : m%2=1) (hm : m < b) (hd : 16 ∣ b-m) : 32 ∣ b-m := by
  by_contra bad
  have seed : ∀ j : Fin 32, avoid [19841] ((2*(2*j.val+1)+32)%64) (2*j.val+1) = false →
      (((2*(2*j.val+1)+32)%64),2*j.val+1) ∈ ([(6, 51), (10, 21), (14, 23), (18, 25), (18, 57), (22, 27), (30, 31), (34, 33), (42, 5), (42, 37), (46, 7), (46, 39), (50, 9), (50, 41), (54, 11), (62, 15)] : List (ℕ × ℕ)) :=
    by decide +kernel
  have r0 : ((m*2)%64, b%64) ∈ ([(6, 51), (10, 21), (14, 23), (18, 25), (18, 57), (22, 27), (30, 31), (34, 33), (42, 5), (42, 37), (46, 7), (46, 39), (50, 9), (50, 41), (54, 11), (62, 15)] : List (ℕ × ℕ)) := by
    have ok := avoid_false (L:=64) (ps:=[19841]) e (by decide +kernel)
    have h : b%64 = 2*(b%64/2)+1 := by omega
    have h' : (m*2)%64 = (2*(b%64)+32)%64 := by omega
    rw [h',h] at ok ⊢
    exact seed ⟨b%64/2, by omega⟩ ok
  have r1 := nextPeriod e r0 3 [37, 193, 769, 97] [(10, 149), (14, 151), (30, 159), (46, 167), (54, 75), (62, 79), (94, 95), (110, 7), (114, 105), (118, 11), (134, 115), (146, 121), (150, 27), (162, 33), (170, 37), (190, 143)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have r2 := nextPeriod e r1 2 [12289, 3457] [(14, 151), (30, 351), (54, 75), (94, 95), (94, 287), (114, 297), (118, 11), (146, 313), (170, 37), (190, 335), (222, 351), (246, 267), (310, 203), (382, 143), (382, 335)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have r3 := nextPeriod e r2 3 [23041, 1153, 577, 98641, 19] [(766, 527), (766, 1103), (990, 351)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have r4 := nextPeriod e r3 5 [264961, 3541, 7681, 61] [(1918, 4559), (4446, 1503), (5374, 3407)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have r5 := nextPeriod e r4 2 [434689, 453377] [(4446, 7263)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have r6 := nextPeriod e r5 7 [4481, 45613, 13441, 29] []
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil r6

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem phase32 {x m b : ℕ} (e : x^2 = 10^(m*2)+4*10^b+4)
    (odd : m%2=1) (hm : m < b) (hd : 32 ∣ b-m) : 64 ∣ b-m := by
  by_contra bad
  have seed : ∀ j : Fin 64, avoid [] ((2*(2*j.val+1)+64)%128) (2*j.val+1) = false →
      (((2*(2*j.val+1)+64)%128),2*j.val+1) ∈ ([(2, 33), (2, 97), (6, 35), (6, 99), (10, 37), (10, 101), (14, 39), (14, 103), (18, 41), (18, 105), (22, 43), (22, 107), (26, 45), (26, 109), (30, 47), (30, 111), (34, 49), (34, 113), (38, 51), (38, 115), (42, 53), (42, 117), (46, 55), (46, 119), (50, 57), (50, 121), (54, 59), (54, 123), (58, 61), (58, 125), (62, 63), (62, 127), (66, 1), (66, 65), (70, 3), (70, 67), (74, 5), (74, 69), (78, 7), (78, 71), (82, 9), (82, 73), (86, 11), (86, 75), (90, 13), (90, 77), (94, 15), (94, 79), (98, 17), (98, 81), (102, 19), (102, 83), (106, 21), (106, 85), (110, 23), (110, 87), (114, 25), (114, 89), (118, 27), (118, 91), (122, 29), (122, 93), (126, 31), (126, 95)] : List (ℕ × ℕ)) :=
    by decide +kernel
  have r0 : ((m*2)%128, b%128) ∈ ([(2, 33), (2, 97), (6, 35), (6, 99), (10, 37), (10, 101), (14, 39), (14, 103), (18, 41), (18, 105), (22, 43), (22, 107), (26, 45), (26, 109), (30, 47), (30, 111), (34, 49), (34, 113), (38, 51), (38, 115), (42, 53), (42, 117), (46, 55), (46, 119), (50, 57), (50, 121), (54, 59), (54, 123), (58, 61), (58, 125), (62, 63), (62, 127), (66, 1), (66, 65), (70, 3), (70, 67), (74, 5), (74, 69), (78, 7), (78, 71), (82, 9), (82, 73), (86, 11), (86, 75), (90, 13), (90, 77), (94, 15), (94, 79), (98, 17), (98, 81), (102, 19), (102, 83), (106, 21), (106, 85), (110, 23), (110, 87), (114, 25), (114, 89), (118, 27), (118, 91), (122, 29), (122, 93), (126, 31), (126, 95)] : List (ℕ × ℕ)) := by
    have ok := avoid_false (L:=128) (ps:=[]) e (by decide +kernel)
    have h : b%128 = 2*(b%128/2)+1 := by omega
    have h' : (m*2)%128 = (2*(b%128)+64)%128 := by omega
    rw [h',h] at ok ⊢
    exact seed ⟨b%128/2, by omega⟩ ok
  have r1 := nextPeriod e r0 3 [37, 12289, 3457, 769, 97] [(2, 97), (6, 99), (10, 101), (14, 103), (22, 107), (42, 309), (46, 119), (50, 121), (54, 315), (58, 317), (74, 133), (74, 325), (82, 329), (98, 145), (98, 337), (106, 341), (110, 343), (118, 347), (122, 157), (126, 159), (126, 351), (138, 165), (138, 357), (142, 359), (162, 177), (166, 371), (174, 375), (182, 187), (182, 379), (210, 201), (214, 203), (218, 13), (226, 17), (246, 219), (258, 33), (258, 225), (266, 37), (274, 233), (286, 47), (290, 241), (294, 51), (294, 243), (302, 55), (302, 247), (306, 57), (310, 251), (326, 3), (326, 195), (334, 263), (338, 73), (338, 265), (342, 75), (358, 275), (362, 85), (370, 89)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have r2 := nextPeriod e r1 2 [15361, 434689, 257, 453377] [(302, 439), (306, 57), (326, 195), (338, 457), (434, 505), (642, 417), (690, 57), (710, 195), (710, 579), (742, 659)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have r3 := nextPeriod e r2 3 [23041, 577, 1153, 13249, 3169] [(1202, 2041), (1510, 2195), (1838, 1207), (1874, 1225), (2178, 1953)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have r4 := nextPeriod e r3 5 [264961, 241, 7681, 61, 181] [(1510, 2195), (4142, 3511), (6446, 10423)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have r5 := nextPeriod e r4 2 [40961, 138241, 10753] [(1510, 2195)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have r6 := nextPeriod e r5 7 [241921, 45613, 161281, 473089, 17921] []
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact List.not_mem_nil r6

theorem phase64 {x m b : ℕ} (e : x^2 = 10^(m*2)+4*10^b+4)
    (odd : m%2=1) (hm : m < b) (hb : b%2=1) : 64 ∣ b-m := by
  have h := (residue e).2 (by omega)
  exact phase32 e odd hm (phase16 e odd hm (phase8 e odd hm (by omega)))

#print axioms phase64

/- Each lift contradicts the improved upper bound at m = 15, 17 and 19. -/
set_option maxHeartbeats 600000 in
private theorem lift15 {x b : ℕ} (e : x^2 = 10^30+4*10^b+4)
    (h64 : b%64 = 15) : b%4096 = 15 := by
  have h128 : b%128 = 15 := by
    by_contra bad
    exact liftBit e [257, 15361] 256 79 128 2
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h256 : b%256 = 15 := by
    by_contra bad
    exact liftBit e [37, 10753, 39937] 3072 143 256 12
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h512 : b%512 = 15 := by
    by_contra bad
    exact liftBit e [37, 1514497, 18433] 6144 271 512 12
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h1024 : b%1024 = 15 := by
    by_contra bad
    exact liftBit e [37, 18433, 61441] 6144 527 1024 6
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h2048 : b%2048 = 15 := by
    by_contra bad
    exact liftBit e [1249, 648961, 319489] 53248 1039 2048 26
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h4096 : b%4096 = 15 := by
    by_contra bad
    exact liftBit e [29, 114689, 3612673] 57344 2063 4096 14
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  exact h4096

set_option maxHeartbeats 600000 in
private theorem lift17 {x b : ℕ} (e : x^2 = 10^34+4*10^b+4)
    (h64 : b%64 = 17) : b%16384 = 17 := by
  have h128 : b%128 = 17 := by
    by_contra bad
    exact liftBit e [15361] 256 81 128 2
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h256 : b%256 = 17 := by
    by_contra bad
    exact liftBit e [239, 10753, 32257] 3584 145 256 14
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h512 : b%512 = 17 := by
    by_contra bad
    exact liftBit e [39937, 64513] 3072 273 512 6
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h1024 : b%1024 = 17 := by
    by_contra bad
    exact liftBit e [239, 29, 9189377] 14336 529 1024 14
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h2048 : b%2048 = 17 := by
    by_contra bad
    exact liftBit e [239, 29, 281, 86017, 78876673] 86016 1041 2048 42
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h4096 : b%4096 = 17 := by
    by_contra bad
    exact liftBit e [40961, 163841, 1146881] 81920 2065 4096 20
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h8192 : b%8192 = 17 := by
    by_contra bad
    exact liftBit e [271, 40961, 1146881] 81920 4113 8192 10
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h16384 : b%16384 = 17 := by
    by_contra bad
    exact liftBit e [37, 5767169, 21626881] 196608 8209 16384 12
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  exact h16384

set_option maxHeartbeats 600000 in
private theorem lift19 {x b : ℕ} (e : x^2 = 10^38+4*10^b+4)
    (h64 : b%64 = 19) : b%65536 = 19 := by
  have h128 : b%128 = 19 := by
    by_contra bad
    exact liftBit e [15361, 10753] 512 83 128 4
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h256 : b%256 = 19 := by
    by_contra bad
    exact liftBit e [10753] 512 147 256 2
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h512 : b%512 = 19 := by
    by_contra bad
    exact liftBit e [37, 97, 64513, 1514497] 3072 275 512 6
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h1024 : b%1024 = 19 := by
    by_contra bad
    exact liftBit e [37, 97, 18433] 6144 531 1024 6
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h2048 : b%2048 = 19 := by
    by_contra bad
    exact liftBit e [1249, 319489, 75612161] 106496 1043 2048 52
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h4096 : b%4096 = 19 := by
    by_contra bad
    exact liftBit e [29, 32257, 114689] 57344 2067 4096 14
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h8192 : b%8192 = 19 := by
    by_contra bad
    exact liftBit e [1130497] 49152 4115 8192 6
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h16384 : b%16384 = 19 := by
    by_contra bad
    exact liftBit e [65537, 5767169, 1179649] 196608 8211 16384 12
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h32768 : b%32768 = 19 := by
    by_contra bad
    exact liftBit e [37, 97, 21626881] 196608 16403 32768 6
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h65536 : b%65536 = 19 := by
    by_contra bad
    exact liftBit e [8257537] 131072 32787 65536 2
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  exact h65536

set_option maxHeartbeats 600000 in
private theorem lift21 {x b : ℕ} (e : x^2 = 10^42+4*10^b+4)
    (h64 : b%64 = 21) : b%2048 = 21 := by
  have h128 : b%128 = 21 := by
    by_contra bad
    exact liftBit e [37, 434689] 768 85 128 6
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h256 : b%256 = 21 := by
    by_contra bad
    exact liftBit e [37, 39937, 64513, 1514497] 3072 149 256 12
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h512 : b%512 = 21 := by
    by_contra bad
    exact liftBit e [39937, 1514497] 3072 277 512 6
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h1024 : b%1024 = 21 := by
    by_contra bad
    exact liftBit e [37, 18433] 6144 533 1024 6
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  have h2048 : b%2048 = 21 := by
    by_contra bad
    exact liftBit e [859, 1249, 319489] 53248 1045 2048 26
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  exact h2048

theorem combined {x m b : ℕ} (hx : 375501 < x)
    (hm : 3 ≤ m) (ho : m%2=1) (hb : m*2 < b) (hd : 4 ∣ b-m)
    (h5 : 5^(m*2) ∣ x-2) (e : x^2 = 10^(m*2)+4*10^b+4) :
    21 ≤ m ∧ 64 ∣ b-m ∧ 3223 ≤ b ∧ 10^1611 < x := by
  have hm15 := (stronger hx hm ho hb hd h5 e).1
  have h64 := phase64 e ho (by omega) (by omega)
  obtain ⟨_,_,hg,ph⟩ := cutoffPhase hx hm ho hb hd h5 e
  have hm21 : 21 ≤ m := by
    by_contra! h
    rcases (by omega : m=15 ∨ m=17 ∨ m=19) with rfl|rfl|rfl
    · have := lift15 e (by omega)
      norm_num at ph
      omega
    · have := lift17 e (by omega)
      norm_num at ph
      omega
    · have := lift19 e (by omega)
      norm_num at ph
      omega
  have bound : 3223 ≤ b := by
    by_cases h : m=21
    · subst m
      have := lift21 e (by omega)
      norm_num at hg
      omega
    by_cases h23 : m=23
    · subst m
      norm_num at hg
      omega
    have := Nat.pow_le_pow_left (show 25 ≤ m by omega) 2
    nlinarith
  refine ⟨hm21,h64,bound,comparePower (b:=b) (by omega) ?_⟩
  rw [e]
  linarith only [Nat.zero_le (10^(m*2)), Nat.zero_le (10^b)]

#print axioms combined
end DecimalGap
