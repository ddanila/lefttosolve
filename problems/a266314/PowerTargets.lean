import Mathlib

/-!
For m = b^p with b odd, choose the prime s in x = 2s-b by Dirichlet's
theorem. The two odd factors of m+x^p are separately 1 modulo 4, and
the second factor avoids both s and any prescribed finite initial
segment of the primes. See desk note #798667 for the obstruction to
using an odd x without first removing powers of two from the base.
-/

namespace PowerTargets
open Finset

private lemma choosePrime (B : ℕ) (b : ℤ) :
    ∃ s : ℕ, B < s ∧ s.Prime ∧ (s:ℤ) ≡ 1 [ZMOD 4] ∧
      ∀ q : ℕ, q.Prime → q ≤ B → q ≠ 2 → ¬ (q:ℤ) ∣ b → (s:ℤ) ≡ b [ZMOD q] := by
  let S := (range (B+1)).filter fun q => q.Prime ∧ q ≠ 2 ∧ ¬ q ∣ b.natAbs
  let T := ∏ q ∈ S, q
  have cop : b.natAbs.Coprime T := by
    refine Nat.coprime_prod_right_iff.mpr fun q h => ?_
    obtain ⟨_,hq,_,nd⟩ := mem_filter.mp h
    exact (hq.coprime_iff_not_dvd.mpr nd).symm
  have odd : Odd T := by
    refine Nat.coprime_two_left.mp (Nat.coprime_prod_right_iff.mpr fun q h => ?_)
    obtain ⟨_,hq,ne,_⟩ := mem_filter.mp h
    exact Nat.coprime_two_left.mpr (hq.odd_of_ne_two ne)
  have pos : 0 < T := by obtain ⟨k,h⟩ := odd; omega
  let a := b + ((1-b)*T)*T
  have ha : a ≡ 1 [ZMOD 4] := by
    obtain ⟨k,h⟩ := odd
    rw [Int.modEq_iff_dvd]
    refine ⟨(b-1)*k*(k+1),?_⟩
    dsimp [a]
    rw [h]
    push_cast
    ring
  have ca : IsCoprime a (4:ℤ) := by
    obtain ⟨k,hk⟩ := ha.dvd
    exact ⟨1,k,by linarith⟩
  have cb : IsCoprime b (T:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using cop)
  have cm : IsCoprime a ((4*T:ℕ):ℤ) := by
    push_cast
    exact ca.mul_right (cb.add_mul_right_left _)
  obtain ⟨s,hs,pr,con⟩ := Nat.forall_exists_prime_gt_and_zmodEq B (by positivity) cm
  refine ⟨s,hs,pr,?_,?_⟩
  · apply Int.ModEq.trans _ ha
    exact con.of_dvd (by push_cast; exact dvd_mul_right _ _)
  intro q hq le ne nd
  have mem : q ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),hq,ne,mt Int.natCast_dvd.mpr nd⟩
  have dv : (q:ℤ) ∣ T := Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem id mem)
  apply (con.of_dvd (show (q:ℤ) ∣ ((4*T:ℕ):ℤ) by push_cast; exact dvd_mul_of_dvd_right dv _)).trans
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd,show a-b = (1-b)*T*T by dsimp [a]; ring]
  exact dvd_mul_of_dvd_right dv _

lemma oddPower {x : ℤ} {p : ℕ} (hx : Odd x) (hp : Odd p) :
    x^p ≡ x [ZMOD 8] := by
  obtain ⟨k,rfl⟩ := hp
  have sq : x^2 ≡ 1 [ZMOD 8] := by
    obtain ⟨a,rfl⟩ := hx
    have test : ∀ a : ZMod 8, (2*a+1)^2 = 1 := by decide
    apply (ZMod.intCast_eq_intCast_iff _ _ 8).mp
    simpa using test (a : ZMod 8)
  rw [pow_succ,pow_mul]
  simpa using (sq.pow k).mul_right x

private lemma not_dvd_factor {p s : ℕ} {b : ℤ} (pr : s.Prime)
    (lp : p < s) (lb : b.natAbs < s) (hp : 0 < p) (hb : b ≠ 0) :
    ¬ (s:ℤ) ∣ ∑ i ∈ range p, (2*(s:ℤ)-b)^i * (-b)^(p-1-i) := by
  have h : 2*(s:ℤ)-b ≡ -b [ZMOD s] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-2,by ring⟩
  have e : (∑ i ∈ range p, (2*(s:ℤ)-b)^i * (-b)^(p-1-i)) ≡
      ∑ _ ∈ range p, (-b)^(p-1) [ZMOD s] := by
    apply Int.ModEq.sum
    intro i hi
    have := mem_range.mp hi
    simpa only [← pow_add,show i+(p-1-i) = p-1 by omega] using
      (h.pow i).mul_right ((-b)^(p-1-i))
  rw [sum_const,card_range,nsmul_eq_mul] at e
  intro dv
  have prime : Prime (s:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  rcases prime.dvd_or_dvd (e.dvd_iff.mp dv) with d|d
  · exact (Nat.not_dvd_of_pos_of_lt hp lp) (Int.natCast_dvd_natCast.mp d)
  · have := Int.natCast_dvd.mp (prime.dvd_of_dvd_pow d)
    exact (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hb) lb) (by simpa using this)

theorem avoid (B p : ℕ) (b : ℤ) (hp : Odd p) (hb : Odd b) :
    ∃ (s : ℕ) (x g : ℤ), B < s ∧ s.Prime ∧ (s:ℤ) ≡ 1 [ZMOD 4] ∧
      0 < x ∧ 0 < g ∧ g ≡ 1 [ZMOD 4] ∧ b^p+x^p = 2*s*g ∧
      ¬ (s:ℤ) ∣ g ∧ ∀ q : ℕ, q.Prime → q ≤ B → ¬ (q:ℤ) ∣ g := by
  obtain ⟨s,hs,pr,one,avoid⟩ := choosePrime (B+p+b.natAbs+2) b
  let x := 2*(s:ℤ)-b
  let g := ∑ i ∈ range p, x^i * (-b)^(p-1-i)
  have he : b^p+x^p = 2*s*g := by
    have e := geom_sum₂_mul x (-b) p
    rw [hp.neg_pow, show x - -b = 2*s by dsimp [x]; ring] at e
    change g * _ = _ at e
    linarith
  have hpos : 0 < p := hp.pos
  have hx : 0 < x := by dsimp [x]; omega
  have hg : 0 < g := by
    have e : (-b)^p < x^p := hp.strictMono_pow (by dsimp [x]; omega)
    rw [hp.neg_pow] at e
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ 2*s by positivity) h
    linarith
  have mod4 : g ≡ 1 [ZMOD 4] := by
    have hxodd : Odd x := (even_two.mul_right (s:ℤ)).sub_odd hb
    have e := (oddPower hb hp).add (oddPower hxodd hp)
    rw [he,show b+x = 2*s by dsimp [x]; ring] at e
    have h2 : 2*(s:ℤ) ≡ 2 [ZMOD 8] := by
      obtain ⟨k,hk⟩ := one.dvd
      exact Int.modEq_iff_dvd.mpr ⟨k,by linarith⟩
    have w := (h2.mul_right g).symm.trans (e.trans h2)
    obtain ⟨k,hk⟩ := w.dvd
    exact Int.modEq_iff_dvd.mpr ⟨k,by linarith⟩
  refine ⟨s,x,g,by omega,pr,one,hx,hg,mod4,he,
    not_dvd_factor pr (by omega) (by omega) hpos (by obtain ⟨k,hk⟩ := hb; omega),?_⟩
  intro q hq lq d
  by_cases two : q = 2
  · subst q
    have := mod4.dvd
    push_cast at d
    omega
  have prime : Prime (q:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have nd : ¬ (q:ℤ) ∣ 2 := by
    intro h
    have : q ∣ 2 := by exact_mod_cast h
    exact two ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
  have sum : (q:ℤ) ∣ b^p+x^p := he.symm ▸ dvd_mul_of_dvd_right d _
  by_cases db : (q:ℤ) ∣ b
  · have dx := prime.dvd_of_dvd_pow ((dvd_add_right (dvd_pow db hpos.ne')).mp sum)
    have ds := (prime.dvd_or_dvd (show (q:ℤ) ∣ 2*s from
      (show x+b = 2*s by dsimp [x];ring) ▸ dvd_add dx db)).resolve_left nd
    exact (show q ≠ s by omega)
      ((Nat.prime_dvd_prime_iff_eq hq pr).mp (Int.natCast_dvd_natCast.mp ds))
  · have c := avoid q hq (by omega) two db
    have xb : x ≡ b [ZMOD q] := by
      simpa [x,two_mul,add_sub_cancel_right] using (c.mul_left 2).sub (Int.ModEq.refl b)
    have dq := ((Int.ModEq.refl (b^p)).add (xb.pow p)).dvd_iff.mp sum
    rw [← two_mul] at dq
    exact db (prime.dvd_of_dvd_pow ((prime.dvd_or_dvd dq).resolve_left nd))

private lemma splitBase (a : ℤ) (ha : a ≠ 0) :
    ∃ (k : ℕ) (b : ℤ), Odd b ∧ a = 2^k*b := by
  obtain ⟨k,c,hc,e⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr ha)
  have odd : Odd (c:ℤ) := by exact_mod_cast hc
  have eq : |a| = (2:ℤ)^k*c := by
    simpa using congrArg (fun t : ℕ => (t:ℤ)) e
  rcases le_total 0 a with pos|neg
  · exact ⟨k,c,odd,by simpa [abs_of_nonneg pos] using eq⟩
  · rw [abs_of_nonpos neg] at eq
    exact ⟨k,-(c:ℤ),odd.neg,by rw [mul_neg,← eq,neg_neg]⟩

/-- All nonzero perfect p-th power targets, including negative even bases.
The prime s occurs exactly once, certifying that the value is nonsquare. -/
theorem powerTargets (B p : ℕ) (a : ℤ) (hp : Odd p) (ha : a ≠ 0) :
    ∃ (x : ℤ) (k s : ℕ) (g : ℤ), 0 < x ∧ B < s ∧ s.Prime ∧ (s:ℤ) ≡ 1 [ZMOD 4] ∧
      0 < g ∧ g ≡ 1 [ZMOD 4] ∧ a^p+x^p = 2^(k*p+1)*s*g ∧
      ¬ IsSquare (a^p+x^p) ∧ ∀ q : ℕ, q.Prime → q ≤ B → ¬ (q:ℤ) ∣ g := by
  obtain ⟨k,b,odd,rfl⟩ := splitBase a ha
  obtain ⟨s,x,g,hs,pr,one,hx,hg,gm,e,nd,av⟩ := avoid (B+2) p b hp odd
  have eq : (2^k*b)^p+(2^k*x)^p = (2:ℤ)^(k*p+1)*s*g := by
    rw [mul_pow,mul_pow,← mul_add,e,pow_succ,pow_mul]
    ring
  refine ⟨2^k*x,k,s,g,by positivity,by omega,pr,one,hg,gm,eq,?_,
    fun q hq h => av q hq (by omega)⟩
  rw [eq,mul_right_comm]
  rintro ⟨t,ht⟩
  have ps : Prime (s:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have ds : (s:ℤ) ∣ t*t := ht ▸ dvd_mul_left _ _
  obtain ⟨u,eu⟩ := (ps.dvd_mul.mp ds).elim id id
  rw [eu] at ht
  have cancel : (2:ℤ)^(k*p+1)*g = s*(u*u) := by
    apply mul_right_cancel₀ ps.ne_zero
    rw [ht]
    ring
  have dt : (s:ℤ) ∣ (2:ℤ)^(k*p+1)*g := cancel.symm ▸ dvd_mul_right _ _
  have bad : (s:ℤ) ∣ 2 := ps.dvd_of_dvd_pow ((ps.dvd_mul.mp dt).resolve_right nd)
  exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < s)) (by exact_mod_cast bad)

/-- The factor left after setting x = 2t²-b. -/
def factor (p : ℕ) (b t : ℤ) : ℤ :=
  ∑ i ∈ range p, (2*t^2-b)^i * (-b)^(p-1-i)

theorem identity {p : ℕ} (hp : Odd p) (b t : ℤ) :
    b^p + (2*t^2-b)^p = 2*t^2 * factor p b t := by
  have e := geom_sum₂_mul (2*t^2-b) (-b) p
  rw [hp.neg_pow, show 2*t^2-b - -b = 2*t^2 by ring] at e
  change factor p b t * _ = _ at e
  linarith

theorem oneModFour {p : ℕ} {b t : ℤ} (hp : Odd p) (hb : Odd b) (ht : Odd t) :
    factor p b t ≡ 1 [ZMOD 4] := by
  have h := (oddPower hb hp).add (oddPower ((even_two.mul_right (t^2)).sub_odd hb) hp)
  rw [identity hp,add_sub_cancel] at h
  have sq : 2*t^2 ≡ 2 [ZMOD 8] := by
    obtain ⟨k,rfl⟩ := ht
    rw [Int.modEq_iff_dvd]
    exact ⟨-k*(k+1),by ring⟩
  obtain ⟨k,hk⟩ := ((sq.mul_right _).symm.trans (h.trans sq)).dvd
  exact Int.modEq_iff_dvd.mpr ⟨k,by linarith⟩

/-- No prime divides all values on the odd progression. -/
theorem admissible {p : ℕ} {b : ℤ} (pr : p.Prime) (hp : Odd p) (hb : Odd b)
    (q : ℕ) (hq : q.Prime) : ∃ u : ℕ, ¬ (q:ℤ) ∣ factor p b (2*u+1) := by
  by_cases two : q = 2
  · subst q
    refine ⟨0,?_⟩
    norm_num
    have := (oneModFour hp hb (by decide : Odd (1:ℤ))).dvd
    omega
  have prime : Prime (q:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have nd : ¬ (q:ℤ) ∣ 2 := by
    intro h
    have : q ∣ 2 := by exact_mod_cast h
    exact two ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
  by_cases d : (q:ℤ) ∣ factor p b 1
  · have de : (q:ℤ) ∣ b^p + (2-b)^p := by
      simpa only [one_pow,mul_one] using
        (show (q:ℤ) ∣ b^p + (2*1^2-b)^p by rw [identity hp]; exact dvd_mul_of_dvd_right d _)
    have db : ¬ (q:ℤ) ∣ b := by
      intro dv
      have dx := prime.dvd_of_dvd_pow ((dvd_add_right (dvd_pow dv pr.pos.ne')).mp de)
      exact nd (by simpa using dvd_add dx dv)
    have dp : ¬ (q:ℤ) ∣ (p:ℤ) := by
      intro dv
      have eq := (Nat.prime_dvd_prime_iff_eq hq pr).mp (Int.natCast_dvd_natCast.mp dv)
      subst q
      let _ : Fact p.Prime := ⟨pr⟩
      have zz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr de
      push_cast at zz
      rw [ZMod.pow_card,ZMod.pow_card,add_sub_cancel] at zz
      exact nd ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using zz))
    obtain ⟨u,eu⟩ := hq.odd_of_ne_two two
    refine ⟨u,?_⟩
    have eq : 2*(u:ℤ)+1 = q := by exact_mod_cast eu.symm
    rw [eq]
    have h : 2*(q:ℤ)^2-b ≡ -b [ZMOD q] :=
      Int.modEq_iff_dvd.mpr ⟨-2*q,by ring⟩
    have ec : factor p b q ≡ ∑ _ ∈ range p, (-b)^(p-1) [ZMOD q] := by
      apply Int.ModEq.sum
      intro i hi
      have := mem_range.mp hi
      simpa only [← pow_add,show i+(p-1-i) = p-1 by omega] using
        (h.pow i).mul_right ((-b)^(p-1-i))
    rw [sum_const,card_range,nsmul_eq_mul] at ec
    intro bad
    exact db (by simpa using prime.dvd_of_dvd_pow ((prime.dvd_mul.mp (ec.dvd_iff.mp bad)).resolve_left dp))
  · exact ⟨0,by simpa using d⟩

lemma scaledPrime (r k : ℕ) (pr : r.Prime) (one : (r:ℤ) ≡ 1 [ZMOD 4]) :
    ∃ y z : ℤ, 0 < y ∧ 0 < z ∧ (2:ℤ)^k*r = y^2+z^2 := by
  let _ : Fact r.Prime := ⟨pr⟩
  have rem : r % 4 = 1 := by
    have := one.dvd
    omega
  obtain ⟨a,b,e⟩ := Nat.Prime.sq_add_sq (p:=r) (by omega)
  have ns : ¬ IsSquare r := (Nat.prime_iff.mp pr).not_isSquare
  have ha : a ≠ 0 := by intro h; exact ns ⟨b,by simpa [h,pow_two] using e.symm⟩
  have hb : b ≠ 0 := by intro h; exact ns ⟨a,by simpa [h,pow_two] using e.symm⟩
  have ne : a ≠ b := by
    rintro rfl
    omega
  have ez : (r:ℤ) = (a:ℤ)^2 + (b:ℤ)^2 := by exact_mod_cast e.symm
  rcases Nat.even_or_odd k with ⟨j,rfl⟩|⟨j,rfl⟩
  · refine ⟨2^j*a,2^j*b,by positivity,by positivity,?_⟩
    rw [ez,pow_add]
    ring
  · have nz : (a:ℤ)-b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
    refine ⟨2^j*((a:ℤ)+b),2^j*|(a:ℤ)-b|,by positivity,
      mul_pos (by positivity) (abs_pos.mpr nz),?_⟩
    rw [ez,pow_succ,mul_comm 2 j,pow_mul,mul_pow,mul_pow,sq_abs]
    ring

/-- Only one polynomial needs a prime value, even for reducible targets.
The prime-value premise remains open. -/
theorem ofPrimeValues (p : ℕ) (hp : Odd p)
    (primeValues : ∀ b : ℤ, Odd b → ∀ N : ℕ, ∃ u r : ℕ,
      N < u ∧ r.Prime ∧ factor p b (2*u+1) = r)
    (a : ℤ) (ha : a ≠ 0) :
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ a^p+x^p = y^2+z^2 := by
  obtain ⟨k,b,odd,rfl⟩ := splitBase a ha
  obtain ⟨u,r,hu,pr,e⟩ := primeValues b odd b.natAbs
  let t : ℤ := 2*u+1
  have ht : Odd t := ⟨u,rfl⟩
  have pos : 0 < t := by dsimp [t]; positivity
  have hx : 0 < 2*t^2-b := by
    have h : b < t := by dsimp [t]; omega
    nlinarith
  obtain ⟨y,z,hy,hz,h⟩ := scaledPrime r (k*p+1) pr (e ▸ oneModFour hp odd ht)
  refine ⟨2^k*(2*t^2-b),t*y,t*z,by positivity,by positivity,by positivity,?_⟩
  change factor p b t = _ at e
  rw [mul_pow,mul_pow,← mul_add,identity hp,e,mul_pow,mul_pow,← mul_add,← h,pow_succ _ (k*p),pow_mul]
  ring

#print axioms powerTargets
#print axioms admissible
#print axioms ofPrimeValues
end PowerTargets
