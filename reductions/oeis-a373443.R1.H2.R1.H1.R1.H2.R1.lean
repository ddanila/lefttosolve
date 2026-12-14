import OMAReductions.R_oeis_a373443_R1_H2_R1_H1_R1

/-!
# A uniform bound for the large square factors in A373443

Write 8n+1 = p²r. For odd r > 5 we prove that n ≥ 2^77 r⁴ suffices
for a practical plus hexagonal representation. This works even for
composite p. For fixed r it leaves only p² < 2^80 r³ to consider.

If q² divides r, write 8n+1 = (pq)²s. Then s is 1 modulo 8 and
a nonsquare modulo 9, so s ≥ 17. Since r < 16p² we get q < p,
contradicting n < 2q⁴ from the parent. Thus r is squarefree.
We separate exact multiplicity two, with a finite interval of
multipliers for each r, from exact multiplicity
three, with a residual below 16p.

The practical multiplier and binary lift come from the ancestor
R1.H2.R1. We use its notation and the definition of S from A373443.
-/
namespace OMA.R_oeis_a373443_R1_H2_R1_H1_R1_H2_R1
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R1_H2_R1
open A373443Bridge A373443LiftBase A373443Lift

private lemma capacity {q a b : ℕ} (hq : 1 < q) (hc : Nat.Coprime 2 (b*q))
    (hb : 0 < b) (ht : q < 2^a) : (2*q+1)*(2^a*(b*q)) ≤ q * (∑ i ∈ (2^a*(b*q)).divisors, i) := by
  rw [Nat.Coprime.sum_divisors_mul (hc.pow_left a)]
  have h2 : (∑ i ∈ (2^a).divisors, i) = 2^(a+1)-1 := by
    rw [Nat.sum_divisors_prime_pow (by norm_num)]
    simpa using geom_sum_mul_of_one_le (R := ℕ) (by omega : 1 ≤ 2) (a+1)
  have he : b+(b*q) ≤ ∑ i ∈ ((b*q)).divisors, i := by
    have ne : b ≠ (b*q) := by nlinarith
    have sub : ({b,(b*q)} : Finset ℕ) ⊆ ((b*q)).divisors := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      apply Nat.mem_divisors.mpr
      refine ⟨?_,by positivity⟩
      rcases hi with rfl|rfl
      · exact dvd_mul_right _ _
      · exact dvd_rfl
    simpa [ne] using Finset.sum_le_sum_of_subset (f := id) sub
  rw [h2]
  apply le_trans _ (Nat.mul_le_mul_left q (Nat.mul_le_mul_left _ he))
  have g : (2*q+1)*2^a ≤ (2^(a+1)-1)*(q+1) := by
    rw [pow_succ]
    have e : 2^a*2-1+1 = 2^a*2 := by omega
    nlinarith [congrArg (fun z => z*(q+1)) e]
  nlinarith only [Nat.mul_le_mul_right (b*q) g]

private lemma coverBase {q a b n : ℕ} (hq : 1 < q) (hc : Nat.Coprime 2 (b*q))
    (hb : 0 < b) (htb : q < 2^a) (hd : IsPractical (2^a*(b*q)))
    (lo : 2*q*(2^a*(b*q))^2 ≤ q*n) (hi : q*n ≤ (2*q+1)*(2^a*(b*q))^2)
    (root : ∃ k, n ≡ k*(2*k-1) [MOD (b*q)]) : n ∉ S := by
  obtain ⟨k,hk,h⟩ := iterate_lift n _ (bounded_base (by positivity) root) a
  let d := 2^a*(b*q)
  have hn : 2*d^2 ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q by omega)
    unfold d
    nlinarith only [lo]
  have lt : k*(2*k-1) < n := by
    change k < d at hk
    nlinarith [hex_add k]
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' lt.le).mp h.symm
  change n - k*(2*k-1) = d*t at ht
  have ht0 : 0 < t := by by_contra! h0; rw [show t = 0 by omega,mul_zero] at ht; omega
  have he : d*t ≤ n := by omega
  have cap := capacity hq hc hb htb
  have bd : t ≤ ∑ i ∈ d.divisors, i := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q*d by unfold d; positivity)
    change q*n ≤ (2*q+1)*d^2 at hi
    change (2*q+1)*d ≤ q*(∑ i ∈ d.divisors, i) at cap
    nlinarith only [Nat.mul_le_mul_left q he,hi,Nat.mul_le_mul_right d cap]
  intro hs
  exact hs.2 ⟨d*t,k,pracMul hd ht0 (bd.trans (Nat.le_succ _)),by omega⟩

private lemma solve_linear {m y : ℕ} (hm : 0 < m) (hy : y.Coprime m) (x : ℕ) :
    ∃ k : ℕ, y*k ≡ x [MOD m] := by
  have : NeZero m := ⟨hm.ne'⟩
  let u := ZMod.unitOfCoprime y hy
  refine ⟨((↑u⁻¹ : ZMod m)*x).val,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val]
  rw [← ZMod.coe_unitOfCoprime y hy,← mul_assoc]
  rw [show (↑u : ZMod m)*↑u⁻¹ = 1 from u.val_inv,one_mul]

private lemma hexRoot {m n s : ℕ} (hm : 0 < m) (h2 : Nat.Coprime 2 m)
    (hd : s^2 ≡ 8*n+1 [MOD m]) : ∃ k, n ≡ k*(2*k-1) [MOD m] := by
  obtain ⟨k,hk⟩ := solve_linear hm (h2.mul_left h2) (s+1)
  change 4*k ≡ s+1 [MOD m] at hk
  refine ⟨k,?_⟩
  have h8 : Nat.Coprime 8 m := (h2.mul_left h2).mul_left h2
  apply Nat.ModEq.cancel_left_of_coprime h8.symm
  have e1 : 8*(k*(2*k-1)) + (8*k+1) = (4*k)^2+1 := by nlinarith [hex_add k]
  have h1 : 8*k+1 ≡ 2*s+3 [MOD m] := by
    rw [show 8*k+1 = 2*(4*k)+1 by ring, show 2*s+3 = 2*(s+1)+1 by ring]
    exact (hk.mul_left 2).add_right 1
  apply h1.symm.add_right_cancel
  rw [e1]
  have h3 := (hk.pow 2).add_right 1
  rw [show (s+1)^2+1 = s^2+(2*s+2) by ring] at h3
  rw [show 8*n+(2*s+3) = 8*n+1+(2*s+2) by ring]
  exact (hd.symm.add_right _).trans h3.symm

/-! ## A uniform polynomial cutoff

For 8n+1 = p²r, combine roots modulo a small prime q and M(r,i).
The factor p can be applied to both square roots before binary lifting.
The width of a coverage interval is controlled by q, independently of M. -/

private def M (r t : ℕ) := 4*t^2-r

/-- One of the two neighboring even squares differs from r by an odd
integer between 3 and 6 floor(√r). Any prime factor gives a small modulus. -/
private lemma smallFactor {r : ℕ} (hr : 5 < r) (ho : Odd r) :
    ∃ q s : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≤ 6*r.sqrt ∧ (2*s)^2 ≡ r [MOD q] := by
  let t := r.sqrt/2
  have ha : 2*t ≤ r.sqrt := by unfold t; omega
  have hb : r.sqrt ≤ 2*t+1 := by unfold t; omega
  have hx : 2 ≤ r.sqrt := Nat.le_sqrt.mpr (by omega)
  have hlo : (2*t)^2 ≤ r := (Nat.pow_le_pow_left ha 2).trans (by
    simpa [pow_two] using Nat.sqrt_le r)
  have hhi : r < (2*(t+1))^2 := (Nat.lt_succ_sqrt' r).trans_le
    (Nat.pow_le_pow_left (by omega) 2)
  have d : (2*(t+1))^2 - (2*t)^2 ≤ 6*r.sqrt := by
    rw [show (2*(t+1))^2 = (2*t)^2 + (8*t+4) by ring]
    omega
  have ex : ∃ s m : ℕ, 1 < m ∧ m ≤ 6*r.sqrt ∧
      ((2*s)^2 = r+m ∨ r = (2*s)^2+m) := by
    by_cases h : r+1 < (2*(t+1))^2
    · exact ⟨t+1,(2*(t+1))^2-r,by omega,by omega,.inl (by omega)⟩
    · have hgap : (2*t)^2+3 ≤ (2*(t+1))^2 := by nlinarith
      exact ⟨t,r-(2*t)^2,by omega,by omega,.inr (by omega)⟩
  obtain ⟨s,m,hm,hm',he⟩ := ex
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hm.ne'
  refine ⟨q,s,hq,?_,(Nat.le_of_dvd (by omega) hd).trans hm',?_⟩
  · obtain ⟨k,hk⟩ := ho
    intro eq
    rw [eq] at hd
    rw [show (2*s)^2 = 4*s^2 by ring] at he
    omega
  · rcases he with he|he
    · rw [he]; simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_left r
    · rw [he]; simpa using (Nat.modEq_zero_iff_dvd.mpr hd).symm.add_left ((2*s)^2)

/-- Three consecutive quadratic values cannot all vanish modulo an odd
prime, since their second difference is eight. -/
private lemma avoid {r t q : ℕ} (hq : q.Prime) (hne : q ≠ 2) (ht : r ≤ 4*t^2) :
    ∃ i, t ≤ i ∧ i ≤ t+2 ∧ q.Coprime (M r i) := by
  by_cases a : q ∣ M r t
  · by_cases b : q ∣ M r (t+1)
    · refine ⟨t+2,by omega,le_rfl,hq.coprime_iff_not_dvd.mpr ?_⟩
      intro c
      have e : M r (t+2)+M r t = 2*M r (t+1)+8 := by
        unfold M
        have h1 : r ≤ 4*(t+1)^2 := ht.trans (by gcongr; omega)
        have h2 : r ≤ 4*(t+2)^2 := ht.trans (by gcongr; omega)
        nlinarith [Nat.sub_add_cancel ht,Nat.sub_add_cancel h1,Nat.sub_add_cancel h2]
      have hd := dvd_add c a
      rw [e] at hd
      have he := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right b 2)).mpr hd
      have := hq.dvd_of_dvd_pow (show q ∣ 2^3 from he)
      exact hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
    · exact ⟨t+1,by omega,by omega,hq.coprime_iff_not_dvd.mpr b⟩
  · exact ⟨t,le_rfl,by omega,hq.coprime_iff_not_dvd.mpr a⟩

/-- Even after skipping two indices to ensure coprimality, the next
coverage interval begins before the preceding interval ends. -/
private lemma gap {r t q : ℕ} (ht : 192*r.sqrt ≤ t) (hq : q ≤ 6*r.sqrt)
    (hr : 5 < r) : 2*q*(M r (t+3))^2 ≤ (2*q+1)*(M r t)^2 := by
  have hs : 2 ≤ r.sqrt := Nat.le_sqrt.mpr (by omega)
  have he : r ≤ t^2 := by
    have h : r.sqrt+1 ≤ t := by omega
    exact (Nat.lt_succ_sqrt' r).le.trans (Nat.pow_le_pow_left h 2)
  have x : 3*t^2 ≤ M r t := by unfold M; omega
  have y : M r (t+3) ≤ M r t + 25*t := by
    unfold M
    rw [show 4*(t+3)^2 = 4*t^2 + 24*t + 36 by ring]
    omega
  have h1 : 9*q*(25*t) ≤ 2*M r t := by
    have h : 32*q ≤ t := by omega
    have hh : 16*r ≤ t^2 := by
      have h' : 4*r.sqrt.succ ≤ t := by omega
      nlinarith [Nat.pow_le_pow_left h' 2,Nat.lt_succ_sqrt' r]
    unfold M
    nlinarith [Nat.sub_add_cancel (by omega : r ≤ 4*t^2)]
  have h2 : 4*(25*t) ≤ M r t := by
    have : 100 ≤ t := by omega
    nlinarith
  have h3 : 2*q*(25*t) * (2*M r t + 25*t) ≤ (M r t)^2 := by
    nlinarith only [Nat.mul_le_mul_right (2*M r t + 25*t) h1,
      Nat.mul_le_mul_left (M r t) h2]
  nlinarith only [h3,Nat.mul_le_mul_left (2*q) (Nat.pow_le_pow_left y 2)]

private lemma monoM (r : ℕ) {x y : ℕ} (h : x ≤ y) : M r x ≤ M r y := by
  unfold M; gcongr

/-- Bracket n before choosing which of t, t+1 and t+2 to use. -/
private lemma locate {r c n : ℕ} (k : ℕ)
    (lo : 2*(c*M r (192*r.sqrt+2))^2 ≤ n)
    (hi : n < 2*(c*M r (192*r.sqrt+k+3))^2) :
    ∃ t, 192*r.sqrt ≤ t ∧ t ≤ 192*r.sqrt+k ∧
      2*(c*M r (t+2))^2 ≤ n ∧ n < 2*(c*M r (t+3))^2 := by
  induction k with
  | zero => exact ⟨_,le_rfl,le_rfl,lo,hi⟩
  | succ k ih =>
    by_cases h : n < 2*(c*M r (192*r.sqrt+k+3))^2
    · obtain ⟨t,a,b,l,u⟩ := ih h
      exact ⟨t,a,by omega,l,u⟩
    exact ⟨_,by omega,le_rfl,le_of_not_gt h,hi⟩

private lemma use_moduli {n p r q s i a : ℕ} (e : 8*n+1 = p^2*r) (hq : q.Prime)
    (hne : q ≠ 2) (ho : Odd r) (hs : (2*s)^2 ≡ r [MOD q])
    (hcop : q.Coprime (M r i)) (hi : r < 4*i^2)
    (ha : q < 2^a) (hm : M r i ≤ 2^a*q)
    (l : 2*(2^a*q*M r i)^2 ≤ n)
    (u : q*n ≤ (2*q+1)*(2^a*q*M r i)^2) : n ∉ S := by
  have hb : 0 < M r i := by unfold M; omega
  have he : M r i + r = 4*i^2 := Nat.sub_add_cancel hi.le
  have hc : Nat.Coprime 2 (M r i*q) := by
    apply Nat.Coprime.mul_right _ ((Nat.coprime_primes Nat.prime_two hq).mpr hne.symm)
    obtain ⟨j,hj⟩ := ho
    exact Nat.coprime_two_left.mpr ⟨M r i/2, by omega⟩
  have hd : IsPractical (2^a*q) := by
    have hsum : 2^a ≤ ∑ j ∈ (2^a).divisors, j :=
      Finset.single_le_sum (f := id) (by simp) (Nat.mem_divisors_self _ (twoPrac a).1.ne')
    exact pracMul (twoPrac a) hq.pos (by omega)
  have hsum : 2^a*q ≤ ∑ j ∈ (2^a*q).divisors, j :=
    Finset.single_le_sum (f := id) (by simp) (Nat.mem_divisors_self _ hd.1.ne')
  have hp := pracMul hd hb (hm.trans (hsum.trans (Nat.le_succ _)))
  rw [show 2^a*q*M r i = 2^a*(M r i*q) by ring] at hp l u
  apply coverBase hq.one_lt hc hb ha hp _ u
  · obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder hcop.symm (2*i) (2*s)
    apply hexRoot (by have := hq.pos; positivity) hc (s := p*z)
    rw [mul_pow,e]
    apply Nat.ModEq.mul_left
    apply (Nat.modEq_and_modEq_iff_modEq_mul hcop.symm).mp
    refine ⟨(hz.pow 2).trans ?_,(hz'.pow 2).trans hs⟩
    rw [show (2*i)^2 = M r i + r by nlinarith]
    simp [Nat.ModEq]
  · nlinarith only [Nat.mul_le_mul_left q l]

/-- The multiplier need not be prime and may share factors with r. -/
private theorem polynomial {n p r : ℕ} (hr : 5 < r) (ho : Odd r)
    (e : 8*n+1 = p^2*r) (large : 2^77*r^4 ≤ n) : n ∉ S := by
  obtain ⟨q,s,hq,hne,hb,hs⟩ := smallFactor hr ho
  have hqp := hq.pos
  have hs2 : 2 ≤ r.sqrt := Nat.le_sqrt.mpr (by omega)
  let T := 192*r.sqrt
  let D := M r (T+2)
  let L := 2*(q*D)^2
  have tr : r < T^2 := (Nat.lt_succ_sqrt' r).trans_le
    (Nat.pow_le_pow_left (by unfold T; omega) 2)
  have bd (i : ℕ) (h : i ≤ T+96*r.sqrt+3) : M r i ≤ 2^19*r := by
    have hi : i ≤ 290*r.sqrt := by unfold T at h; omega
    unfold M
    have h1 := Nat.pow_le_pow_left hi 2
    have h2 := Nat.sqrt_le r
    nlinarith [Nat.sub_le (4*i^2) r]
  have bdD : D ≤ 2^18*r := by
    have hi : T+2 ≤ 193*r.sqrt := by unfold T; omega
    unfold D M
    nlinarith [Nat.pow_le_pow_left hi 2,Nat.sqrt_le r,Nat.sub_le (4*(T+2)^2) r]
  have d0 : 0 < D := by
    unfold D M
    have := Nat.pow_le_pow_left (show T ≤ T+2 by omega) 2
    omega
  have hl : 0 < L := by unfold L; positivity
  have hq2 : q^2 < 2^19*r := by nlinarith [Nat.pow_le_pow_left hb 2,Nat.sqrt_le r]
  have hL : L ≤ n := by
    apply le_trans _ large
    unfold L
    rw [mul_pow]
    calc
      _ ≤ 2*((2^19*r)*(2^18*r)^2) := by gcongr
      _ ≤ _ := by
        have hrr := Nat.pow_le_pow_right (by omega : 0 < r) (by decide : 3 ≤ 4)
        nlinarith only [hrr,Nat.zero_le (r^4)]
  let a := Nat.log 4 (n/L)
  have hexp : 4^a ≤ n/L := Nat.pow_log_le_self _ (by
    have := (Nat.le_div_iff_mul_le hl).mpr (show 1*L ≤ n by simpa); omega)
  have low := (Nat.le_div_iff_mul_le hl).mp hexp
  have high := (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 4) (n/L))
  change n < 4^(a+1)*L at high
  have id4 : (4:ℕ)^a = (2^a)^2 := by rw [← pow_mul,mul_comm,pow_mul]; rfl
  rw [pow_succ 4,id4] at high
  rw [id4] at low
  unfold L at high low
  have ha : 2^19*r ≤ 2^a*q := by
    by_contra! h
    have hh := Nat.mul_le_mul h.le bdD
    have he := Nat.pow_le_pow_left hh 2
    nlinarith only [high,large,he]
  have hsmall : q < 2^a := Nat.lt_of_mul_lt_mul_right (by
    rw [← pow_two]; exact hq2.trans_le ha)
  have l : 2*(2^a*q*D)^2 ≤ n := by nlinarith only [low]
  have hu : 2*D ≤ M r (T+96*r.sqrt+3) := by
    unfold D M T
    unfold T at tr
    have h1 : r ≤ 4*(192*r.sqrt+2)^2 := by nlinarith [Nat.zero_le r.sqrt]
    have h2 : r ≤ 4*(192*r.sqrt+96*r.sqrt+3)^2 := by nlinarith [Nat.zero_le r.sqrt]
    nlinarith [Nat.sub_add_cancel h1,Nat.sub_add_cancel h2,Nat.zero_le r.sqrt]
  have u : n < 2*(2^a*q*M r (T+96*r.sqrt+3))^2 := by
    nlinarith only [high,Nat.pow_le_pow_left (Nat.mul_le_mul_left (2^a*q) hu) 2]
  obtain ⟨t,ht,ht',lo,hi⟩ := locate (96*r.sqrt) l u
  change T ≤ t at ht
  change t ≤ T+96*r.sqrt at ht'
  have htr := tr.trans_le (Nat.pow_le_pow_left ht 2)
  obtain ⟨i,hi1,hi2,hc⟩ := avoid hq hne (show r ≤ 4*t^2 by omega)
  have hr' : r < 4*i^2 := by have := Nat.pow_le_pow_left hi1 2; omega
  apply use_moduli e hq hne ho hs hc hr' hsmall ((bd i (by omega)).trans ha)
  · apply le_trans _ lo
    have := monoM r hi2
    gcongr
  · have step := gap ht hb hr
    apply le_trans _ (Nat.mul_le_mul_left (2*q+1)
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left (2^a*q) (monoM r hi1)) 2))
    nlinarith only [Nat.mul_le_mul_left q hi.le, Nat.mul_le_mul_left ((2^a*q)^2) step]

private theorem cofactor {n b r : ℕ} (e : 8*n+1 = b^2*r)
    (h9 : ¬ ∃ x : ℕ, 8*n+1 ≡ x^2 [MOD 9]) :
    r % 8 = 1 ∧ (¬ ∃ x : ℕ, r ≡ x^2 [MOD 9]) ∧ 17 ≤ r := by
  have b8 : b^2 % 8 = 1 := by
    have ho : b%2 = 1 := by
      by_contra he
      have hd : 2 ∣ b := Nat.dvd_of_mod_eq_zero (by omega)
      have : 2 ∣ 8*n+1 := e.symm ▸ dvd_mul_of_dvd_left (dvd_pow hd (by decide : 2 ≠ 0)) r
      omega
    rw [Nat.pow_mod]
    have hb : b%8 < 8 := Nat.mod_lt _ (by decide)
    interval_cases v : b%8 <;> first | rfl | omega
  have r8 : r%8 = 1 := by
    have h : b^2*r % 8 = 1 := by omega
    rwa [Nat.mul_mod, b8, one_mul, Nat.mod_mod] at h
  have r9 : ¬ ∃ x : ℕ, r ≡ x^2 [MOD 9] := by
    rintro ⟨x,hx⟩
    apply h9
    refine ⟨b*x,?_⟩
    rw [e,mul_pow]
    exact hx.mul_left _
  refine ⟨r8,r9,?_⟩
  by_contra! h
  apply r9
  rcases show r = 1 ∨ r = 9 by omega with h|h
  · exact ⟨1,by rw [h]; decide⟩
  · exact ⟨3,by rw [h]; decide⟩

private theorem squarefree {n p r : ℕ} (e : 8*n+1 = p^2*r) (hr : r < 16*p^2)
    (h9 : ¬ ∃ x : ℕ, 8*n+1 ≡ x^2 [MOD 9])
    (large : ∀ q : ℕ, q.Prime → q^2 ∣ 8*n+1 → n < 2*q^4) :
    Squarefree r := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hd
  rw [← pow_two] at hd
  obtain ⟨s,hs⟩ := hd
  have eq : 8*n+1 = (p*q)^2*s := by rw [e,hs]; ring
  have h := (cofactor eq h9).2.2
  have hlt : q^2 < p^2 := by nlinarith
  have hn := large q hq ⟨p^2*s,by rw [eq]; ring⟩
  have hle : q^4 ≤ (p*q)^2 := by
    rw [mul_pow,show q^4 = q^2*q^2 by ring]
    exact Nat.mul_le_mul_right _ hlt.le
  nlinarith

/-- An odd square in the cofactor determines the hexagonal index after scaling. -/
private def Lifts (p r : ℕ) : Prop :=
  ∃ d u : ℕ, r = 8*d + u^2 ∧ p*u % 4 = 3 ∧ IsPractical d ∧
    p ≤ (∑ i ∈ d.divisors, i) + 1

private theorem lift {n p r : ℕ} (e : 8*n+1 = p^2*r) (hp : p.Prime)
    (h : Lifts p r) : n ∉ S := by
  obtain ⟨d,u,hr,hu,hd,hp'⟩ := h
  have hd' := pracMul hd hp.pos hp'
  have hsum : d*p ≤ ∑ i ∈ (d*p).divisors, i := Finset.single_le_sum
    (f := id) (by simp) (Nat.mem_divisors_self _ hd'.1.ne')
  have hp2 := pracMul hd' hp.pos (by have := hd.1; nlinarith)
  let k := (p*u+1)/4
  have hk : p*u+1 = 4*k := by unfold k; omega
  have hk' : 1 ≤ 2*k := by omega
  have eq : 8*n+1 = 8*(d*p*p)+(p*u)^2 := by rw [e,hr]; ring
  intro hn
  apply hn.2
  refine ⟨d*p*p,k,hp2,?_⟩
  have hsq : (p*u)^2 = 8*(k*(2*k-1))+1 := by
    have hu' : p*u = 4*k-1 := by omega
    rw [hu']
    have hk4 : 1 ≤ 4*k := by omega
    nlinarith [Nat.sub_add_cancel hk4, Nat.sub_add_cancel hk',
      congrArg (fun z : ℕ => z^2) (Nat.sub_add_cancel hk4),
      congrArg (fun z : ℕ => k*z) (Nat.sub_add_cancel hk')]
  omega

/-- At each cofactor the possible multipliers now lie in a finite interval. -/
private theorem multiplier_bound {n p r : ℕ} (hn : n ∈ S) (e : 8*n+1 = p^2*r)
    (hr : 5 < r) (ho : Odd r) : p^2 < 2^80*r^3 := by
  have h : n < 2^77*r^4 :=
    lt_of_not_ge fun h => polynomial hr ho e h hn
  apply Nat.lt_of_mul_lt_mul_right (a := r)
  nlinarith only [e,h]

/-- Exact multiplicity two. Both endpoints for p² depend only on r. -/
def H1 : Prop := ∀ n ∈ S, ∀ p r : ℕ, p.Prime → ¬ p ∣ r → 8*n+1 = p^2*r →
    (¬ ∃ x : ℕ, 8*n+1 ≡ x^2 [MOD 9]) →
    Squarefree r → r%8 = 1 → (¬ ∃ x : ℕ, r ≡ x^2 [MOD 9]) →
    17 ≤ r → r < 16*p^2 → p^2 < 2^80*r^3 →
    (¬ ∃ d u : ℕ, r = 8*d + u^2 ∧ p*u % 4 = 3 ∧ IsPractical d ∧
      p ≤ (∑ i ∈ d.divisors, i) + 1) → n ≤ 1332329

/-- Exact multiplicity three. The remaining factor is smaller than 16p. -/
def H2 : Prop := ∀ n ∈ S, ∀ p s : ℕ, p.Prime → 8*n+1 = p^3*s →
    (¬ ∃ x : ℕ, 8*n+1 ≡ x^2 [MOD 9]) →
    Squarefree (p*s) → (p*s)%8 = 1 → (¬ ∃ x : ℕ, p*s ≡ x^2 [MOD 9]) →
    17 ≤ p*s → s < 16*p →
    (¬ ∃ d u : ℕ, p*s = 8*d + u^2 ∧ p*u % 4 = 3 ∧ IsPractical d ∧
      p ≤ (∑ i ∈ d.divisors, i) + 1) → n ≤ 1332329

theorem main : H1 → H2 → OMA.R_oeis_a373443_R1_H2_R1_H1_R1.H2 := by
  rintro h1 h2 n hn h9 hl ⟨p,r,hp,e,hr⟩
  obtain ⟨h8,h9',h17⟩ := cofactor e h9
  have hs := squarefree e hr h9 hl
  have no : ¬ Lifts p r := fun h => lift e hp h hn
  by_cases hd : p ∣ r
  · obtain ⟨s,rfl⟩ := hd
    have hu : s < 16*p := Nat.lt_of_mul_lt_mul_left (a := p) (by nlinarith)
    exact h2 n hn p s hp (by rw [e]; ring) h9 hs h8 h9' h17 hu no
  exact h1 n hn p r hp hd e h9 hs h8 h9' h17 hr
    (multiplier_bound hn e (by omega) ⟨r/2,by omega⟩) no

end OMA.R_oeis_a373443_R1_H2_R1_H1_R1_H2_R1
