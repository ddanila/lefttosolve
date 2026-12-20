import OMAReductions.R_oeis_a373443_R1_H2_R1

/-! Density zero for all A373443 exceptions and eventual coverage for each fixed cofactor.
Use two close products of powers of two and an odd integer, then interpolate
between their powers. The argument uses the practical multiplier and binary lift of the imported reduction. -/

namespace A373443Coverage
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R1_H2_R1
open A373443Bridge A373443LiftBase A373443Lift

private def Smooth (q x : ℕ) := ∃ a b : ℕ, x = 2^a*q^b

private lemma mul {q x y : ℕ} (h : Smooth q x) (g : Smooth q y) : Smooth q (x*y) := by
  obtain ⟨a,b,rfl⟩ := h
  obtain ⟨i,j,rfl⟩ := g
  exact ⟨a+i,b+j,by rw [pow_add,pow_add]; ring⟩

private lemma distinct {q : ℕ} (hq : 1 < q) (hc : Nat.Coprime 2 q)
    {i j : ℕ} (h : i < j) (a b : ℕ) : 2^a*q^i ≠ 2^b*q^j := by
  intro e
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
  rw [hk,pow_add,pow_succ] at e
  have eq : 2^a = q*(2^b*q^k) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < q^i by positivity)
    rw [e]; ring
  exact hq.ne' ((hc.pow_left a).symm.eq_one_of_dvd ⟨_,eq⟩)

/-- Two of the normalized squares q^(2i) / 4^floor(log₄(q^(2i))) in [1,4)
fall into the same interval of width 1/(2q). Cross multiplication gives A and B. -/
private lemma closePair {q : ℕ} (hq : 1 < q) (hc : Nat.Coprime 2 q) :
    ∃ A B : ℕ, Smooth q A ∧ Smooth q B ∧ 0 < B ∧ B < A ∧
      2*q*A^2 ≤ (2*q+1)*B^2 := by
  let K := 2*q
  let f (i : ℕ) := Nat.log 4 ((q^i)^2)
  let g (i : ℕ) := K*(q^i)^2 / 4^f i
  have up (i : ℕ) : (q^i)^2 < 4*4^f i := by
    rw [mul_comm,← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have gbound (i : ℕ) : g i < 4*K := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 4^f i)).mpr
    have := Nat.mul_lt_mul_of_pos_left (up i) (show 0 < K by unfold K; omega)
    nlinarith
  let code : Fin (4*K+1) → Fin (4*K) := fun i => ⟨g i,gbound i⟩
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt code (by simp)
  have he : g i = g j := congrArg Fin.val e
  have bound (u v : ℕ) (h : g u = g v) :
      K*(2^f v*q^u)^2 ≤ (K+1)*(2^f u*q^v)^2 := by
    have l : g v * 4^f v ≤ K*(q^v)^2 := Nat.div_mul_le_self _ _
    have t : K*(q^u)^2 < (g u+1)*4^f u := (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
    rw [h] at t
    have w := Nat.pow_log_le_self 4 (show (q^v)^2 ≠ 0 by positivity)
    change 4^f v ≤ (q^v)^2 at w
    have sq (z : ℕ) : (2^z)^2 = (4:ℕ)^z := by rw [← pow_mul,mul_comm,pow_mul]; rfl
    rw [mul_pow,mul_pow,sq,sq]
    nlinarith only [Nat.mul_le_mul_right (4^f u) l, Nat.mul_le_mul_right (4^f u) w,
      Nat.mul_le_mul_right (4^f v) t.le]
  have neq : 2^f j*q^i.val ≠ 2^f i*q^j.val := by
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => ne (Fin.ext h)) with h|h
    · exact distinct hq hc h _ _
    · exact (distinct hq hc h _ _).symm
  rcases lt_or_gt_of_ne neq with h|h
  · exact ⟨_,_,⟨_,_,rfl⟩,⟨_,_,rfl⟩,by positivity,h,bound _ _ he.symm⟩
  · exact ⟨_,_,⟨_,_,rfl⟩,⟨_,_,rfl⟩,by positivity,h,bound _ _ he⟩

/-- Consecutive scales c B^(k-j) A^j have overlapping coverage intervals. -/
private lemma interpolate {q A B : ℕ} (hA : Smooth q A) (hB : Smooth q B)
    (hab : B ≤ A) (close : 2*q*A^2 ≤ (2*q+1)*B^2) (k c n : ℕ)
    (lo : 2*q*(c*B^k)^2 ≤ n) (hi : n ≤ (2*q+1)*(c*A^k)^2) :
    ∃ x, Smooth q x ∧ 2*q*(c*x)^2 ≤ n ∧ n ≤ (2*q+1)*(c*x)^2 := by
  induction k generalizing c with
  | zero => exact ⟨1,⟨0,0,rfl⟩,by simpa using lo,by simpa using hi⟩
  | succ k ih =>
    by_cases h : n ≤ (2*q+1)*(c*B*A^k)^2
    · rw [pow_succ' B k,← mul_assoc c] at lo
      obtain ⟨x,hx,l,u⟩ := ih (c*B) lo h
      exact ⟨B*x,mul hB hx,by rwa [← mul_assoc c],by rwa [← mul_assoc c]⟩
    · rw [pow_succ' A k,← mul_assoc c] at hi
      have hle : B^k ≤ A^k := Nat.pow_le_pow_left hab _
      have l : 2*q*(c*A*B^k)^2 ≤ n := by
        apply le_trans _ (le_of_not_ge h)
        calc
          _ ≤ 2*q*(c*A*A^k)^2 := by gcongr
          _ = 2*q*A^2*(c*A^k)^2 := by ring
          _ ≤ (2*q+1)*B^2*(c*A^k)^2 := Nat.mul_le_mul_right _ close
          _ = _ := by ring
      obtain ⟨x,hx,l,u⟩ := ih (c*A) l hi
      exact ⟨A*x,mul hA hx,by rwa [← mul_assoc c],by rwa [← mul_assoc c]⟩

/-- Taking B steps spans at least one doubling, since A ≥ B+1. -/
private lemma spread {A B : ℕ} (hB : 0 < B) (h : B < A) : 2*B^B ≤ A^B := by
  have aux (k : ℕ) : (B+k)*B^k ≤ B*A^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ B, pow_succ A]
      calc
        _ ≤ (B+k)*B^k*A := by
          have h1 : (B+(k+1))*B ≤ (B+k)*A := by nlinarith
          nlinarith only [Nat.mul_le_mul_right (B^k) h1]
        _ ≤ B*(A^k*A) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right A ih
  apply Nat.le_of_mul_le_mul_left _ hB
  nlinarith only [aux B]

private theorem scales {q : ℕ} (hq : 1 < q) (hc : Nat.Coprime 2 q) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ a b : ℕ, q ≤ a ∧
      2*q*(2^a*q^(b+1))^2 ≤ q*n ∧ q*n ≤ (2*q+1)*(2^a*q^(b+1))^2 := by
  obtain ⟨A,B,hA,hB,hb,h,close⟩ := closePair hq hc
  let C := 2^q*q
  let L := 2*(C*B^B)^2
  have hL : 0 < L := by unfold L C; positivity
  refine ⟨L,?_⟩
  intro n hn
  let e := Nat.log 4 (n/L)
  have he : 4^e ≤ n/L := Nat.pow_log_le_self _ (by have := (Nat.le_div_iff_mul_le hL).mpr
                                                    (show 1*L ≤ n by simpa); omega)
  have lo := (Nat.le_div_iff_mul_le hL).mp he
  have hi := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 4) (n/L))
  change n < 4^(e+1)*L at hi
  let c := C*2^e
  have eq : 2*(c*B^B)^2 = 4^e*L := by
    unfold c L
    rw [show (4:ℕ)^e = (2^e)^2 by rw [← pow_mul,mul_comm,pow_mul]; rfl]
    ring
  have low : 2*q*(c*B^B)^2 ≤ q*n := by nlinarith only [Nat.mul_le_mul_left q (eq.trans_le lo)]
  have high : q*n ≤ (2*q+1)*(c*A^B)^2 := by
    have le : 2*(c*B^B) ≤ c*A^B := by nlinarith only [Nat.mul_le_mul_left c (spread hb h)]
    have hn' : n ≤ 2*(c*A^B)^2 := by
      rw [pow_succ] at hi
      nlinarith only [hi,eq,Nat.pow_le_pow_left le 2]
    nlinarith [Nat.mul_le_mul_left q hn']
  obtain ⟨x,⟨a,b,rfl⟩,l,u⟩ := interpolate hA hB h.le close B c (q*n) low high
  have iden : c*(2^a*q^b) = 2^(q+e+a)*q^(b+1) := by
    unfold c C; rw [pow_add,pow_add,pow_succ]; ring
  rw [iden] at l u
  exact ⟨_,_,by omega,l,u⟩

private lemma base_practical {q a : ℕ} (hq : 1 < q) (ha : q ≤ a) (b : ℕ) :
    IsPractical (2^a*q^b) := by
  induction b with
  | zero => simpa using twoPrac a
  | succ b ih =>
    rw [pow_succ,← mul_assoc]
    have h : 2^a*q^b ≤ ∑ i ∈ (2^a*q^b).divisors, i :=
      Finset.single_le_sum (f := id) (by simp) (Nat.mem_divisors_self _ ih.1.ne')
    have ht := Nat.lt_pow_self (n := a) (by decide : 1 < 2)
    have hq' : 1 ≤ q^b := by exact Nat.pow_pos (by omega)
    exact pracMul ih (by omega) (by nlinarith)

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

private lemma cover {q a b n : ℕ} (hq : 1 < q) (hc : Nat.Coprime 2 q) (ha : q ≤ a)
    (lo : 2*q*(2^a*q^(b+1))^2 ≤ q*n) (hi : q*n ≤ (2*q+1)*(2^a*q^(b+1))^2)
    (root : ∃ k, n ≡ k*(2*k-1) [MOD q^(b+1)]) : n ∉ S := by
  have hd := base_practical hq ha (b+1)
  have hc' := hc.pow_right (b+1)
  rw [pow_succ q] at hd hc' lo hi root
  exact coverBase hq hc' (by positivity) (ha.trans_lt (Nat.lt_pow_self (by decide))) hd lo hi root

/-- The coefficients of (t + √r)^(b+1) have norm (t²-r)^(b+1).
The second coefficient stays invertible modulo q. -/
private lemma pell {q r t l : ℕ} (hc : Nat.Coprime 2 q) (ht : t.Coprime q)
    (er : r = t^2+q*l) (b : ℕ) :
    ∃ x y : ℕ, y.Coprime q ∧ x ≡ t*y [MOD q] ∧
      x^2 ≡ r*y^2 [MOD q^(b+1)] := by
  induction b with
  | zero =>
    refine ⟨t,1,by simp,by rw [mul_one],?_⟩
    simp [er,Nat.ModEq]
  | succ b ih =>
    obtain ⟨x,y,hy,hx,h⟩ := ih
    let u := t*x+r*y
    let v := x+t*y
    have hv : v ≡ 2*t*y [MOD q] := by
      unfold v
      rw [show 2*t*y = t*y+t*y by ring]
      exact hx.add_right _
    have hv' : Nat.Coprime v q := by
      have hh : Nat.Coprime (2*t*y) q := (hc.mul_left ht).mul_left hy
      unfold Nat.Coprime at *
      rw [Nat.gcd_comm,Nat.gcd_rec,show v%q = 2*t*y%q from hv,← Nat.gcd_rec,Nat.gcd_comm]
      exact hh
    refine ⟨u,v,hv',?_,?_⟩
    · have eq : u = q*(l*y)+t*v := by unfold u v; rw [er]; ring
      rw [eq]
      simp [Nat.ModEq]
    · have eq : u^2 + q*(l*x^2) = r*v^2 + q*(l*(r*y^2)) := by
        unfold u v; rw [er]; ring
      rw [pow_succ' q (b+1)]
      exact ((h.mul_left l).mul_left' q).add_right_cancel (by rw [eq])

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

private lemma root {q n p : ℕ} (hq : 1 < q) (hc : Nat.Coprime 2 q)
    {r t l : ℕ} (ht : t.Coprime q) (er : r = t^2+q*l)
    (e : 8*n+1 = p^2*r) (b : ℕ) : ∃ k, n ≡ k*(2*k-1) [MOD q^(b+1)] := by
  let m := q^(b+1)
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨x,y,hy,_,h⟩ := pell hc ht er b
  have cy : y.Coprime m := hy.pow_right _
  obtain ⟨s,hs⟩ := solve_linear hm cy (p*x)
  have hd : s^2 ≡ 8*n+1 [MOD m] := by
    apply Nat.ModEq.cancel_left_of_coprime (cy.pow_left 2).symm
    rw [← mul_pow,e,show y^2*(p^2*r) = p^2*(r*y^2) by ring]
    have hh := hs.pow 2
    rw [mul_pow p] at hh
    exact hh.trans (h.mul_left _)
  exact hexRoot hm (hc.pow_right _) hd

/-- Uniform in the choice of unit root modulo any fixed odd modulus. -/
theorem fixed_modulus {q : ℕ} (hq : 1 < q) (ho : Odd q) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℕ, t.Coprime q → 8*n+1 ≡ t^2 [MOD q] → n ∉ S := by
  have hc := Nat.coprime_two_left.mpr ho
  obtain ⟨N,hN⟩ := scales hq hc
  refine ⟨max N (q^2),?_⟩
  intro n hn t ht he
  have lt := Nat.mod_lt t (by omega : 0 < q)
  have bd : (t%q)^2 ≤ 8*n+1 := by
    have := Nat.pow_le_pow_left lt.le 2
    omega
  have hm := ((Nat.mod_modEq t q).pow 2).trans he.symm
  obtain ⟨l,hl⟩ := (Nat.modEq_iff_dvd' bd).mp hm
  have er : 8*n+1 = (t%q)^2 + q*l := by omega
  have ht' : Nat.Coprime (t%q) q := by
    unfold Nat.Coprime
    rw [← Nat.gcd_rec,Nat.gcd_comm]
    exact ht
  obtain ⟨a,b,ha,low,high⟩ := hN n (by omega)
  exact cover hq hc ha low high (root hq hc ht' er (p := 1) (by simp) b)

open Finset

/-- At each new odd prime, at least one third of the discriminant residues
eventually yield representations. -/
private theorem sieve_prime {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    ∃ (N : ℕ) (T : Finset (ZMod p)), 3*T.card ≤ 2*p ∧
      ∀ n ≥ N, n ∈ S → ((8*n+1 : ℕ) : ZMod p) ∈ T := by
  have : Fact p.Prime := ⟨hp⟩
  have ho : Odd p := by
    have := hp.eq_two_or_odd
    exact ⟨p/2, by omega⟩
  obtain ⟨N,hN⟩ := fixed_modulus hp.one_lt ho
  let f (i : ℕ) : ZMod p := (i : ZMod p)^2
  let R := Icc 1 (p/2)
  have he : (R.image f).card = p/2 := by
    rw [card_image_iff.mpr, Nat.card_Icc]
    · omega
    intro x hx y hy h
    obtain ⟨hx1,hx2⟩ := mem_Icc.mp hx
    obtain ⟨hy1,hy2⟩ := mem_Icc.mp hy
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
    · have hxy := (ZMod.natCast_eq_natCast_iff x y p).mp e
      change x%p = y%p at hxy
      rwa [Nat.mod_eq_of_lt (by omega : x < p),Nat.mod_eq_of_lt (by omega : y < p)] at hxy
    · have hxy : ((x+y : ℕ) : ZMod p) = ↑(0 : ℕ) := by push_cast; rw [e]; ring
      have hd := (ZMod.natCast_eq_natCast_iff _ _ _).mp hxy
      change (x+y)%p = 0%p at hd
      have := hp.eq_two_or_odd
      rw [Nat.mod_eq_of_lt (by omega : x+y < p),Nat.zero_mod] at hd
      omega
  refine ⟨N,(R.image f)ᶜ,?_,?_⟩
  · rw [card_compl,ZMod.card,he]; omega
  intro n hn hs
  rw [mem_compl]
  intro hin
  obtain ⟨i,hi,eq⟩ := mem_image.mp hin
  obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
  apply hN n hn i (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm _ hs
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow]
  exact eq.symm

private theorem sieve (k : ℕ) : ∃ (m N : ℕ) (T : Finset (ZMod m)),
    0 < m ∧ Nat.Coprime 2 m ∧ (k+2)*T.card ≤ 2*m ∧
    ∀ n ≥ N, n ∈ S → ((8*n+1 : ℕ) : ZMod m) ∈ T := by
  induction k with
  | zero => exact ⟨1,0,univ,by decide,by decide,by simp,fun _ _ _ => mem_univ _⟩
  | succ k ih =>
    obtain ⟨m,N,T,hm,hc,ht,hT⟩ := ih
    obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (m+3)
    obtain ⟨L,U,hu,hU⟩ := sieve_prime prime (by omega)
    have cop := (Nat.coprime_of_lt_prime hm.ne' (by omega : m < p) prime).symm
    let e := ZMod.chineseRemainder cop
    refine ⟨m*p,max N L,(T ×ˢ U).image e.symm,Nat.mul_pos hm prime.pos,
      hc.mul_right (Nat.coprime_of_lt_prime (by decide : 2 ≠ 0) (by omega) prime).symm,?_,?_⟩
    · rw [card_image_of_injective _ e.symm.injective,card_product]
      have h1 : (k+1+2)*U.card ≤ (k+2)*p := by nlinarith
      nlinarith only [Nat.mul_le_mul_left T.card h1,Nat.mul_le_mul_right p ht]
    intro n hn hs
    apply mem_image.mpr
    refine ⟨e ((8*n+1 : ℕ) : ZMod (m*p)),?_,e.symm_apply_apply _⟩
    rw [map_natCast,mem_product]
    exact ⟨hT n (by omega) hs,hU n (by omega) hs⟩

open scoped Classical

/-- Count all exceptions below X, including those with a square discriminant. -/
noncomputable def exceptions (X : ℕ) := ((range X).filter (· ∈ S)).card

theorem sparse (k : ℕ) : ∃ L : ℕ, ∀ X ≥ L, k * exceptions X ≤ X := by
  obtain ⟨m,N,T,hm,hc,ht,hT⟩ := sieve (4*k)
  have h8 : Nat.Coprime m 8 := ((hc.mul_left hc).mul_left hc).symm
  refine ⟨2*k*(N+T.card),?_⟩
  intro X hx
  let B := (range X).filter (fun n => N ≤ n ∧ n ∈ S)
  have sub : (range X).filter (· ∈ S) ⊆ range N ∪ B := by
    intro n hn
    obtain ⟨h,h'⟩ := mem_filter.mp hn
    exact mem_union.mpr ((lt_or_ge n N).imp mem_range.mpr fun hN => mem_filter.mpr ⟨h,hN,h'⟩)
  have bd : exceptions X ≤ N+B.card := by
    have := (card_le_card sub).trans (card_union_le _ _)
    rwa [card_range] at this
  have count : B.card ≤ T.card*(X/m+1) := by
    rw [← card_range (X/m+1), ← card_product]
    apply card_le_card_of_injOn (fun i => (((8*i+1 : ℕ) : ZMod m), i/m))
    · intro i hi
      obtain ⟨hi,hN,hs⟩ := mem_filter.mp hi
      exact mem_product.mpr ⟨hT i hN hs,mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp hi).le))⟩
    intro i _ j _ eq
    obtain ⟨h1,h2⟩ := Prod.mk.inj eq
    have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
    have he := Nat.ModEq.cancel_left_of_coprime h8 (hh.add_right_cancel' 1)
    change i%m = j%m at he
    have ei := Nat.mod_add_div i m
    rw [he,h2,Nat.mod_add_div] at ei
    exact ei.symm
  have h1 : 2*k*T.card ≤ m := by nlinarith
  have h2 := (Nat.mul_le_mul_right (X/m) h1).trans (Nat.mul_div_le X m)
  nlinarith only [Nat.mul_le_mul_left k (bd.trans (Nat.add_le_add_left count N)),hx,h2]

open Filter Topology

theorem density_zero :
    Tendsto (fun X : ℕ => (exceptions X : ℝ) / X) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  obtain ⟨L,hL⟩ := sparse k
  filter_upwards [eventually_ge_atTop L,eventually_gt_atTop 0] with X hX hx
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  have he : 1 < (k : ℝ)*ε := (div_lt_iff₀ hε).mp hk
  have hk' : (0 : ℝ) < k := lt_trans (by positivity) hk
  have bound : (k : ℝ)*exceptions X ≤ X := by exact_mod_cast hL X hX
  apply (div_lt_iff₀ (by positivity : (0:ℝ) < X)).mpr
  apply lt_of_mul_lt_mul_left _ hk'.le
  nlinarith [mul_lt_mul_of_pos_right he (by positivity : (0:ℝ) < X)]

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
private lemma gap {r t q : ℕ} (ht : r.sqrt+1+60*q ≤ 2*t) (hq : 2 ≤ q) :
    2*q*(M r (t+3))^2 ≤ (2*q+1)*(M r t)^2 := by
  have he := Nat.lt_succ_sqrt' r
  have x : 120*q*t ≤ M r t := by
    have hh := Nat.mul_le_mul_right (2*t) ht
    have hr := Nat.mul_le_mul_left (r.sqrt+1) (show r.sqrt+1 ≤ 2*t by omega)
    unfold M
    apply Nat.le_sub_of_add_le
    nlinarith only [he,hh,hr]
  have y : M r (t+3) ≤ M r t + 25*t := by
    unfold M
    rw [show 4*(t+3)^2 = 4*t^2 + 24*t + 36 by ring]
    omega
  have h1 : 9*q*(25*t) ≤ 2*M r t := by nlinarith [Nat.zero_le (q*t)]
  have h2 : 4*(25*t) ≤ M r t := by nlinarith [Nat.mul_le_mul_right t hq]
  have h3 : 2*q*(25*t) * (2*M r t + 25*t) ≤ (M r t)^2 := by
    nlinarith only [Nat.mul_le_mul_right (2*M r t + 25*t) h1,
      Nat.mul_le_mul_left (M r t) h2]
  nlinarith only [h3,Nat.mul_le_mul_left (2*q) (Nat.pow_le_pow_left y 2)]

private lemma monoM (r : ℕ) {x y : ℕ} (h : x ≤ y) : M r x ≤ M r y := by
  unfold M; gcongr

/-- Bracket n before choosing which of t, t+1 and t+2 to use. -/
private lemma locate {r c n T : ℕ} (k : ℕ)
    (lo : 2*(c*M r (T+2))^2 ≤ n)
    (hi : n < 2*(c*M r (T+k+3))^2) :
    ∃ t, T ≤ t ∧ t ≤ T+k ∧
      2*(c*M r (t+2))^2 ≤ n ∧ n < 2*(c*M r (t+3))^2 := by
  induction k with
  | zero => exact ⟨_,le_rfl,le_rfl,lo,hi⟩
  | succ k ih =>
    by_cases h : n < 2*(c*M r (T+k+3))^2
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

private lemma cover_window {n p r q s T K B : ℕ} (ho : Odd r)
    (e : 8*n+1 = p^2*r) (hq : q.Prime) (hne : q ≠ 2) (hs : (2*s)^2 ≡ r [MOD q])
    (start : r.sqrt+1+60*q ≤ 2*T) (hq2 : q^2 < B)
    (bd : ∀ i ≤ T+K+3, M r i ≤ B)
    (hu : 2*M r (T+2) ≤ M r (T+K+3))
    (large : 8*(B*M r (T+2))^2 ≤ n) : n ∉ S := by
  let D := M r (T+2)
  let L := 2*(q*D)^2
  have tr : r < 4*T^2 := by
    nlinarith only [Nat.lt_succ_sqrt' r,
      Nat.pow_le_pow_left (show r.sqrt+1 ≤ 2*T by omega) 2]
  have d0 : 0 < D := by
    unfold D M
    have := Nat.pow_le_pow_left (show T ≤ T+2 by omega) 2
    omega
  have hqp := hq.pos
  have hl : 0 < L := by unfold L; positivity
  change 8*(B*D)^2 ≤ n at large
  have hL : L ≤ n := by
    have hqB : q ≤ B := by nlinarith
    unfold L
    exact le_trans (by gcongr; decide : 2*(q*D)^2 ≤ 8*(B*D)^2) large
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
  have ha : B ≤ 2^a*q := by
    by_contra! h
    have hh := Nat.mul_le_mul_right D h.le
    have he := Nat.pow_le_pow_left hh 2
    nlinarith only [high,large,he]
  have hsmall : q < 2^a := Nat.lt_of_mul_lt_mul_right (by
    rw [← pow_two]; exact hq2.trans_le ha)
  have l : 2*(2^a*q*D)^2 ≤ n := by nlinarith only [low]
  have u : n < 2*(2^a*q*M r (T+K+3))^2 := by
    nlinarith only [high,Nat.pow_le_pow_left (Nat.mul_le_mul_left (2^a*q) hu) 2]
  obtain ⟨t,ht,ht',lo,hi⟩ := locate (T := T) K l u
  change T ≤ t at ht
  change t ≤ T+K at ht'
  have htr := tr.trans_le (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left ht 2))
  obtain ⟨i,hi1,hi2,hc⟩ := avoid hq hne (show r ≤ 4*t^2 by omega)
  have hr' : r < 4*i^2 := by have := Nat.pow_le_pow_left hi1 2; omega
  apply use_moduli e hq hne ho hs hc hr' hsmall ((bd i (by omega)).trans ha)
  · apply le_trans _ lo
    have := monoM r hi2
    gcongr
  · have step := gap (show r.sqrt+1+60*q ≤ 2*t by omega) hq.two_le
    apply le_trans _ (Nat.mul_le_mul_left (2*q+1)
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left (2^a*q) (monoM r hi1)) 2))
    nlinarith only [Nat.mul_le_mul_left q hi.le, Nat.mul_le_mul_left ((2^a*q)^2) step]

/-- The multiplier need not be prime and may share factors with r. -/
theorem polynomial {n p r : ℕ} (hr : 5 < r) (ho : Odd r)
    (e : 8*n+1 = p^2*r) (large : 2^77*r^4 ≤ n) : n ∉ S := by
  obtain ⟨q,s,hq,hne,hb,hs⟩ := smallFactor hr ho
  have hqp := hq.pos
  have hs2 : 2 ≤ r.sqrt := Nat.le_sqrt.mpr (by omega)
  let T := 192*r.sqrt
  let D := M r (T+2)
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
  have hq2 : q^2 < 2^19*r := by nlinarith [Nat.pow_le_pow_left hb 2,Nat.sqrt_le r]
  have hu : 2*D ≤ M r (T+96*r.sqrt+3) := by
    unfold D M T
    unfold T at tr
    have h1 : r ≤ 4*(192*r.sqrt+2)^2 := by nlinarith [Nat.zero_le r.sqrt]
    have h2 : r ≤ 4*(192*r.sqrt+96*r.sqrt+3)^2 := by nlinarith [Nat.zero_le r.sqrt]
    nlinarith [Nat.sub_add_cancel h1,Nat.sub_add_cancel h2,Nat.zero_le r.sqrt]
  apply cover_window (T := T) (K := 96*r.sqrt) ho e hq hne hs (by unfold T; omega) hq2 bd hu
  exact le_trans (by gcongr : 8*(2^19*r*D)^2 ≤ 8*(2^19*r*(2^18*r))^2)
    (by rw [show 8*(2^19*r*(2^18*r))^2 = 2^77*r^4 by ring]; exact large)

/-- Start the modulus search just above √r/2. For a small auxiliary prime
this replaces the fourth power of the cofactor by a quadratic bound. -/
theorem near_square {n p r q s : ℕ} (ho : Odd r) (e : 8*n+1 = p^2*r)
    (hq : q.Prime) (hne : q ≠ 2) (hs : (2*s)^2 ≡ r [MOD q])
    (small : q ≤ r.sqrt) (large : 2^67*q^4*r^2 ≤ n) : n ∉ S := by
  let T := r.sqrt/2 + 1 + 32*q
  let B := 2^16*q*r.sqrt
  have qp := hq.two_le
  have start : r.sqrt+1+60*q ≤ 2*T := by unfold T; omega
  have hq2 : q^2 < B := by
    unfold B
    nlinarith [Nat.mul_le_mul_left q small]
  have bd (i : ℕ) (hi : i ≤ T+64*q+3) : M r i ≤ B := by
    have bound : 2*i ≤ r.sqrt + 196*q := by unfold T at hi; omega
    have sq := Nat.pow_le_pow_left bound 2
    unfold M B
    apply Nat.sub_le_iff_le_add.mpr
    nlinarith only [sq,Nat.sqrt_le r,Nat.mul_le_mul_left q small,Nat.zero_le (q*r.sqrt)]
  have hu : 2*M r (T+2) ≤ M r (T+64*q+3) := by
    have h : r.sqrt+1 ≤ 2*(T+2) := by omega
    have h1 : r ≤ 4*(T+2)^2 := by nlinarith [Nat.pow_le_pow_left h 2,Nat.lt_succ_sqrt' r]
    have h2 : r ≤ 4*(T+64*q+3)^2 := by apply h1.trans; gcongr <;> omega
    have ht : 2*(T+2) ≤ r.sqrt+128*q+2 := by unfold T; omega
    unfold M
    nlinarith only [Nat.sub_add_cancel h1,Nat.sub_add_cancel h2,
      Nat.pow_le_pow_left ht 2,Nat.sqrt_le r,
      Nat.mul_le_mul_right (128*q+2) h, Nat.zero_le q,Nat.zero_le (q^2)]
  apply cover_window (T := T) (K := 64*q) ho e hq hne hs start hq2 bd hu
  calc
    _ ≤ 8*(B*B)^2 := by have := bd (T+2) (by omega); gcongr
    _ = 2^67*q^4*(r.sqrt^2)^2 := by unfold B; ring
    _ ≤ _ := le_trans (by gcongr; simpa [pow_two] using Nat.sqrt_le r) large

/-- The earlier quartic cofactor threshold never applies to cubes. -/
theorem cube {n p q s : ℕ} (e : 8*n+1 = p^3)
    (hq : q.Prime) (hne : q ≠ 2) (hs : (2*s)^2 ≡ p [MOD q])
    (large : 2^70*q^4 < p) : n ∉ S := by
  have ho : Odd p := by
    have h : Odd (p^3) := by rw [← e]; exact ⟨4*n,by omega⟩
    exact (Nat.odd_pow_iff (by decide : 3 ≠ 0)).mp h
  have small : q ≤ p.sqrt := Nat.le_sqrt.mpr (by
    have h := Nat.pow_le_pow_right hq.pos (by decide : 2 ≤ 4)
    rw [← pow_two]
    omega)
  apply near_square (p := p) ho (by rw [e,pow_succ]) hq hne hs small
  have hp : 0 < p := by omega
  have h := Nat.mul_lt_mul_of_pos_right large (by positivity : 0 < p^2)
  rw [show p*p^2 = p^3 by ring,← e,show 2^70*q^4*p^2 = 8*(2^67*q^4*p^2) by ring] at h
  omega

/-- The threshold is independent of the multiplier p, which need not be prime. -/
theorem eventual (r : ℕ) (hr : 5 < r) (ho : Odd r) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℕ, 8*n+1 = p^2*r → n ∉ S := by
  exact ⟨2^77*r^4,fun _ hn _ e => polynomial hr ho e hn⟩

/-- Uniform finiteness for any bounded family of large-square cofactors. -/
theorem finite_bounded (R : ℕ) :
    Set.Finite {n ∈ S | ∃ p r : ℕ, 5 < r ∧ r ≤ R ∧ 8*n+1 = p^2*r} := by
  have aux (r : ℕ) : Set.Finite {n ∈ S | 5 < r ∧ ∃ p : ℕ, 8*n+1 = p^2*r} := by
    by_cases h : 5 < r ∧ Odd r
    · obtain ⟨N,hN⟩ := eventual r h.1 h.2
      apply (Set.finite_lt_nat N).subset
      rintro n ⟨hn,_,p,e⟩
      exact lt_of_not_ge fun le => hN n le p e hn
    · apply Set.finite_empty.subset
      rintro n ⟨_,hr,p,e⟩
      apply h.elim
      refine ⟨hr,?_⟩
      have hh : Odd (p^2*r) := by rw [← e]; exact ⟨4*n,by ring⟩
      exact (Nat.odd_mul.mp hh).2
  apply ((Set.finite_le_nat R).biUnion (fun r _ => aux r)).subset
  rintro n ⟨hn,p,r,hr,hle,e⟩
  exact Set.mem_biUnion hle ⟨hn,hr,p,e⟩

/-! Explicit bounds from mixed odd moduli. A list covers one complete
binary scale. Each row gives the exponents of 2, q and r, with a
further mandatory factor q supplying divisor sum capacity. -/
private def size (q r : ℕ) (u : ℕ × ℕ × ℕ) :=
  2^u.1 * ((q^u.2.1*r^u.2.2)*q)

private lemma extendPractical {d r : ℕ} (hd : IsPractical d) (hr : 0 < r)
    (bound : r ≤ d) (j : ℕ) : IsPractical (d*r^j) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ,← mul_assoc]
    have h : d*r^j ≤ ∑ i ∈ (d*r^j).divisors, i :=
      Finset.single_le_sum (f := id) (by simp) (Nat.mem_divisors_self _ ih.1.ne')
    apply pracMul ih hr
    have := Nat.mul_le_mul_left d (Nat.one_le_pow j r hr)
    omega

private theorem grid {q r n t : ℕ} (hq : 1 < q) (hr : 0 < r)
    (odd : Nat.Coprime 2 (q*r)) (ht : t.Coprime (q*r))
    (he : 8*n+1 ≡ t^2 [MOD q*r]) (big : (q*r)^2 ≤ n)
    (row : ℕ → ℕ × ℕ × ℕ) (count : ℕ)
    (start : 0 < size q r (row 0))
    (finish : size q r (row count) = 2*size q r (row 0))
    (steps : ∀ i : Fin count, q < 2^(row i.val).1 ∧ r ≤ 2^(row i.val).1 ∧
       2*q*(size q r (row (i.val+1)))^2 ≤ (2*q+1)*(size q r (row i.val))^2)
    (large : 2*(size q r (row 0))^2 ≤ n) : n ∉ S := by
  let L := 2*(size q r (row 0))^2
  have lp : 0 < L := by unfold L; positivity
  let a := Nat.log 4 (n/L)
  have low : 4^a*L ≤ n := (Nat.le_div_iff_mul_le lp).mp (Nat.pow_log_le_self _ (by
    have := (Nat.le_div_iff_mul_le lp).mpr (show 1*L ≤ n by simpa [L])
    omega))
  have high : n < 4^(a+1)*L :=
    (Nat.div_lt_iff_lt_mul lp).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 4) _)
  let D (i : ℕ) := 2^a*size q r (row i)
  have id4 : (4:ℕ)^a = (2^a)^2 := by rw [← pow_mul,mul_comm,pow_mul]; rfl
  unfold L at low high
  rw [pow_succ,id4] at high
  rw [id4] at low
  have ends : n < 2*(D count)^2 := by unfold D; rw [finish]; nlinarith only [high]
  have cross : ∀ i ≤ count, n < 2*(D i)^2 →
      ∃ j < count, 2*(D j)^2 ≤ n ∧ n < 2*(D (j+1))^2 := by
    intro i
    induction i with
    | zero => unfold D; intro _ h; nlinarith only [h,low]
    | succ i ih =>
      intro hi h
      by_cases c : n < 2*(D i)^2
      · exact ih (by omega) c
      · exact ⟨i,hi,le_of_not_gt c,h⟩
  obtain ⟨i,hi,l,u⟩ := cross count le_rfl ends
  obtain ⟨qsmall,rsmall,step⟩ := steps ⟨i,hi⟩
  have up : q*n ≤ (2*q+1)*(D i)^2 := by
    change 2*q*(size q r (row (i+1)))^2 ≤ (2*q+1)*(size q r (row i))^2 at step
    unfold D at *
    nlinarith only [Nat.mul_le_mul_left q u.le,Nat.mul_le_mul_left ((2^a)^2) step]
  let x := a+(row i).1
  let y := (row i).2.1
  let z := (row i).2.2
  have exp : 2^(row i).1 ≤ 2^x := Nat.pow_le_pow_right (by decide) (by unfold x; omega)
  have qx := lt_of_lt_of_le qsmall exp
  have rx := le_trans rsmall exp
  have eq : D i = 2^x*((q^y*r^z)*q) := by unfold D size x y z; rw [pow_add]; ring
  rw [eq] at up l
  have hqr : 1 < q*r := by nlinarith
  have hmod : 0 < q*r := by omega
  have bd : (t%(q*r))^2 ≤ 8*n+1 := by
    have := Nat.pow_le_pow_left (Nat.mod_lt t hmod).le 2
    omega
  obtain ⟨w,hw⟩ := (Nat.modEq_iff_dvd' bd).mp (((Nat.mod_modEq t (q*r)).pow 2).trans he.symm)
  have er : 8*n+1 = (t%(q*r))^2 + (q*r)*w := by omega
  have unit : Nat.Coprime (t%(q*r)) (q*r) := by
    unfold Nat.Coprime
    rw [← Nat.gcd_rec,Nat.gcd_comm]
    exact ht
  obtain ⟨k,hk⟩ := root (n := n) hqr odd unit er (p := 1) (by simp) (y+z)
  have div : q^y*r^z*q ∣ (q*r)^(y+z+1) := by
    rw [show q^y*r^z*q = q^(y+1)*r^z by rw [pow_succ]; ring,mul_pow]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
  have co := (odd.pow_right (y+z+1)).of_dvd_right div
  have prac : IsPractical (2^x*((q^y*r^z)*q)) := by
    rw [show 2^x*((q^y*r^z)*q) = 2^x*q^(y+1)*r^z by rw [pow_succ]; ring]
    have first := extendPractical (twoPrac x) (by omega : 0 < q) qx.le (y+1)
    apply extendPractical first (by omega)
    have := Nat.mul_le_mul_left (2^x) (Nat.one_le_pow (y+1) q (by omega))
    omega
  exact coverBase hq co (by positivity) qx prac (by nlinarith only [Nat.mul_le_mul_left q l])
    up ⟨k,hk.of_dvd div⟩

private def grid143Rows : List (ℕ × ℕ × ℕ) := [
  (48,0,0), (30,2,3), (12,4,6), (15,1,8), (34,3,1), (37,0,3),
  (19,2,6), (17,9,0), (41,1,1), (23,3,4), (26,0,6), (8,2,9),
  (27,4,2), (30,1,4), (12,3,7), (15,0,9), (34,2,2), (16,4,5),
  (19,1,7), (38,3,0), (41,0,2), (23,2,5), (5,4,8), (8,1,10),
  (27,3,3), (30,0,5), (12,2,8), (31,4,1), (34,1,3), (16,3,6),
  (19,0,8), (38,2,1), (20,4,4), (23,1,6), (5,3,9), (8,0,11),
  (27,2,4), (9,4,7), (12,1,9), (31,3,2), (34,0,4), (16,2,7),
  (35,4,0), (38,1,2), (20,3,5), (23,0,7), (5,2,10), (24,4,3),
  (27,1,5), (9,3,8), (49,0,0)]

theorem grid143 {n t : ℕ} (ht : t.Coprime 143)
    (he : 8*n+1 ≡ t^2 [MOD 143]) (large : 2*(2^48*11)^2 ≤ n) : n ∉ S := by
  apply grid (q := 11) (r := 13) (by decide) (by decide) (by decide) ht he
    (le_trans (by decide +kernel) large)
    (fun i => grid143Rows[i]?.getD (0,0,0)) 50
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact large

#print axioms grid143

private def grid11Rows : List (ℕ × ℕ × ℕ) := [
  (129,0,0), (46,24,0), (91,11,0), (8,35,0), (53,22,0), (98,9,0),
  (15,33,0), (60,20,0), (105,7,0), (22,31,0), (67,18,0), (112,5,0),
  (29,29,0), (74,16,0), (119,3,0), (36,27,0), (81,14,0), (126,1,0),
  (43,25,0), (88,12,0), (5,36,0), (50,23,0), (95,10,0), (12,34,0),
  (57,21,0), (102,8,0), (19,32,0), (64,19,0), (109,6,0), (26,30,0),
  (71,17,0), (116,4,0), (33,28,0), (78,15,0), (123,2,0), (40,26,0),
  (85,13,0), (130,0,0)]

theorem grid11 {n t : ℕ} (ht : t.Coprime 11)
    (he : 8*n+1 ≡ t^2 [MOD 11]) (large : 2*(2^129*11)^2 ≤ n) : n ∉ S := by
  apply grid (q := 11) (r := 1) (by decide) (by decide) (by decide) ht he
    (le_trans (by decide +kernel) large)
    (fun i => grid11Rows[i]?.getD (0,0,0)) 37
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact large

#print axioms grid11

#print axioms polynomial
#print axioms near_square
#print axioms cube
end A373443Coverage
