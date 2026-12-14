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

private lemma capacity {q a : ℕ} (hq : 1 < q) (hc : Nat.Coprime 2 q) (ha : q ≤ a)
    (b : ℕ) : (2*q+1)*(2^a*q^(b+1)) ≤ q * (∑ i ∈ (2^a*q^(b+1)).divisors, i) := by
  rw [Nat.Coprime.sum_divisors_mul (hc.pow a (b+1))]
  have h2 : (∑ i ∈ (2^a).divisors, i) = 2^(a+1)-1 := by
    rw [Nat.sum_divisors_prime_pow (by norm_num)]
    simpa using geom_sum_mul_of_one_le (R := ℕ) (by omega : 1 ≤ 2) (a+1)
  have he : q^b+q^(b+1) ≤ ∑ i ∈ (q^(b+1)).divisors, i := by
    have ne : q^b ≠ q^(b+1) := (pow_lt_pow_right₀ hq (by omega : b < b+1)).ne
    have sub : ({q^b,q^(b+1)} : Finset ℕ) ⊆ (q^(b+1)).divisors := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      apply Nat.mem_divisors.mpr
      refine ⟨?_,by positivity⟩
      rcases hi with rfl|rfl
      · exact pow_dvd_pow _ (by omega)
      · exact dvd_rfl
    simpa [ne] using Finset.sum_le_sum_of_subset (f := id) sub
  rw [h2]
  apply le_trans _ (Nat.mul_le_mul_left q (Nat.mul_le_mul_left _ he))
  have ht := Nat.lt_pow_self (n := a) (by decide : 1 < 2)
  have g : (2*q+1)*2^a ≤ (2^(a+1)-1)*(q+1) := by
    rw [pow_succ]
    have e : 2^a*2-1+1 = 2^a*2 := by omega
    nlinarith [congrArg (fun z => z*(q+1)) e]
  rw [pow_succ q]
  nlinarith only [Nat.mul_le_mul_right (q^b*q) g]

private lemma cover {q a b n : ℕ} (hq : 1 < q) (hc : Nat.Coprime 2 q) (ha : q ≤ a)
    (lo : 2*q*(2^a*q^(b+1))^2 ≤ q*n) (hi : q*n ≤ (2*q+1)*(2^a*q^(b+1))^2)
    (root : ∃ k, n ≡ k*(2*k-1) [MOD q^(b+1)]) : n ∉ S := by
  obtain ⟨k,hk,h⟩ := iterate_lift n _ (bounded_base (by positivity) root) a
  let d := 2^a*q^(b+1)
  have hd := base_practical hq ha (b+1)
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
  have cap := capacity hq hc ha b
  have bd : t ≤ ∑ i ∈ d.divisors, i := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q*d by unfold d; positivity)
    change q*n ≤ (2*q+1)*d^2 at hi
    change (2*q+1)*d ≤ q*(∑ i ∈ d.divisors, i) at cap
    nlinarith only [Nat.mul_le_mul_left q he,hi,Nat.mul_le_mul_right d cap]
  intro hs
  exact hs.2 ⟨d*t,k,pracMul hd ht0 (bd.trans (Nat.le_succ _)),by omega⟩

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
  have h2 : Nat.Coprime 2 m := hc.pow_right _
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

/-- The threshold is independent of the multiplier p, which need not be prime. -/
theorem eventual (r : ℕ) (hr : 5 < r) (ho : Odd r) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℕ, 8*n+1 = p^2*r → n ∉ S := by
  let q := r-4
  have hq : 1 < q := by unfold q; omega
  have hc : Nat.Coprime 2 q := by
    rw [Nat.coprime_two_left]
    obtain ⟨k,hk⟩ := ho
    exact ⟨k-2,by unfold q; omega⟩
  obtain ⟨N,hN⟩ := scales hq hc
  refine ⟨N,?_⟩
  intro n hn p e
  obtain ⟨a,b,ha,l,u⟩ := hN n hn
  rw [show r = q+4 by unfold q; omega] at e
  exact cover hq hc ha l u (root hq hc hc (l := 1) (by ring) e b)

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

end A373443Coverage

namespace A373443Coverage
open OMA.S_oeis_a373443 Finset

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

end A373443Coverage
