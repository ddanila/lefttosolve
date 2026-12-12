import OMAReductions.R_oeis_a384537_R1_H3_R1

/-!
For p^a q² with a odd, the two-digit equation alone forces a small
positive discriminant gap D. Write P=p^((a-1)/2)=pt. Then tM=4b+D,
where M is odd, and 2M is a known quadratic in D modulo P. The quotient
cannot vanish by parity. This bounds P by a polynomial in a and p.
The finite check enumerates D and that single residue class of 2M,
recovering b and q by division.
-/
namespace DavisTwo

set_option maxHeartbeats 1200000 in
private theorem extract {p a t P b q : ℤ} (hp : 2 ≤ p) (ha : 3 ≤ a)
    (ht : 1 ≤ t) (hP : P = p*t) (hb : a < b) (hq : b ≤ q) (hq' : q < b^2)
    (eq : p*P^2*q^2 = p*b^4+a*b^3+q*b+2) :
    ∃ D M : ℤ, 0 < D ∧ 0 < M ∧
      M + 8*p^2*b^2 + 4*a*p*b = 8*p^2*P*q + a^2 ∧
      t*M = 4*b+D ∧ p^2*D ≤ a^3+32*p ∧
      p*D*M ≤ 4*(a^3+32*p)+p*D^2 := by
  have hp0 : 0 < p := by omega
  have hPp : p ≤ P := by nlinarith
  have hP0 : 0 < P := by omega
  have hb0 : 0 < b := by omega
  have hq0 : 0 < q := by omega
  have ratio : 2*P ≤ 3*b := by
    by_contra! h
    have low : p*(3*b)^2*b^2 ≤ p*(2*P)^2*q^2 := by gcongr
    have up : p*P^2*q^2 < (p+1)*b^4 := by
      linarith only [eq,mul_le_mul_of_nonneg_right (show a+1 ≤ b by omega)
        (show 0 ≤ b^3 by positivity),mul_le_mul_of_nonneg_right (show q+1 ≤ b^2 by omega) hb0.le,
        show 2 < b by omega]
    linarith only [up,low,mul_le_mul_of_nonneg_right hp (show 0 ≤ b^4 by positivity),
      show 0 ≤ b^4 by positivity]
  have hPb : P ≤ 2*b := by omega
  let C := a^2*t
  let X := 4*(2*p*P^2*q-b)
  let Y := 8*p*P*b^2+4*a*P*b-C
  let D := X-Y
  let M := 8*p^2*P*q+a^2-8*p^2*b^2-4*a*p*b
  have hC : 0 < C := by unfold C; positivity
  have hCC : C ≤ a*P*b := calc
    _ = a*t*a := by unfold C; ring
    _ ≤ a*P*b := by gcongr; nlinarith
  have hy : 8*p*P*b^2 ≤ Y := by unfold Y; linarith
  have hx : 0 < X := by
    have : 1 < 2*p*P^2 := by nlinarith [show 1 ≤ P^2 by nlinarith]
    unfold X
    nlinarith [mul_lt_mul_of_pos_right this hq0]
  have ident : D*(X+Y) = 16*b^2+128*p*P^2+8*a*P*b*C-C^2 := by
    dsimp [D,X,Y,C]
    linear_combination 64*p*P^2*eq - 16*a^2*P*b^2*hP
  have hD : 0 < D := by
    have pos : 0 < D*(X+Y) := by
      nlinarith only [ident,mul_le_mul_of_nonneg_right hCC hC.le, sq_pos_of_pos hC,
        sq_nonneg b,show 0 ≤ p*P^2 by positivity]
    exact pos_of_mul_pos_left pos (by linarith [show 0 ≤ p*P*b^2 by positivity])
  have hm : t*M = 4*b+D := by unfold M D X Y C; rw [hP]; ring
  have hM : 0 < M := pos_of_mul_pos_right (by rw [hm]; omega : 0 < t*M) (by omega)
  have strong : 3*p^2*b*D ≤ 2*(a^3+32*p)*P := by
    have lo := mul_le_mul_of_nonneg_left (show 16*p*P*b^2 ≤ X+Y by
      unfold D at hD; linarith) hD.le
    have absorb : 16*b^2 ≤ 4*p*P*b^2*D := calc
      _ = 4*2*2*b^2*1 := by ring
      _ ≤ _ := by gcongr <;> omega
    have aux : 3*p*P*b^2*D ≤ 32*p*P^2+2*a*P*b*C := by
      linarith only [lo,absorb,ident,sq_nonneg C]
    apply le_of_mul_le_mul_left _ (show 0 < P*b by positivity)
    have he : p*a*P*b*C = a^3*P^2*b := by unfold C; rw [hP]; ring
    linarith only [he,mul_le_mul_of_nonneg_left aux hp0.le,
      mul_le_mul_of_nonneg_left (hPp.trans hPb) (show 0 ≤ p*P^2 by positivity)]
  refine ⟨D,M,hD,hM,by unfold M; ring,hm,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hb0
    linarith only [strong,mul_le_mul_of_nonneg_left ratio (show 0 ≤ a^3+32*p by positivity)]
  · apply le_of_mul_le_mul_left _ (show 0 < p*t by positivity)
    have u := congrArg (fun z : ℤ => p^2*D*z) hm
    have v := mul_le_mul_of_nonneg_right ht (show 0 ≤ p^2*D^2 by positivity)
    have bd : p^2*b*D ≤ (a^3+32*p)*P := by linarith [show 0 ≤ p^2*b*D by positivity]
    rw [hP] at bd
    linarith only [bd,u,v]

private theorem parity {p t a M D q : ℤ}
    (hpt : Odd p ∧ Odd t ∨ p = 2 ∧ Even t) (ha : Odd a) (hm : Odd M) :
    16*p^2*q-p*t*M^2+2*p*M*D-2*a*M ≠ 0 := by
  intro h
  rcases hpt with ⟨hp,ht⟩ | ⟨rfl,⟨u,hu⟩⟩
  · have hodd := (hp.mul ht).mul (hm.pow (n := 2))
    obtain ⟨v,hv⟩ := hodd
    have := show 2*v+1 = 2*(8*p^2*q+p*M*D-a*M) by linarith
    omega
  · obtain ⟨v,hv⟩ := ha.mul hm
    rw [hu] at h
    have := show 2*v+1 = 2*(16*q-u*M^2+M*D) by linarith
    omega

set_option maxHeartbeats 800000 in
private theorem residue {p a t P b q M D : ℤ} (hp : 2 ≤ p) (ha : 3 ≤ a)
    (ht : 1 ≤ t) (hP : P = p*t) (hpt : Odd p ∧ Odd t ∨ p = 2 ∧ (Even t ∨ t = 1))
    (hao : Odd a) (hD : 0 < D) (hM : 0 < M)
    (em : M+8*p^2*b^2+4*a*p*b = 8*p^2*P*q+a^2)
    (eb : t*M = 4*b+D) (bd : p^2*D ≤ a^3+32*p)
    (bm : p*D*M ≤ 4*(a^3+32*p)+p*D^2) :
    P ≤ 16*(a^3+32*p)^2 ∧ D % 4 = a*a*t % 4 ∧
    (2*M+p*p*D*D) % P = (2*a*p*D+2*a*a) % P := by
  let K := 16*p^2*q-p*t*M^2+2*p*M*D-2*a*M
  have hk : 2*M + p*p*D*D - (2*a*p*D+2*a*a) = P*K := by
    unfold K
    rw [hP] at em ⊢
    linear_combination 2*em + (p^2*(t*M-D+4*b)+2*a*p)*eb
  have md : M = a*a+4*(2*p^2*P*q-2*p^2*b^2-a*p*b) := by linarith
  refine ⟨?_,?_,?_⟩
  · let B := a^3+32*p
    have hab : a ≤ B := by unfold B; nlinarith [show 1 ≤ a^2 by nlinarith]
    have hB : 3 ≤ B := by omega
    by_cases h : p = 2 ∧ t = 1
    · change P ≤ 16*B^2
      rw [hP,h.1,h.2]
      nlinarith
    have ho : Odd M := by
      obtain ⟨u,hu⟩ := hao.mul hao
      exact ⟨u+2*(2*p^2*P*q-2*p^2*b^2-a*p*b),by linarith⟩
    have hne : K ≠ 0 := by
      apply parity _ hao ho
      rcases hpt with u | ⟨u,v⟩
      · exact Or.inl u
      exact Or.inr ⟨u,v.resolve_right (fun w => h ⟨u,w⟩)⟩
    have hd : p*D ≤ 2*B := by
      unfold B
      nlinarith [mul_le_mul_of_nonneg_right (show p ≤ p^2 by nlinarith) hD.le]
    have hm : M ≤ 6*B := by
      by_contra! h
      have hh : D ≤ 2*B := by nlinarith
      have j : M > 4*B+D := by omega
      change p*D*M ≤ 4*B+p*D^2 at bm
      linarith only [bm,mul_lt_mul_of_pos_left j (show 0 < p*D by positivity),
        mul_le_mul_of_nonneg_right (show 1 ≤ p*D by nlinarith) (show 0 ≤ B by omega)]
    have u : 2*M+p*p*D*D ≤ 16*B^2 := by nlinarith [show (p*D)^2 ≤ (2*B)^2 by gcongr]
    have v : 2*a*p*D+2*a*a ≤ 16*B^2 := by
      nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ a by omega)]
    have hP0 : 0 < P := by nlinarith
    change P ≤ 16*B^2
    rcases lt_or_gt_of_ne hne with h | h
    · linarith only [hk,v,mul_le_mul_of_nonneg_left (show K ≤ -1 by omega) hP0.le,
        show 0 ≤ 2*M+p*p*D*D by positivity]
    · linarith only [hk,u,mul_le_mul_of_nonneg_left (show 1 ≤ K by omega) hP0.le,
        show 0 ≤ 2*a*p*D+2*a*a by positivity]
  · have : D = a*a*t+4*(t*(2*p^2*P*q-2*p^2*b^2-a*p*b)-b) := by rw [md] at eb; linarith
    omega
  · rw [show 2*M+p*p*D*D = (2*a*p*D+2*a*a)+P*K by linarith only [hk]]
    simp

private theorem grows (p i n : ℕ) (hp : 2 ≤ p) (hn : 6 ≤ n)
    (hi : n ≤ i) (base : 16*((3+2*n)^3+32*(3+2*n)^2)^2 < p^(n+1)) :
    16*((3+2*i)^3+32*(3+2*i)^2)^2 < p^(i+1) := by
  induction i, hi using Nat.le_induction with
  | base => exact base
  | succ i hi ih =>
    rw [pow_succ p (i+1)]
    refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_left ih (show 0 < 2 by decide) |>.trans_le
      (show 2*p^(i+1) ≤ p^(i+1)*p by rw [mul_comm]; gcongr))
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 6 ≤ i by omega)
    rw [hj]
    ring_nf
    omega

private theorem limits {p i a : ℕ} (hp : 2 ≤ p) (hi : a = 3+2*i)
    (hpa : p < max 25 (a^2)) (h : p^(i+1) ≤ 16*(a^3+32*p)^2)
    (hp2 : p^2 ≤ 2*(a^3+32*p)) : i < 48 ∧ p < 128 := by
  have large (hi6 : 6 ≤ i) : p^(i+1) ≤ 16*((3+2*i)^3+32*(3+2*i)^2)^2 := by
    have hu : p ≤ a^2 := by
      have : 25 ≤ a^2 := by nlinarith
      omega
    rw [← hi]
    exact h.trans (by gcongr)
  constructor
  · by_contra! h48
    have h0 := Nat.pow_le_pow_left hp (48+1)
    exact (not_lt_of_ge (large (by omega))) (grows p i 48 hp (by decide) h48
      (lt_of_lt_of_le (by decide) h0))
  · by_contra! h128
    have hi6 : 6 ≤ i := by
      by_contra! hh
      have hh' := Nat.pow_le_pow_left (show a ≤ 13 by omega) 3
      nlinarith
    have h0 := Nat.pow_le_pow_left h128 (6+1)
    exact (not_lt_of_ge (large hi6)) (grows p i 6 hp le_rfl hi6
      (lt_of_lt_of_le (by decide) h0))

def allN (f : ℕ → Bool) : ℕ → Bool := Nat.rec true (fun i r => f i && r)

def leaf (p a t P D n : ℕ) : Bool :=
  let m := n / 2
  let b := (t*m-D)/4
  let q := (m+8*p*p*b*b+4*a*p*b-a*a)/(8*p*p*P)
  !(a < b && b ≤ q && p*P^2*q^2 == p*b^4+a*b^3+q*b+2)

def test (p a t P B D : ℕ) : Bool :=
  let M := 2*(4*B/(p*D)+D)
  let r := (2*a*p*D+2*a*a+P-(p*p*D*D)%P)%P
  if r > M then true else allN (fun j => leaf p a t P D (r+j*P)) (M/P+1)

def scan (p a : ℕ) : Bool :=
  let t := p^((a-3)/2)
  let P := p*t
  let B := a^3+32*p
  let s := a*a*t%4
  allN (fun i => test p a t P B (4*i+s)) (B/(4*p*p)+1)

def ok (p i : ℕ) : Bool :=
  let a := 3+2*i
  let B := a^3+32*p
  p^(i+1) > 16*B^2 || p*p > 2*B || p ≥ max 25 (a^2) || scan p a

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem big : allN (fun i => allN (fun j => ok (3+j) i) 125) 48 = true := by decide +kernel

private theorem useAll {f : ℕ → Bool} {n : ℕ} (h : allN f n = true)
    (i : ℕ) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (f n && allN f n) = true at h
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact hl
    exact ih hr lt

private theorem extend {f : ℕ → Bool} {m n : ℕ} (h : ∀ i < m, f i = true)
    (hh : allN (fun j => f (m+j)) n = true) : ∀ i < m+n, f i = true := by
  intro i hi
  by_cases lt : i < m
  · exact h i lt
  simpa only [Nat.add_sub_of_le (by omega : m ≤ i)] using useAll hh (i-m) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two22 : ∀ i < 22, ok 2 i = true := by
  exact useAll (n := 22) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two26 : ∀ i < 26, ok 2 i = true := by
  exact extend (n := 4) two22 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two29 : ∀ i < 29, ok 2 i = true := by
  exact extend (n := 3) two26 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two31 : ∀ i < 31, ok 2 i = true := by
  exact extend (n := 2) two29 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two33 : ∀ i < 33, ok 2 i = true := by
  exact extend (n := 2) two31 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two34 : ∀ i < 34, ok 2 i = true := by
  exact extend (n := 1) two33 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two35 : ∀ i < 35, ok 2 i = true := by
  exact extend (n := 1) two34 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two36 : ∀ i < 36, ok 2 i = true := by
  exact extend (n := 1) two35 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two37 : ∀ i < 37, ok 2 i = true := by
  exact extend (n := 1) two36 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two38 : ∀ i < 38, ok 2 i = true := by
  exact extend (n := 1) two37 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two39 : ∀ i < 39, ok 2 i = true := by
  exact extend (n := 1) two38 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two40 : ∀ i < 40, ok 2 i = true := by
  exact extend (n := 1) two39 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two41 : ∀ i < 41, ok 2 i = true := by
  exact extend (n := 1) two40 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two42 : ∀ i < 42, ok 2 i = true := by
  exact extend (n := 1) two41 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two43 : ∀ i < 43, ok 2 i = true := by
  exact extend (n := 1) two42 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two44 : ∀ i < 44, ok 2 i = true := by
  exact extend (n := 1) two43 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two45 : ∀ i < 45, ok 2 i = true := by
  exact extend (n := 1) two44 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two46 : ∀ i < 46, ok 2 i = true := by
  exact extend (n := 1) two45 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two47 : ∀ i < 47, ok 2 i = true := by
  exact extend (n := 1) two46 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two48 : ∀ i < 48, ok 2 i = true := by
  exact extend (n := 1) two47 (by decide +kernel)

private theorem residue_eq {x y z P : ℕ} (hP : 0 < P) (h : (x+y)%P = z%P) :
    (z+P-y%P)%P = x%P := by
  have he : z+P-y%P+y%P = z+P := Nat.sub_add_cancel (by have := Nat.mod_lt y hP; omega)
  have heq : (z+P-y%P+y%P)%P = (x+y)%P := by rw [he,h]; simp
  rw [Nat.add_mod,Nat.add_mod x y, Nat.mod_mod] at heq
  have hu := Nat.mod_lt (z+P-y%P) hP
  have hv := Nat.mod_lt x hP
  have hw := Nat.mod_lt y hP
  generalize (z+P-y%P)%P = u at *
  generalize x%P = v at *
  generalize y%P = w at *
  have split (j : ℕ) (hj : j < P) :
      (j+w)%P = if j+w < P then j+w else j+w-P := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [split u hu,split v hv] at heq
  split_ifs at heq <;> omega

private theorem tested (p i : ℕ) (hp : 2 ≤ p) (hu : p < 128) (hi : i < 48) :
    ok p i = true := by
  by_cases h : p = 2
  · rw [h]; exact two48 i hi
  simpa only [Nat.add_sub_of_le (show 3 ≤ p by omega)] using
    useAll (useAll big i hi) (p-3) (by omega)

set_option maxHeartbeats 1000000 in
private theorem finish {p a t P i b q D M : ℕ} (hp : 2 ≤ p) (hi : a = 3+2*i)
    (hpa : p < max 25 (a^2)) (ht : t = p^i) (hP : P = p*t)
    (hb : a < b) (hq : b ≤ q) (hD : 0 < D)
    (em : M+8*p^2*b^2+4*a*p*b = 8*p^2*P*q+a^2)
    (eb : t*M = 4*b+D) (bd : p^2*D ≤ a^3+32*p)
    (bm : p*D*M ≤ 4*(a^3+32*p)+p*D^2)
    (hlim : P ≤ 16*(a^3+32*p)^2) (hd4 : D % 4 = a*a*t % 4)
    (hmod : (2*M+p*p*D*D) % P = (2*a*p*D+2*a*a) % P)
    (eq : p*P^2*q^2 = p*b^4+a*b^3+q*b+2) : False := by
  have hpi : p^(i+1) = P := by rw [pow_succ',hP,ht]
  have hP0 : 0 < P := by rw [← hpi]; positivity
  have hp2 : p^2 ≤ 2*(a^3+32*p) :=
    by have h := (Nat.le_mul_of_pos_right _ hD).trans bd; omega
  obtain ⟨il,pl⟩ := limits hp hi hpa (hpi.le.trans hlim) hp2
  have good := tested p i hp pl il
  have hcheck : scan p a = true := by
    simpa [ok,← hi,hpi,not_lt.mpr hlim,show ¬ 2*(a^3+32*p) < p*p by rw [← pow_two]; exact not_lt.mpr hp2,
      not_le.mpr hpa] using good
  let B := a^3+32*p
  have ed : D = 4*(D/4)+a*a*t%4 := by omega
  have idl : D/4 < B/(4*p*p)+1 := by
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    unfold B
    linarith only [bd,Nat.mul_le_mul_right (p^2) (show 4*(D/4) ≤ D by omega)]
  unfold scan at hcheck
  simp only [show (a-3)/2=i by omega, ← ht, ← hP] at hcheck
  have testD := useAll hcheck (D/4) idl
  rw [← ed] at testD
  let L := 2*(4*B/(p*D)+D)
  have hl : 2*M ≤ L := by
    have hu : M-D ≤ 4*B/(p*D) := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      by_cases h : D ≤ M
      · unfold B
        linarith only [bm,congrArg (fun z : ℕ => z*(p*D)) (Nat.sub_add_cancel h)]
      simp [Nat.sub_eq_zero_of_le (by omega : M ≤ D)]
    unfold L
    omega
  have hr := residue_eq hP0 hmod
  unfold test at testD
  rw [hr,if_neg (not_lt.mpr ((Nat.mod_le (2*M) P).trans hl))] at testD
  have trial := useAll testD (2*M/P) (Nat.lt_succ_of_le (Nat.div_le_div_right hl))
  rw [mul_comm (2*M/P),Nat.mod_add_div] at trial
  have h1 : (t*M-D)/4=b := by omega
  have h2 : (M+8*p*p*b*b+4*a*p*b-a*a)/(8*p*p*P) = q := by
    rw [show M+8*p*p*b*b+4*a*p*b = 8*p*p*P*q+a*a by linarith only [em],
      Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by positivity)]
  simp [leaf,Nat.mul_div_cancel_left _ (by decide : 0 < 2),h1,h2,hb,hq,eq] at trial

set_option maxHeartbeats 800000 in
theorem solve : OMA.R_oeis_a384537_R1_H3_R1.H1 := by
  intro p q a b c hp _ _ ha ho _ hpa _ hb hq hq' _ e _
  let i := (a-3)/2
  let t := p^i
  let P := p*t
  have hp2 := hp.two_le
  have hi : a = 3+2*i := by unfold i; omega
  have ht : 1 ≤ t := Nat.one_le_pow _ _ hp.pos
  have pow : p^a = p*P^2 := by
    conv => lhs; rw [hi]
    dsimp only [P,t]
    rw [mul_pow,← pow_mul,← pow_add,← pow_succ']
    rw [show 3+2*i = 2+i*2+1 by omega]
  have eq : p*P^2*q^2 = p*b^4+a*b^3+q*b+2 := by rw [← pow,e]; ring
  obtain ⟨D,M,hD,hM,em,eb,bd,bm⟩ :=
    extract (p := p) (a := a) (t := t) (P := P) (b := b) (q := q)
      (by omega) (by omega) (by omega) (by simp [P]) (by omega)
      (by omega) (by exact_mod_cast hq') (by exact_mod_cast eq)
  have parity' : Odd (p:ℤ) ∧ Odd (t:ℤ) ∨ (p:ℤ) = 2 ∧ (Even (t:ℤ) ∨ (t:ℤ) = 1) := by
    rcases hp.eq_two_or_odd' with h|h
    · right
      refine ⟨by omega,?_⟩
      unfold t
      rw [h]
      cases i with
      | zero => simp
      | succ j => left; rw [pow_succ,Nat.cast_mul]; exact ⟨↑(2^j:ℕ),by simp; ring⟩
    · have hodd : Odd (p:ℤ) := by exact_mod_cast h
      left
      exact ⟨hodd, by unfold t; rw [Nat.cast_pow]; exact hodd.pow⟩
  have haodd : Odd (a:ℤ) := ⟨(a:ℤ)/2,by omega⟩
  obtain ⟨hl,hd4,hmod⟩ := residue (p := p) (a := a) (t := t) (P := P) (b := b) (q := q)
    (by omega) (by omega) (by omega) (by simp [P]) parity' haodd hD hM em eb bd bm
  lift D to ℕ using hD.le
  lift M to ℕ using hM.le
  exact finish (t := t) (P := P) (D := D) (M := M) hp2 hi hpa rfl rfl hb hq (by omega)
    (by exact_mod_cast em) (by exact_mod_cast eb) (by exact_mod_cast bd)
    (by exact_mod_cast bm) (by exact_mod_cast hl) (by exact_mod_cast hd4)
    (by exact_mod_cast hmod) eq

end DavisTwo

theorem OMA.solution : OMA.R_oeis_a384537_R1_H3_R1.H1 := DavisTwo.solve
