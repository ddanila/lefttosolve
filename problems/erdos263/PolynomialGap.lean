import InputGap

/-! Reconstruction for signed polynomials. Two lists of coefficients,
indexed from zero, encode the two sides without integer truncation. -/
namespace PolynomialGap263
open Finset Filter Joint263 Topology ReducedSeries263

def evalAt (d : ℕ) (f : ℕ → ℕ) (b : ℕ) := ∑ k ∈ range (d+1), f k*b^k
def weight (d : ℕ) (f : ℕ → ℕ) := ∑ k ∈ range (d+1), f k
def hom (d : ℕ) (f : ℕ → ℕ) (x y : ℕ) :=
  ∑ k ∈ range (d+1), f k*y^k*x^(d-k)

lemma liftSum {M : ℕ} (a c : ℕ → ℕ) (n : ℕ)
    (test : ∀ k < n, a k ≡ c k [MOD M]) :
    (∑ k ∈ range n, a k) ≡ ∑ k ∈ range n, c k [MOD M] := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    exact (ih (fun k hk => test k (by omega))).add (test _ (by omega))

lemma liftPoly {B x y M : ℕ} (e : B*x ≡ y [MOD M]) (d : ℕ) (f : ℕ → ℕ) :
    evalAt d f B*x^d ≡ hom d f x y [MOD M] := by
  unfold evalAt hom
  rw [sum_mul]
  apply liftSum
  intro k hk
  have z := ((e.pow k).mul_left (f k)).mul_right (x^(d-k))
  rw [mul_pow,← mul_assoc,mul_assoc (f k*B^k),← pow_add,Nat.add_sub_of_le (by omega : k ≤ d)] at z
  exact z

lemma size {x y T : ℕ} (hx : x ≤ T) (hy : y ≤ T) (d : ℕ) (f : ℕ → ℕ) :
    hom d f x y ≤ weight d f*T^d := by
  unfold hom weight
  rw [sum_mul]
  apply sum_le_sum
  intro k hk
  have l := mem_range.mp hk
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left hy _) (Nat.pow_le_pow_left hx _)).trans
    (by rw [← pow_add,Nat.add_sub_of_le (by omega : k ≤ d)])

/-- The reduced denominator of the second ratio is coprime to that
of the first. A polynomial in the first ratio cannot equal the second. -/
theorem bound {B C x y w z T M : ℕ} (d : ℕ) (f q : ℕ → ℕ)
    (first : B*x ≡ y [MOD M]) (second : C*w ≡ z [MOD M])
    (rel : C + evalAt d q B ≡ evalAt d f B [MOD M])
    (wx : w.Coprime x) (wz : w.Coprime z) (big : 1 < w)
    (hx : x ≤ T) (hy : y ≤ T) (hw : w ≤ T) (hz : z ≤ T) :
    M ≤ (1+weight d q+weight d f)*T^(d+1) := by
  have left := (second.mul_right (x^d)).add ((liftPoly first d q).mul_right w)
  have link := (rel.mul_right (x^d)).mul_right w
  rw [add_mul,add_mul,mul_right_comm C] at link
  have test := (left.symm.trans link).trans ((liftPoly first d f).mul_right w)
  by_contra! no
  have l : z*x^d + hom d q x y*w < M := by
    refine lt_of_le_of_lt ?_ no
    rw [add_mul,add_mul,one_mul,pow_succ]
    exact le_trans (Nat.add_le_add (by rw [mul_comm]; exact Nat.mul_le_mul (Nat.pow_le_pow_left hx d) hz)
      (by rw [← mul_assoc]; exact Nat.mul_le_mul (size hx hy d q) hw)) (Nat.le_add_right _ _)
  have r : hom d f x y*w < M := by
    refine lt_of_le_of_lt ?_ no
    rw [add_mul,pow_succ,← mul_assoc (weight d f)]
    exact (Nat.mul_le_mul (size hx hy d f) hw).trans (Nat.le_add_left _ _)
  have eq := test.eq_of_lt_of_lt l r
  have dv : w ∣ z*x^d := (Nat.dvd_add_left (dvd_mul_left _ _)).mp (eq ▸ dvd_mul_left _ _)
  exact big.ne (Nat.eq_one_of_dvd_one ((wz.mul_right (wx.pow_right d)) ▸
    Nat.dvd_gcd (dvd_refl _) dv)).symm

def G (g : ℕ → ℕ) (i : ℕ) := ∏ j ∈ range i, g j
def X (g u : ℕ → ℕ) (i : ℕ) := G g i*u i
def top (g u : ℕ → ℕ) (i : ℕ) := max (X g u i) (max (X g u (i+1)) (X g u (i+2)))

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

lemma gp (i : ℕ) : 0 < G g i := prod_pos fun j _ => (h.move j).1
lemma up (i : ℕ) : 0 < u i := Nat.pos_of_mul_pos_right (show 0 < u i*U i from h.flow.hp _)
lemma heights (i : ℕ) :
    u i ≤ top g u i ∧ g i*u (i+1) ≤ top g u i ∧ u (i+1) ≤ top g u i ∧
    g (i+1)*u (i+2) ≤ top g u i ∧ G g (i+1) ≤ top g u i := by
  have mul (j : ℕ) : g j*u (j+1) ≤ X g u (j+1) := by
    unfold X G
    rw [prod_range_succ,mul_assoc]
    exact Nat.le_mul_of_pos_left _ (gp h j)
  have low (j : ℕ) : u j ≤ X g u j := Nat.le_mul_of_pos_left _ (gp h j)
  have a := mul i
  have c : g (i+1)*u (i+2) ≤ X g u (i+2) := mul (i+1)
  have e := low i
  have f := low (i+1)
  have t : G g (i+1) ≤ X g u (i+1) := Nat.le_mul_of_pos_right _ (up h _)
  unfold top
  omega

lemma den (i : ℕ) : G g i*v i = v 0*∏ j ∈ range i, b j := by
  induction i with
  | zero => simp [G]
  | succ i ih =>
    rw [prod_range_succ,← mul_assoc,← ih,show G g (i+1) = G g i*g i from prod_range_succ _ _,
      mul_assoc,← (h.move i).2.2]
    ring

lemma congr (i M : ℕ) (dv : M ∣ v i) : b i*u i ≡ g i*u (i+1) [MOD M] := by
  rw [(h.move i).2.1]
  simpa using (Nat.modEq_zero_iff_dvd.mpr dv).add_right (g i*u (i+1))

theorem localGap {i M : ℕ} (d : ℕ) (f q : ℕ → ℕ)
    (large : 1 < u (i+1)) (a : M ∣ v i) (c : M ∣ v (i+1))
    (rel : b (i+1) + evalAt d q (b i) ≡ evalAt d f (b i) [MOD M]) :
    M ≤ (1+weight d q+weight d f)*top g u i^(d+1) := by
  obtain ⟨x,y,w,z,_⟩ := heights h i
  have cp : (u (i+1)).Coprime (g (i+1)*u (i+2)) := by
    apply Nat.eq_one_of_dvd_one
    let a := Nat.gcd (u (i+1)) (g (i+1)*u (i+2))
    have l : a ∣ u (i+1) := Nat.gcd_dvd_left _ _
    have r : a ∣ g (i+1)*u (i+2) := Nat.gcd_dvd_right _ _
    have t : a ∣ v (i+1) := (Nat.dvd_add_left r).mp
      ((h.move (i+1)).2.1 ▸ dvd_mul_of_dvd_right l (b (i+1)))
    exact (Nat.dvd_gcd l t).trans (show (u (i+1)).gcd (v (i+1)) ∣ 1 by rw [(h.data (i+1)).1.gcd_eq_one])
  exact bound d f q (congr h i M a) (congr h (i+1) M c) rel
    (OddCrossing263.adjacent h i).symm cp large x y w z

lemma small (k : ℕ) : ∀ᶠ i in atTop, top g u i^k < 2^i := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Horizon263.prefixSmall h (k*2))
  filter_upwards [eventually_gt_atTop N] with i late
  have t (j : ℕ) (lo : i ≤ j) (hi : j ≤ i+2) : X g u j^k < 2^i := by
    have e : X g u (j-1+1)^(k*2) < 2^(j-1) := hN (j-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j),pow_mul] at e
    have l := e.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j-1 ≤ i*2))
    rw [pow_mul] at l
    exact lt_of_not_ge fun bad => l.not_ge (Nat.pow_le_pow_left bad 2)
  unfold top
  rcases le_total (X g u i) (max (X g u (i+1)) (X g u (i+2))) with l|l
  · rw [max_eq_right l]
    rcases le_total (X g u (i+1)) (X g u (i+2)) with a|a
    · rw [max_eq_right a]; exact t _ (by omega) le_rfl
    rw [max_eq_left a]; exact t _ (by omega) (by omega)
  rw [max_eq_left l]; exact t _ le_rfl (by omega)

theorem prefixGap (d k : ℕ) :
    ∀ᶠ i in atTop, ∀ M : ℕ, M ∣ ∏ j ∈ range i, b j → ∀ f q : ℕ → ℕ,
      b (i+1)+evalAt d q (b i) ≡ evalAt d f (b i) [MOD M] →
      M^k < (1+weight d q+weight d f)^k * 2^i := by
  filter_upwards [small h ((d+2)*k),h.escape.eventually (eventually_gt_atTop 1) |>
    (tendsto_add_atTop_nat 1).eventually] with i sm big M dv f q rel
  let L := G g (i+1)
  let H := Nat.gcd M (Nat.gcd (v i) (v (i+1)))
  have a : M ∣ L*v i := by
    unfold L G
    rw [prod_range_succ,mul_right_comm,show (∏ j ∈ range i, g j)*v i = _ from den h i]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dv _) _
  have c : M ∣ L*v (i+1) := by
    unfold L
    rw [den h,prod_range_succ]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left dv _) _
  have mh : M ∣ L*H := by
    unfold H
    rw [← Nat.gcd_mul_left,← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_left _ _) (Nat.dvd_gcd a c)
  have bd := localGap h d f q big
    ((Nat.gcd_dvd_right M (Nat.gcd (v i) (v (i+1)))).trans (Nat.gcd_dvd_left (v i) (v (i+1))))
    ((Nat.gcd_dvd_right M (Nat.gcd (v i) (v (i+1)))).trans (Nat.gcd_dvd_right (v i) (v (i+1))))
    (rel.of_dvd (show H ∣ M from Nat.gcd_dvd_left _ _))
  have hp : 0 < H := Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_left _ (h.data i).2.1)
  have lt : L ≤ top g u i := (heights h i).2.2.2.2
  have le : M ≤ (1+weight d q+weight d f)*top g u i^(d+2) := calc
    _ ≤ L*H := Nat.le_of_dvd (Nat.mul_pos (gp h _) hp) mh
    _ ≤ top g u i*((1+weight d q+weight d f)*top g u i^(d+1)) := Nat.mul_le_mul lt bd
    _ = _ := by ring
  have t := Nat.pow_le_pow_left le k
  rw [mul_pow,← pow_mul] at t
  exact t.trans_lt (Nat.mul_lt_mul_of_pos_left sm (by positivity))

omit h in
theorem irrational (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) (d k : ℕ)
    (often : ∀ N : ℕ, ∃ i ≥ N, ∃ M : ℕ, M ∣ ∏ j ∈ range i, b j ∧
      ∃ f q : ℕ → ℕ, b (i+1)+evalAt d q (b i) ≡ evalAt d f (b i) [MOD M] ∧
      (1+weight d q+weight d f)^k * 2^i ≤ M^k) :
    Irrational (∑' i, (1:ℝ) / b i) := by
  by_contra rat
  obtain ⟨_,_,_,_,orb⟩ := Joint263.necessary b hb lim rat
  obtain ⟨N,hN⟩ := eventually_atTop.1 (prefixGap orb d k)
  obtain ⟨i,hi,M,dv,f,q,rel,le⟩ := often N
  exact le.not_gt (hN i hi M dv f q rel)

#print axioms bound
#print axioms localGap
#print axioms prefixGap
#print axioms irrational
end PolynomialGap263
