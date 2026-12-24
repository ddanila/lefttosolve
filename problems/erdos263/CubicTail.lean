import OriginCubic
import Density

/-! Exact cubic tails versus supercubic escape under normalized slowdown. -/
namespace CubicTail263
open Filter Topology ReducedSeries263 Orbit263 OriginSignal263 OriginGrowth263
open OriginGrid263
open Plateau263 (D E)
open Finset

def C (b : ℕ → ℕ) (i : ℕ) := ∏ j ∈ range i, Density263.shared b j
noncomputable def scale (b : ℕ → ℕ) (i : ℕ) := scaledPrefix b i / (i:ℝ)^3

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))

include hb in
theorem weight (i : ℕ) : repetition b i = C b i ∧ 0 < C b i ∧ C b i ≤ C b (i+1) := by
  have lp : 0 < (range i).lcm b := Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr (fun x _ => (hb x).ne'))
  have eq : repetition b i = C b i := by
    unfold repetition
    rw [div_eq_iff (by positivity),← Density263.overlap b i,Nat.cast_mul]
    rfl
  have p := weightPos hb i
  rw [eq] at p
  refine ⟨eq,by exact_mod_cast p,?_⟩
  unfold C
  rw [prod_range_succ]
  exact Nat.le_mul_of_pos_right _ (Nat.gcd_pos_of_pos_left _ lp)

theorem newton {m k : ℕ} {a : ℤ} (w : ∀ i, m ≤ i → i < m+k → change X i = a) :
    6*(X (m+k):ℤ) = 6*X m+6*D X m*k+3*E X m*k*(k-1)+a*k*(k-1)*(k-2) := by
  suffices E X (m+k) = E X m+a*k ∧
      2*D X (m+k) = 2*D X m+2*E X m*k+a*k*(k-1) ∧
      6*(X (m+k):ℤ) = 6*X m+6*D X m*k+3*E X m*k*(k-1)+a*k*(k-1)*(k-2) from this.2.2
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨u,v,t⟩ := ih (fun i l r => w i l (by omega))
    have h := w (m+k) (by omega) (by omega)
    unfold change at h
    have e : D X (m+k+1) = D X (m+k)+E X (m+k) := by unfold E; ring
    have d : (X (m+k+1):ℤ) = X (m+k)+D X (m+k) := by unfold D; ring
    rw [← Nat.add_assoc]
    push_cast
    exact ⟨by linarith, by linarith, by linarith⟩

include o in
theorem cubicLimit {m : ℕ} {a : ℤ} (w : ∀ i ≥ m, change X i = a) :
    Tendsto (scale b) atTop (𝓝 ((a:ℝ)/(6*q))) := by
  have inf : Tendsto (fun i : ℕ => (i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have u := (tendsto_const_nhds (x := (1:ℝ))).div_atTop inf
  have z := (tendsto_const_nhds (x := (m:ℝ))).div_atTop inf
  have t := (tendsto_const_nhds (x := (1:ℝ))).sub z
  have qp := o.qp
  have v := ((((((t.mul (t.sub u)).mul (t.sub (u.const_mul 2))).const_mul (a:ℝ)).add
    (((t.mul (t.sub u)).mul u).const_mul (3*(E X m:ℝ)))).add
    ((t.mul (u.pow 2)).const_mul (6*(D X m:ℝ)))).add
    (((tendsto_const_nhds (x := (X m:ℝ))).sub o.zero).mul (u.pow 3) |>.const_mul 6)).div_const (6*(q:ℝ))
  norm_num at v
  apply v.congr'
  filter_upwards [eventually_ge_atTop m,eventually_gt_atTop 0] with i l hi
  have h := newton (k := i-m) (fun j hj _ => w j hj)
  rw [Nat.add_sub_of_le l] at h
  have r := congrArg (Int.cast : ℤ → ℝ) h
  push_cast [Nat.cast_sub l] at r
  rw [o.approx] at r
  unfold scale
  field_simp
  linarith

include o in
theorem escape (top : Tendsto (change X) atTop atTop) :
    Tendsto (scale b) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  obtain ⟨a,ha⟩ := exists_nat_gt (48*(q:ℝ)*B+48)
  obtain ⟨m,w⟩ := eventually_atTop.1 (top.eventually (eventually_ge_atTop (a:ℤ)))
  obtain ⟨j,mj,v⟩ := acceleration X o.jump m
  have ep (i : ℕ) (ji : j ≤ i) : 0 ≤ E X i := by
    induction i,ji using Nat.le_induction with
    | base => unfold E D; norm_num [Nat.add_assoc]; omega
    | succ i ji ih => have h := w i (by omega); unfold change at h; omega
  obtain ⟨s,js,u⟩ := o.jump 0 j
  have bound (k : ℕ) : (a:ℤ)*k ≤ E X (s+k) ∧ (a:ℤ)*k*(k-1) ≤ 2*D X (s+k) ∧
      (a:ℤ)*k*(k-1)*(k-2) ≤ 6*X (s+k) := by
    induction k with
    | zero =>
      have d : 0 ≤ D X s := by unfold D; omega
      simp only [Nat.cast_zero,Nat.add_zero,mul_zero,zero_mul]
      exact ⟨ep s js,by omega,by omega⟩
    | succ k ih =>
      rw [← Nat.add_assoc]
      have h := w (s+k) (by omega)
      unfold change at h
      have e : D X (s+k+1) = D X (s+k) + E X (s+k) := by unfold E; ring
      have d : (X (s+k+1):ℤ) = X (s+k)+D X (s+k) := by unfold D; ring
      push_cast
      exact ⟨by linarith, by linarith, by linarith⟩
  filter_upwards [eventually_ge_atTop (2*s+6),o.zero.eventually
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with i hi r
  let k := i-s
  have h := (bound k).2.2
  rw [show s+k = i by unfold k; omega] at h
  have c : (3:ℤ) ≤ k := by unfold k; omega
  have t : (i:ℤ)^3 ≤ 8*k*(k-1)*(k-2) := by
    have l : (i:ℤ) ≤ 2*((k:ℤ)-2) := by unfold k; omega
    nlinarith [pow_le_pow_left₀ (Int.natCast_nonneg i) l 3]
  have d : (a:ℤ)*i^3 ≤ 48*X i := by linarith [mul_le_mul_of_nonneg_left t (Int.natCast_nonneg a)]
  have z : (a:ℝ)*i^3 ≤ 48*X i := by exact_mod_cast d
  rw [o.approx] at z
  have ip : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  have qp := o.qp
  unfold scale
  apply (le_div_iff₀ (by positivity)).2
  apply le_of_mul_le_mul_left _ qp
  linarith [mul_lt_mul_of_pos_right ha (show (0:ℝ)<(i:ℝ)^3 by positivity),
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) ip 3]

include hb lim in
theorem necessary (rat : ¬ Irrational (∑' i, (1:ℝ) / b i))
    (slow : Tendsto (OriginCubic263.drop b) atTop (𝓝 0)) :
    ∃ q X G R, Data b q X G R ∧
      ((∃ m, 0 < E X m ∧ (∀ i ≥ m, E X i = E X m) ∧
        Tendsto (size b) atTop (𝓝 ((E X m:ℝ)/(2*q)))) ∨
      ((∀ᶠ i in atTop, 0 < change X i ∧ change X i ≤ change X (i+1)) ∧
        ((∃ m, 0 < change X m ∧ (∀ i ≥ m, change X i = change X m) ∧
          Tendsto (scale b) atTop (𝓝 ((change X m:ℝ)/(6*q)))) ∨
          (Tendsto (change X) atTop atTop ∧ Tendsto (scale b) atTop atTop)))) := by
  obtain ⟨k,Y,g,r,h⟩ := data b hb lim rat
  obtain ⟨z,e,t⟩ := OriginCubic263.monotone h hb lim slow
  refine ⟨k,Y,g,r,h,?_⟩
  rcases OriginCubic263.split h e (weightPos hb) t with ⟨m,w⟩|inc
  · exact Or.inl ⟨m,positive h w,w,OriginGrowth263.limit h w⟩
  have mon : ∀ᶠ i in atTop, 0 < change Y i ∧ change Y i ≤ change Y (i+1) := by
    filter_upwards [inc,t] with i u v
    have ip : 0 < change Y i := sub_pos.mpr u
    refine ⟨ip,?_⟩
    have l : (z i:ℝ) ≤ z (i+1) := by exact_mod_cast v
    rw [e,e] at l
    have c : repetition b i ≤ repetition b (i+1) := by
      rw [(weight hb i).1,(weight hb (i+1)).1]
      exact_mod_cast (weight hb i).2.2
    have a := (div_le_div_of_nonneg_left (by exact_mod_cast ip.le :
      (0:ℝ) ≤ change Y i) (weightPos hb i) c).trans l
    exact_mod_cast (div_le_div_iff_of_pos_right (weightPos hb (i+1))).mp a
  refine Or.inr ⟨mon,?_⟩
  by_cases bd : ∃ B : ℤ, ∀ᶠ i in atTop, change Y i ≤ B
  · obtain ⟨B,bd⟩ := bd
    obtain ⟨m,w⟩ := PlateauTail263.freeze ((mon.mono fun _ a => a.2).and bd)
    obtain ⟨j,mj,p⟩ := ((eventually_ge_atTop m).and mon).exists
    exact Or.inl ⟨m,(w j mj) ▸ p.1,w,cubicLimit h w⟩
  have top : Tendsto (change Y) atTop atTop := by
    obtain ⟨m,l⟩ := eventually_atTop.1 mon
    apply tendsto_atTop.2
    intro B
    have f : ∃ᶠ i in atTop, B < change Y i := fun no =>
      bd ⟨B,no.mono fun _ t => le_of_not_gt t⟩
    obtain ⟨j,mj,a⟩ := frequently_atTop.1 f m
    filter_upwards [eventually_ge_atTop j] with i ji
    induction i,ji using Nat.le_induction with
    | base => exact a.le
    | succ i ji ih => exact ih.trans (l i (by omega)).2
  exact Or.inr ⟨top,escape h top⟩

#print axioms weight
#print axioms newton
#print axioms cubicLimit
#print axioms escape
#print axioms necessary
end CubicTail263
