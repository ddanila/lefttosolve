import PrefixTrap

/-! Consecutive signed rounding errors in the reduced prefix lattice. -/
namespace ErrorPair263
open Filter Topology Finset Joint263 PrefixScale263 ReducedSeries263 PrefixTrap263
  OMA.R_Erdos263_erdos_263_parts_i_R2

def cancel (b : ℕ → ℕ) (i : ℕ) := Nat.gcd (b i * P b i + D b i) (b i * D b i)
def err (b : ℕ → ℕ) (q i : ℕ) : ℤ :=
  ((b i : ℤ)-1)*guess b q i - (q : ℤ)*D b i

def member (d a c x y : ℤ) : Prop :=
  ∃ t m n : ℤ, x = a*t + d*m ∧ y = c*t + d*n

theorem collinear {d a c x y r s : ℤ} (h : member d a c x y)
    (j : member d a c r s) (small : |x*s-y*r| < d) : x*s = y*r := by
  obtain ⟨t,m,n,rfl,rfl⟩ := h
  obtain ⟨u,p,l,rfl,rfl⟩ := j
  apply sub_eq_zero.mp
  by_contra ne
  apply (not_le.mpr small)
  apply Int.le_of_dvd (abs_pos.mpr ne)
  have aux : ∀ z : ℤ, d ∣ z → d ∣ |z| := by
    intro z h
    rcases le_total 0 z with p|p
    · rwa [abs_of_nonneg p]
    rw [abs_of_nonpos p]
    exact dvd_neg.mpr h
  exact aux _ ⟨a*t*l+m*c*u+d*m*l-c*t*p-n*a*u-d*n*p, by ring⟩

variable {b u v g U : ℕ → ℕ} (hb : ∀ i, 0 < b i)

include hb in
theorem update (i : ℕ) :
    cancel b i * D b (i+1) = b i * D b i ∧
    cancel b i * P b (i+1) = b i * P b i + D b i := by
  obtain ⟨dp,_,e⟩ := reduced hb i
  obtain ⟨dn,co,f⟩ := reduced hb (i+1)
  have link : (b i * P b i + D b i)*D b (i+1) = b i * D b i * P b (i+1) := by
    have bp : (b i:ℝ) ≠ 0 := by exact_mod_cast (hb i).ne'
    have h : ((b i:ℝ) * P b i + D b i)*D b (i+1) = b i * (D b i:ℝ) * P b (i+1) := by
      rw [e,f,sum_range_succ]
      field_simp
    exact_mod_cast h
  obtain ⟨k,hk⟩ := co.symm.dvd_of_dvd_mul_right
    (show D b (i+1) ∣ b i * D b i * P b (i+1) by rw [← link]; exact dvd_mul_left _ _)
  have hp : b i * P b i + D b i = k * P b (i+1) := by
    apply Nat.eq_of_mul_eq_mul_right dn
    rw [link,hk]
    ring
  have eq : cancel b i = k := by
    unfold cancel
    rw [hp,hk,mul_comm (D b (i+1)),Nat.gcd_mul_left,show (P b (i+1)).gcd _ = 1 from co,mul_one]
  rw [eq,hp,hk,mul_comm k (D b (i+1))]
  exact ⟨rfl,rfl⟩

variable (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) (o : Orbit b u v g U)
include hb lim o

theorem consecutive : ∀ᶠ i in atTop,
    cancel b i * guess b (v 0) (i+1) + v 0*D b i = b i * guess b (v 0) i := by
  have ev := recover hb lim o
  filter_upwards [ev, (tendsto_add_atTop_nat 1).eventually ev] with i h j
  rw [h.1,j.1]
  obtain ⟨hd,hp⟩ := update hb i
  have e := (normalize hb o i).1
  have f := (normalize hb o (i+1)).1
  zify at hd hp e f ⊢
  linear_combination (cancel b i:ℤ)*f - (b i:ℤ)*e + (u 0:ℤ)*hd - (v 0:ℤ)*hp

theorem pair : ∀ᶠ i in atTop,
    member (D b i) ((b i:ℤ)-1) ((b i:ℤ)*(b (i+1)-1 : ℤ))
      (err b (v 0) i) (cancel b i * err b (v 0) (i+1)) ∧
    (b i:ℤ)^2 * err b (v 0) i = (cancel b i:ℤ) *
      (((b i:ℤ)^2-b i+1-b (i+1))*guess b (v 0) (i+1) + err b (v 0) (i+1)) := by
  filter_upwards [consecutive hb lim o] with i e
  have hd := (update hb i).1
  zify at hd e
  unfold err
  constructor
  · refine ⟨guess b (v 0) i,-(v 0:ℤ),-(v 0:ℤ)*(b (i+1)-1+(b i:ℤ)),by ring,?_⟩
    linear_combination ((b (i+1):ℤ)-1)*e - (v 0:ℤ)*hd
  linear_combination -((b i:ℤ)^2-b i)*e + (v 0:ℤ)*hd

theorem displacement : ∀ᶠ i in atTop,
    err b (v 0) i ≠ 0 ∧
    (err b (v 0) i:ℝ) = (rate b i-1)*guess b (v 0) i := by
  filter_upwards [recover hb lim o,o.escape.eventually (eventually_gt_atTop 1)] with i hi big
  obtain ⟨_,hu,hv,_⟩ := normalize hb o i
  have hp := Nat.pos_of_mul_pos_right (show 0 < H b (u 0) (v 0) i*v i by
    rw [hv]; exact Nat.mul_pos (o.data 0).2.1 (reduced hb i).1)
  unfold err
  rw [hi.1,← hu,← Nat.cast_mul,← hv]
  constructor
  · intro eq
    have t : (b i-1)*u i = v i := by
      apply Nat.eq_of_mul_eq_mul_left hp
      rw [mul_left_comm]
      have := hb i
      exact_mod_cast (show (((b i-1:ℕ):ℤ))*(H b (u 0) (v 0) i * u i : ℕ) =
        (H b (u 0) (v 0) i * v i : ℕ) by rw [Nat.cast_sub this]; exact sub_eq_zero.mp eq)
    have d : u i ∣ v i := ⟨b i-1, by rw [mul_comm,t]⟩
    exact big.ne (Nat.eq_one_of_dvd_one ((o.data i).1 ▸ Nat.dvd_gcd (dvd_refl _) d)).symm
  have step : (b i:ℝ)*u i = v i + (g i:ℝ)*u (i+1) := by exact_mod_cast (o.move i).2.1
  rw [o.ru] at step
  push_cast
  linear_combination (H b (u 0) (v 0) i:ℝ)*step

omit hb lim o in
private theorem estimate {r s z q d B K : ℝ} (zp : 0 < z) (bp : 4 ≤ B)
    (kp : 0 ≤ K) (qp : 0 < q) (rp0 : 0 ≤ r) (cap : r < 2)
    (tiny : |r-1| < 1 / (4*(K+1)*q)) (next : |s-1| < 1 / (4*(K+1)*q))
    (link : B*z = q*d + r*z) :
    K*max |(r-1)*z| |(s-1)*(r*z)| *B < d := by
  have pos : 0 < 4*(K+1)*q := by positivity
  have one : 4*K*q*|r-1| < 1 := by
    linarith [(lt_div_iff₀ pos).mp tiny, mul_nonneg qp.le (abs_nonneg (r-1))]
  have two : 4*K*q*|s-1| < 1 := by
    linarith [(lt_div_iff₀ pos).mp next, mul_nonneg qp.le (abs_nonneg (s-1))]
  have low : B*z ≤ 2*q*d := by nlinarith
  apply lt_of_mul_lt_mul_left _ qp.le
  rw [max_def]
  split
  · rw [abs_mul,abs_mul,abs_of_pos zp]
    have rp : |r| ≤ 2 := by rw [abs_of_nonneg rp0]; exact cap.le
    have t := mul_le_mul_of_nonneg_left rp (show 0 ≤ K*q*|s-1| by positivity)
    linarith [mul_lt_mul_of_pos_right (show 2*(K*q*|s-1| *|r|) < 1 by linarith)
      (show 0 < B*z by nlinarith)]
  rw [abs_mul,abs_of_pos zp]
  linarith [mul_lt_mul_of_pos_right one (show 0 < B*z by nlinarith),show 0 < B*z by nlinarith]

theorem tinyPair (K : ℕ) : ∀ᶠ i in atTop,
    (K:ℝ)*max |(err b (v 0) i:ℝ)| |(((cancel b i:ℤ)*err b (v 0) (i+1):ℤ):ℝ)| *
      b i < D b i := by
  have qp : (0:ℝ) < v 0 := by exact_mod_cast (o.data 0).2.1
  have ev := Metric.tendsto_nhds.mp o.limit _ (show 0 < 1 / (4*((K:ℝ)+1)*v 0) by positivity)
  have both := (displacement hb lim o).and ev
  filter_upwards [both,(tendsto_add_atTop_nat 1).eventually both,consecutive hb lim o,
    (CenterDivisor263.large hb lim).eventually (eventually_ge_atTop 4),
    o.limit.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num))] with i h j e bi cap
  have a := h.1.2
  have c := j.1.2
  have t := a
  unfold err at t
  push_cast at t
  have link : (b i:ℝ)*guess b (v 0) i = (v 0:ℝ)*D b i + rate b i*guess b (v 0) i := by
    linarith
  have l : (cancel b i:ℝ)*guess b (v 0) (i+1) = rate b i*guess b (v 0) i := by
    have r : (cancel b i:ℝ)*guess b (v 0) (i+1) + (v 0:ℝ)*D b i = (b i:ℝ)*guess b (v 0) i := by
      exact_mod_cast e
    linarith
  rw [Int.cast_mul,Int.cast_natCast,a,c,mul_left_comm (cancel b i:ℝ),l]
  have zp : (0:ℝ) < guess b (v 0) i := by unfold guess; positivity
  have rp : 0 ≤ rate b i := by
    apply nonneg_of_mul_nonneg_left _ zp
    rw [← l]; positivity
  exact estimate zp (by exact_mod_cast bi) (by positivity) qp rp cap
    (by simpa only [Real.dist_eq] using h.2) (by simpa only [Real.dist_eq] using j.2) link

/-- The same signed error must serve both edges, even on growing windows. -/
def fits (b : ℕ → ℕ) (K : ℕ) (e : ℕ → ℤ) (i : ℕ) : Prop :=
  e i ≠ 0 ∧ e (i+1) ≠ 0 ∧
  member (D b i) ((b i:ℤ)-1) ((b i:ℤ)*(b (i+1)-1 : ℤ)) (e i) (cancel b i * e (i+1)) ∧
  (K:ℝ)*max |(e i:ℝ)| |(((cancel b i:ℤ)*e (i+1):ℤ):ℝ)| * b i < D b i

omit o in
theorem overlap (K : ℕ) (often : ∃ᶠ i in atTop, ∃ n : ℕ,
    ¬ ∃ e : ℕ → ℤ, ∀ j, i ≤ j → j < i+n → fits b K e j) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨u,v,g,U,h⟩ := Joint263.necessary b hb lim rat
  have ev := displacement hb lim h
  have all : ∀ᶠ i in atTop, fits b K (err b (v 0)) i := by
    filter_upwards [ev,(tendsto_add_atTop_nat 1).eventually ev,pair hb lim h,tinyPair hb lim h K]
      with i a c m s
    exact ⟨a.1,c.1,m.1,s⟩
  obtain ⟨N,t⟩ := eventually_atTop.1 all
  apply often
  filter_upwards [eventually_ge_atTop N] with i hi
  rintro ⟨n,bad⟩
  exact bad ⟨err b (v 0),fun j hj _ => t j (hi.trans hj)⟩

def separated (b : ℕ → ℕ) (K i : ℕ) : Prop :=
  ∀ x y : ℤ, x ≠ 0 → y ≠ 0 →
    member (D b i) ((b i:ℤ)-1) ((b i:ℤ)*(b (i+1)-1 : ℤ)) x y →
    (D b i:ℝ) ≤ (K:ℝ)*max |(x:ℝ)| |(y:ℝ)| *b i

omit o in
theorem irrational (K : ℕ) (often : ∃ᶠ i in atTop, separated b K i) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨u,v,g,U,h⟩ := Joint263.necessary b hb lim rat
  have ev := displacement hb lim h
  apply often
  filter_upwards [ev,(tendsto_add_atTop_nat 1).eventually ev,pair hb lim h,tinyPair hb lim h K]
    with i a c m s
  intro sep
  have cp := Nat.pos_of_mul_pos_right (show 0 < cancel b i * D b (i+1) by
    rw [(update hb i).1]; exact Nat.mul_pos (hb i) (reduced hb i).1)
  exact s.not_ge (sep _ _ a.1 (mul_ne_zero (by exact_mod_cast cp.ne') c.1) m.1)

#print axioms collinear
#print axioms update
#print axioms consecutive
#print axioms pair
#print axioms displacement
#print axioms tinyPair
#print axioms overlap
#print axioms irrational
end ErrorPair263
