import EventGrowth

/-! A steep rise of absolute minors cannot persist at adjacent ratio one. -/
namespace EventBarrier263
open Filter Topology EventRank263 EventSpread263 EventGrowth263

variable {x : ℕ → ℤ}

lemma forbid (pos : ∀ i, 0 < x i)
    (esc : Tendsto (fun i => (x i:ℝ)) atTop atTop)
    (ratio : Tendsto (fun i => (x (i+1):ℝ)/x i) atTop (𝓝 1))
    (a : ℕ → ℤ) (r : ℕ) (bound : ∀ᶠ i in atTop, a i ≤ x i^r)
    (q : ℝ) (big : 1 < q) (pa : ∀ᶠ i in atTop, 0 < a i)
    (grow : ∀ᶠ i in atTop, q*a i ≤ (a (i+1):ℝ)) : False := by
  have t := ratio.pow (r+1)
  rw [one_pow] at t
  obtain ⟨n,h⟩ := eventually_atTop.1
    (pa.and (grow.and (bound.and (t.eventually (gt_mem_nhds big)))))
  let c := (a n:ℝ)/(x n:ℝ)^(r+1)
  have p (i : ℕ) : 0 < (x i:ℝ) := by exact_mod_cast pos i
  have pc : 0 < c := div_pos (by exact_mod_cast (h n le_rfl).1) (pow_pos (p n) _)
  have low (i : ℕ) (hi : n ≤ i) : c*(x i:ℝ)^(r+1) ≤ a i := by
    induction i, hi using Nat.le_induction with
    | base => exact (div_mul_cancel₀ _ (pow_pos (p n) (r+1)).ne').le
    | succ i hi ih =>
      have e : ((x (i+1):ℝ)/x i)^(r+1) < q := (h i hi).2.2.2
      rw [div_pow,div_lt_iff₀ (pow_pos (p i) _)] at e
      refine le_trans (mul_le_mul_of_nonneg_left e.le pc.le) ?_
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ q)).trans (h i hi).2.1
  obtain ⟨i,hi,e⟩ := ((eventually_ge_atTop n).and (esc.eventually
    (eventually_gt_atTop (1/c)))).exists
  have u : (a i:ℝ) ≤ (x i:ℝ)^r := by exact_mod_cast (h i hi).2.2.1
  have b := low i hi
  rw [pow_succ,← mul_assoc, mul_right_comm] at b
  have l := (div_lt_iff₀ pc).mp e
  nlinarith only [b,u,mul_lt_mul_of_pos_right l (pow_pos (p i) r)]

def steep (a b y : ℤ) := 2048*a+y ≤ 1024*b

lemma propagate {a b c y z : ℤ} (py : 0 < y) (pa : 0 ≤ a)
    (near : 2*z ≤ 3*y) (start : steep a b y)
    (err : 4194304*(b^2-a*c) ≤ y^2) : steep b c z := by
  unfold steep at *
  have pb : 0 < b := by omega
  have g : 4*a*z < 3*b*y := by
    nlinarith [mul_le_mul_of_nonneg_left near pa, mul_le_mul_of_nonneg_right start py.le,sq_pos_of_pos py]
  have e := mul_le_mul_of_nonneg_right start pb.le
  by_contra! no
  nlinarith only [g,e,err,mul_le_mul_of_nonneg_left no.le pa,
    mul_le_mul_of_nonneg_right (show y ≤ 1024*b by omega) py.le,
    sq_pos_of_pos py]

def small (x : ℕ → ℤ) (i : ℕ) := 1048576*(d x i)^2 ≤ x i

lemma sides (pos : ∀ i, 0 < x i)
    (esc : Tendsto (fun i => (x i:ℝ)) atTop atTop)
    (ratio : Tendsto (fun i => (x (i+1):ℝ)/x i) atTop (𝓝 1))
    (sd : ∀ᶠ i in atTop, small x i) :
    ∀ᶠ i in atTop, (steep |M x i| |M x (i+1)| (x (i+1)) →
      steep |M x (i+1)| |M x (i+2)| (x (i+2))) ∧
      (steep |M x (i+2)| |M x (i+1)| (x (i+1)) →
      steep |M x (i+1)| |M x i| (x i)) := by
  have near := (ratio.eventually (lt_mem_nhds (show (2:ℝ)/3 < 1 by norm_num))).and
    (ratio.eventually (gt_mem_nhds (show (1:ℝ) < 3/2 by norm_num)))
  have band : ∀ᶠ i in atTop, 2*x i ≤ 3*x (i+1) ∧ 2*x (i+1) ≤ 3*x i := by
    filter_upwards [near] with i h
    have p : 0 < (x i:ℝ) := by exact_mod_cast pos i
    have a := (lt_div_iff₀ p).mp h.1
    have b := (div_lt_iff₀ p).mp h.2
    exact_mod_cast (show 2*(x i:ℝ) ≤ 3*x (i+1) ∧ 2*(x (i+1):ℝ) ≤ 3*x i by
      constructor <;> linarith)
  filter_upwards [band,(tendsto_add_atTop_nat 1).eventually band,sd,
    esc.eventually (eventually_gt_atTop (2^54:ℝ))] with i p q s l
  have e : (2:ℤ)^54 < x i := by exact_mod_cast l
  have v : 2*x (i+2) ≤ 3*x (i+1) := q.2
  have k : 8388608*|d x i| ≤ x (i+1) := by
    unfold small at s
    by_contra! bad
    nlinarith [p.1,abs_nonneg (d x i),sq_abs (d x i),
      mul_self_le_mul_self (pos (i+1)).le bad.le]
  have z := side x i (pos (i+1)) (abs_nonneg (d x i)) (pos (i+2)) (by omega) le_rfl
  constructor
  · intro h
    apply propagate (pos _) (abs_nonneg _) v h
    nlinarith only [z,mul_le_mul_of_nonneg_right k (pos (i+1)).le]
  · intro h
    apply propagate (pos _) (abs_nonneg _) p.1 h
    nlinarith only [z,mul_le_mul_of_nonneg_right k (pos (i+1)).le]

lemma barrier (pos : ∀ i, 0 < x i)
    (esc : Tendsto (fun i => (x i:ℝ)) atTop atTop)
    (ratio : Tendsto (fun i => (x (i+1):ℝ)/x i) atTop (𝓝 1))
    (sd : ∀ᶠ i in atTop, small x i) :
    ∀ᶠ i in atTop, ¬ steep |M x i| |M x (i+1)| (x (i+1)) ∧
      ¬ steep |M x (i+1)| |M x i| (x i) := by
  obtain ⟨n,h⟩ := eventually_atTop.1 (sides pos esc ratio sd)
  have bd : ∀ᶠ i in atTop, |M x i| ≤ x i^3 := by
    filter_upwards [bounds pos esc ratio 1 0, esc.eventually
      (eventually_gt_atTop (1:ℝ))] with i p l
    have q := p.2
    simp only [cost,Nat.add_zero] at q
    have e : (1:ℤ) < x i := by exact_mod_cast l
    nlinarith [abs_nonneg (M x i),mul_le_mul_of_nonneg_left e.le (sq_nonneg (x i))]
  have back (i : ℕ) (hi : n ≤ i) (s : steep |M x (i+1)| |M x i| (x i)) :
      |M x i| ≤ |M x n| := by
    induction i, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      have t := (h i hi).2 s
      apply le_trans _ (ih t)
      unfold steep at t
      have := pos i
      have := abs_nonneg (M x (i+1))
      omega
  filter_upwards [eventually_ge_atTop n,esc.eventually
    (eventually_gt_atTop ((1024*|M x n|:ℤ):ℝ))] with i hi l
  constructor
  · intro s
    have step : ∀ᶠ j in atTop, steep |M x j| |M x (j+1)| (x (j+1)) := by
      filter_upwards [eventually_ge_atTop i] with j hj
      induction j, hj using Nat.le_induction with
      | base => exact s
      | succ j hj ih => exact (h j (by omega)).1 ih
    apply forbid pos esc ratio (fun j => |M x j|) 3 bd 2 (by norm_num)
    · obtain ⟨m,hm⟩ := eventually_atTop.1 step
      filter_upwards [eventually_ge_atTop (m+1)] with j hj
      have u := hm (j-1) (by omega)
      rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at u
      unfold steep at u
      have := abs_nonneg (M x (j-1))
      have := pos j
      omega
    · filter_upwards [step] with j u
      unfold steep at u
      have := pos (j+1)
      exact_mod_cast (show 2*|M x j| ≤ |M x (j+1)| by omega)
  · intro s
    have t := back i hi s
    have u : 1024*|M x n| < x i := by exact_mod_cast l
    have := abs_nonneg (M x (i+1))
    unfold steep at s
    omega

lemma polynomial (pos : ∀ i, 0 < x i)
    (esc : Tendsto (fun i => (x i:ℝ)) atTop atTop)
    (ratio : Tendsto (fun i => (x (i+1):ℝ)/x i) atTop (𝓝 1)) :
    ∀ᶠ i in atTop, |d x i| ≤ x i^4 := by
  filter_upwards [bounds pos esc ratio 1 0,bounds pos esc ratio 1 1,
    bounds pos esc ratio 1 2] with i a b c
  have bound (j : ℕ) (u : 4096*cost 1*(|M x (i+j)|+64*1) < x i^2) :
      2*|M x (i+j)| ≤ x i^2 := by unfold cost at u; linarith [abs_nonneg (M x (i+j))]
  have e : x (i+2)*d x i = M x i*M x (i+2)-M x (i+1)^2 := by unfold M d; ring
  have h := abs_sub (M x i*M x (i+2)) (M x (i+1)^2)
  rw [← e,abs_mul,abs_mul,abs_pow,abs_of_pos (pos _)] at h
  have q : 1 ≤ x (i+2) := pos _
  have j := mul_le_mul (bound 0 a.2) (bound 2 c.2) (by positivity) (sq_nonneg _)
  rw [Nat.add_zero] at j
  nlinarith only [h,j,mul_le_mul_of_nonneg_right q (abs_nonneg (d x i)),
    pow_le_pow_left₀ (by positivity) (bound 1 b.2) 2,sq_nonneg (x i^2)]

theorem bounded (pos : ∀ i, 0 < x i)
    (esc : Tendsto (fun i => (x i:ℝ)) atTop atTop)
    (ratio : Tendsto (fun i => (x (i+1):ℝ)/x i) atTop (𝓝 1))
    (geo : ∀ᶠ i in atTop, d x i*d x (i+2) = d x (i+1)^2) :
    ∃ K : ℕ, ∀ᶠ i in atTop, (d x i).natAbs ≤ K := by
  let a (i : ℕ) := |d x i|
  obtain ⟨n,h⟩ := eventually_atTop.1 geo
  have g (i : ℕ) (hi : n ≤ i) : a i*a (i+2) = a (i+1)^2 := by
    unfold a
    rw [← abs_mul,h i hi,abs_pow]
  have dec (i : ℕ) (hi : n ≤ i) : a (i+1) ≤ a i := by
    by_contra! gt
    have non (j : ℕ) : 0 ≤ a j := abs_nonneg _
    have p : 0 < a i := by
      by_contra! le
      have z := g i hi
      rw [le_antisymm le (non i),zero_mul] at z
      nlinarith [non i,sq_pos_of_pos ((non i).trans_lt gt)]
    have step (j : ℕ) (hj : i ≤ j) :
        0 < a j ∧ a i*a (j+1) = a (i+1)*a j := by
      induction j, hj using Nat.le_induction with
      | base => exact ⟨p,mul_comm _ _⟩
      | succ j hj ih =>
        have u : 0 < a i*a (j+1) := ih.2.symm ▸ mul_pos (p.trans gt) ih.1
        refine ⟨pos_of_mul_pos_right u p.le,?_⟩
        apply mul_left_cancel₀ ih.1.ne'
        linear_combination a i*g j (by omega) + a (j+1)*ih.2
    have r : 0 < (a i:ℝ) := by exact_mod_cast p
    apply forbid pos esc ratio a 4 (polynomial pos esc ratio) (a (i+1)/ (a i:ℝ))
      ((one_lt_div r).mpr (by exact_mod_cast gt))
    · filter_upwards [eventually_ge_atTop i] with j hj using (step j hj).1
    · filter_upwards [eventually_ge_atTop i] with j hj
      rw [div_mul_eq_mul_div,div_le_iff₀ r,mul_comm (a (j+1):ℝ)]
      exact_mod_cast (step j hj).2.symm.le
  refine ⟨(d x n).natAbs,?_⟩
  filter_upwards [eventually_ge_atTop n] with i hi
  have z : a i ≤ a n := by
    induction i, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (dec i hi).trans ih
  apply Int.ofNat_le.mp
  simpa only [Int.natCast_natAbs] using z

#print axioms forbid
#print axioms propagate
#print axioms sides
#print axioms barrier
#print axioms polynomial
#print axioms bounded
end EventBarrier263
