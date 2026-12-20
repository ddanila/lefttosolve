import PolynomialTail
import Quadratic

/-! Transport a smooth asymptotic for the input denominators to an
absolute little-o(1) estimate on the scaled prefix. -/
namespace Rate263
open Filter Topology Orbit263 ReducedSeries263

noncomputable def rise (k n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, ((n:ℝ)+i)

theorem shift (k n : ℕ) :
    rise k (n+1)*n = rise k n*((n:ℝ)+k) := by
  unfold rise
  have e := Finset.prod_range_succ' (fun i => (n:ℝ)+i) k
  rw [Finset.prod_range_succ] at e
  simpa [add_assoc,add_comm,add_left_comm] using e.symm

theorem big (k : ℕ) (hk : 0 < k) : Tendsto (rise k) atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  calc
    (n:ℝ) ≤ (n:ℝ)^k := le_self_pow₀ hp hk.ne'
    _ = ∏ _i ∈ Finset.range k, (n:ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => by positivity) (fun _ _ => by simp)

private lemma span (S W : ℕ → ℝ) (N : ℕ) (C : ℝ) (cp : 0 < C)
    (step : ∀ i ≥ N, 0 < S i ∧ 0 < W i ∧ S i ≤ S (i+1) ∧
      |W (i+1)-W i| ≤ C*W i*(1/S i-1/S (i+1)))
    (large : 4*C ≤ S N) (j : ℕ) (hj : N ≤ j) :
    |W j-W N| ≤ 2*C*W N*(1/S N-1/S j) := by
  obtain ⟨sn,wn,_⟩ := step N le_rfl
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    obtain ⟨si,wi,inc,d⟩ := step i hi
    have cap : 2*C*W N*(1/S N) ≤ W N/2 := by
      field_simp
      linarith
    have bound : W i ≤ 2*W N := by
      linarith [(abs_le.mp ih).2,show 0 ≤ 2*C*W N*(1/S i) by positivity]
    have slack := sub_nonneg.mpr (one_div_le_one_div_of_le si inc)
    calc
      _ ≤ |W (i+1)-W i| + |W i-W N| := abs_sub_le _ _ _
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound cp.le) slack]

theorem stabilize (S W : ℕ → ℝ) (inf : Tendsto S atTop atTop)
    (step : ∀ C : ℝ, 0 < C → ∀ᶠ i in atTop, 0 < S i ∧ 0 < W i ∧ S i ≤ S (i+1) ∧
      |W (i+1)-W i| ≤ C*W i*(1/S i-1/S (i+1))) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => (W n-c)*S n) atTop (𝓝 0) := by
  have run (C : ℝ) (cp : 0 < C) : ∀ᶠ n in atTop, 0 < S n ∧ 0 < W n ∧
      ∀ j ≥ n, |W j-W n| ≤ 2*C*W n/S n := by
    obtain ⟨a,ha⟩ := eventually_atTop.1 (step C cp)
    filter_upwards [eventually_ge_atTop a,inf.eventually (eventually_ge_atTop (4*C))]
      with n hn h
    obtain ⟨sn,wn,_⟩ := ha n hn
    refine ⟨sn,wn,fun j hj => ?_⟩
    have b := span S W n C cp (fun i hi => ha i (hn.trans hi)) h j hj
    have sj := (ha j (hn.trans hj)).1
    rw [← mul_one_div]
    exact b.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
  obtain ⟨a,ha⟩ := eventually_atTop.1 (run 1 one_pos)
  obtain ⟨n,hn,hs⟩ := ((eventually_ge_atTop a).and (inf.eventually (eventually_ge_atTop 4))).exists
  obtain ⟨sn,wn,d⟩ := ha n hn
  have band (j : ℕ) (hj : n ≤ j) : W n/2 ≤ W j ∧ W j ≤ 2*W n := by
    have b : 2*1*W n/S n ≤ W n/2 := (div_le_iff₀ sn).mpr (by nlinarith)
    constructor <;> linarith [abs_le.mp (d j hj)]
  have cauchy : CauchySeq W := by
    apply Metric.cauchySeq_iff'.2
    intro ε ep
    obtain ⟨i,hi,t⟩ := ((eventually_ge_atTop n).and
      (inf.eventually (eventually_gt_atTop (4*W n/ε)))).exists
    obtain ⟨si,_,h⟩ := ha i (hn.trans hi)
    refine ⟨i, fun j hj => ?_⟩
    rw [Real.dist_eq]
    exact (h j hj).trans_lt ((div_lt_iff₀ si).mpr (by
      linarith [(div_lt_iff₀ ep).mp t,(band i hi).2]))
  obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete cauchy
  refine ⟨c,lt_of_lt_of_le (by positivity : 0 < W n/2)
    (ge_of_tendsto hc (eventually_atTop.2 ⟨n,fun j hj => (band j hj).1⟩)),?_⟩
  apply Metric.tendsto_nhds.2
  intro ε ep
  let C := ε/(8*W n)
  have cp : 0 < C := by unfold C; positivity
  filter_upwards [eventually_ge_atTop n,run C cp] with i hi h
  obtain ⟨si,wi,diff⟩ := h
  have b : |c-W i| ≤ 2*C*W i/S i :=
    le_of_tendsto (hc.sub_const (W i)).abs (eventually_atTop.2 ⟨i,diff⟩)
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos si,abs_sub_comm]
  have id : C*(8*W n) = ε := div_mul_cancel₀ _ (by positivity)
  linarith [(le_div_iff₀ si).mp b, mul_le_mul_of_nonneg_left (band i hi).2 cp.le]

private lemma step_bound (s t x k w f C : ℝ)
    (sp : 0 < s) (tp : 0 < t) (xp : 0 < x) (wp : 0 < w)
    (rel : t*x = s*(x+k))
    (bound : |x*s*(f-(1+k/x))| < C*k) :
    |w*f*s/t-w| ≤ C*w*(1/s-1/t) := by
  have e : w*f*s/t-w = (x*s*(f-(1+k/x)))*(w/(x*t)) := by
    field_simp
    linear_combination -rel
  rw [e,abs_mul,abs_of_pos (by positivity : 0 < w/(x*t))]
  apply (mul_le_mul_of_nonneg_right bound.le (by positivity : 0 ≤ w/(x*t))).trans
  apply le_of_eq
  field_simp
  linear_combination -C*rel

noncomputable def error (k : ℕ) (b : ℕ → ℕ) (n : ℕ) : ℝ :=
  (n:ℝ)*rise k n*((b n:ℝ)/A n - (1+(k:ℝ)/n))

theorem shape (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (k : ℕ) (hk : 0 < k) (fine : Tendsto (error k b) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => scaledPrefix b n -
      c*((PolynomialTail263.numerator k).eval (n:ℤ):ℤ)/((n:ℝ)+k)) atTop (𝓝 0) := by
  let Y (n : ℕ) := ((∏ i ∈ Finset.range n, b i : ℕ):ℝ)/A n
  let W (n : ℕ) := Y n / rise k n
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have yp (n : ℕ) : 0 < Y n :=
    div_pos (by exact_mod_cast Finset.prod_pos fun i _ => hb i) (ap n)
  have rp (n : ℕ) (h : 0 < n) : 0 < rise k n := by
    unfold rise
    exact Finset.prod_pos fun i _ => by positivity
  have grow (n : ℕ) : Y (n+1) = Y n*((b n:ℝ)/A n) := by
    unfold Y
    rw [Finset.prod_range_succ,Nat.cast_mul,square]
    ring
  have estimate : ∀ C : ℝ, 0 < C → ∀ᶠ i in atTop,
      0 < rise k i ∧ 0 < W i ∧ rise k i ≤ rise k (i+1) ∧
      |W (i+1)-W i| ≤ C*W i*(1/rise k i-1/rise k (i+1)) := by
    intro C cp
    filter_upwards [eventually_gt_atTop 0,Metric.tendsto_nhds.mp fine (C*k) (by positivity)]
      with n h hn
    rw [Real.dist_eq,sub_zero] at hn
    have sn := rp n h
    have np : (0:ℝ) < n := by exact_mod_cast h
    have wn : 0 < W n := div_pos (yp n) sn
    refine ⟨sn,wn,le_of_mul_le_mul_right ?_ np,?_⟩
    · rw [shift]
      nlinarith
    · have r : W (n+1) = W n*((b n:ℝ)/A n)*rise k n/rise k (n+1) := by
        unfold W
        rw [grow,mul_right_comm (Y n / rise k n),div_mul_cancel₀ _ sn.ne']
      rw [r]
      exact step_bound _ _ _ _ _ _ _ sn (rp _ (by omega)) np wn (shift k n) hn
  obtain ⟨c,cp,close⟩ := stabilize _ _ (big k hk) estimate
  refine ⟨c,cp,?_⟩
  have inf : Tendsto (fun n : ℕ => (n:ℝ)+k) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (Nat.cast_nonneg k))
      tendsto_natCast_atTop_atTop
  have t := (close.sub ((fine.div_atTop inf).const_mul c)).mul lim
  rw [mul_zero,sub_zero,mul_one] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p := rp n hn
  have a := ap n
  have bp : (0:ℝ) < b n := by exact_mod_cast hb n
  have eq : (((PolynomialTail263.numerator k).eval (n:ℤ):ℤ):ℝ) = n*rise k n := by
    simp [PolynomialTail263.numerator,Polynomial.eval_prod,rise]
  rw [eq]
  unfold W Y error scaledPrefix
  field_simp
  ring

theorem integral (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (k : ℕ) (hk : 3 ≤ k) (fine : Tendsto (error k b) atTop (𝓝 0)) :
    Irrational (∑' n, (1:ℝ) / b n) := by
  obtain ⟨c,cp,close⟩ := shape b hb lim k (by omega) fine
  exact PolynomialTail263.integralOrder b hb lim k hk c cp.ne' close

theorem quadratic (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (fine : Tendsto (error 2 b) atTop (𝓝 0)) :
    Irrational (∑' n, (1:ℝ) / b n) := by
  obtain ⟨c,cp,close⟩ := shape b hb lim 2 (by decide) fine
  apply Quadratic263.irrational_of_shape b hb lim c cp
  have inf : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
      tendsto_natCast_atTop_atTop
  have decay : Tendsto (fun n : ℕ => 4*c/((n:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop inf
  have t := close.sub decay
  rw [sub_zero] at t
  refine t.congr' (Eventually.of_forall fun i => ?_)
  simp [Quadratic263.P,PolynomialTail263.numerator,Finset.prod_range_succ]
  field_simp
  ring

private theorem asymp (k : ℕ) :
    Tendsto (fun n : ℕ => rise k n / (n:ℝ)^k) atTop (𝓝 1) := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    have t := ih.mul ((tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (k:ℝ))).div_atTop tendsto_natCast_atTop_atTop))
    rw [add_zero,mul_one] at t
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold rise
    rw [Finset.prod_range_succ,pow_succ]
    field_simp

private theorem linearCase (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (fine : Tendsto (error 1 b) atTop (𝓝 0)) :
    Irrational (∑' n, (1:ℝ) / b n) := by
  obtain ⟨c,cp,close⟩ := shape b hb lim 1 (by decide) fine
  have inf : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
      tendsto_natCast_atTop_atTop
  have decay : Tendsto (fun n : ℕ => c/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop inf
  have e : Tendsto (fun n : ℕ => scaledPrefix b n - c*((n:ℝ)-1)) atTop (𝓝 0) := by
    have t := close.add decay
    rw [add_zero] at t
    refine t.congr' (Eventually.of_forall fun i => ?_)
    simp [PolynomialTail263.numerator]
    field_simp
    ring
  have t := ((e.comp (tendsto_add_atTop_nat 2)).sub
    ((e.comp (tendsto_add_atTop_nat 1)).const_mul 2)).add e
  rw [mul_zero,sub_zero,add_zero] at t
  apply Orbit263.irrational b hb lim
  intro ε ep
  filter_upwards [t.eventually (gt_mem_nhds ep)] with i hi
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at hi
  unfold second
  linarith

/-- Input-only form. The remainder is o(n^(-k-1)), with arbitrary
positive integer k and no monotonicity assumption on b. -/
theorem smooth (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) (k : ℕ) (hk : 0 < k)
    (fine : Tendsto (fun n : ℕ =>
      (n:ℝ)^(k+1)*((b n:ℝ)/A n-(1+(k:ℝ)/n))) atTop (𝓝 0)) :
    Irrational (∑' n, (1:ℝ) / b n) := by
  have rate : Tendsto (error k b) atTop (𝓝 0) := by
    have t := fine.mul (asymp k)
    rw [zero_mul] at t
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold error
    rw [pow_succ]
    field_simp
  have lim : Tendsto (fun n => A n / b n) atTop (𝓝 1) := by
    have inf : Tendsto (fun n : ℕ => (n:ℝ)^(k+1)) atTop atTop :=
      (tendsto_pow_atTop (by omega : k+1 ≠ 0)).comp tendsto_natCast_atTop_atTop
    have t := (fine.div_atTop inf).add ((tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (k:ℝ))).div_atTop tendsto_natCast_atTop_atTop))
    rw [add_zero,zero_add] at t
    have h : Tendsto (fun n => (b n:ℝ)/A n) atTop (𝓝 1) := by
      refine t.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [mul_div_cancel_left₀ _ (by positivity : (n:ℝ)^(k+1) ≠ 0),sub_add_cancel]
    simpa [Pi.inv_def,inv_div] using h.inv₀ one_ne_zero
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | high
  · exact linearCase b hb lim rate
  · exact quadratic b hb lim rate
  · exact integral b hb lim k high rate

#print axioms smooth
end Rate263
