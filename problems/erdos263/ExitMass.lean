import LastExit

/-! Large last exits occur within bounded additive height from every
late start. Their relative increases alone have divergent sum. -/
namespace ExitMass263
open Filter Topology Finset RecordSeries263 LastExit263 ReducedSeries263 Overshoot263

theorem near (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' n, (1:ℝ) / b n)) (K : ℝ) :
    Tendsto (W b) atTop atTop ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in atTop,
      ∃ i ≥ a, last b i ∧ W b i ≤ W b a+C ∧ K < W b (i+1)-W b i := by
  obtain ⟨q,U,qp,grow,zero,_,r⟩ := RecordSeries263.nearLast b hb lim rat
  have p : 0 < (q:ℝ) := by exact_mod_cast qp
  obtain ⟨M,hM⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp zero (1/4) (by norm_num))
  have close (i : ℕ) (hi : M ≤ i) : |(U i:ℝ)-q*W b i| < 1/4 := by
    simpa [Real.dist_eq] using hM i hi
  constructor
  · apply tendsto_atTop.2
    intro D
    have g : Tendsto (fun i => (U i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
    filter_upwards [eventually_ge_atTop M,g.eventually (eventually_ge_atTop (q*D+1))] with i hi l
    apply le_of_mul_le_mul_left _ p
    linarith [abs_lt.mp (close i hi)]
  obtain ⟨B,hB⟩ := exists_nat_gt ((q:ℝ)*K+1)
  obtain ⟨P,win⟩ := (r B).1
  refine ⟨((P:ℝ)+1)/q,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop M,win] with a ha w
  obtain ⟨i,hi,top,jump,endpt⟩ := w
  have l := abs_lt.mp (close i (by omega))
  refine ⟨i,hi,?_,?_,?_⟩
  · intro j ij
    have gt : (U i:ℝ)+1 ≤ U j := by exact_mod_cast endpt j ij
    apply lt_of_mul_lt_mul_left _ p.le
    linarith [abs_lt.mp (close j (by omega))]
  · have t : (U i:ℝ) ≤ U a+(P:ℝ) := by exact_mod_cast top
    apply le_of_mul_le_mul_left _ p
    rw [mul_add,mul_div_cancel₀ _ p.ne']
    linarith [abs_lt.mp (close a ha)]
  · have j : (U i:ℝ)+B < U (i+1) := by exact_mod_cast jump
    apply lt_of_mul_lt_mul_left _ p.le
    linarith [abs_lt.mp (close (i+1) (by omega))]

open Classical in
noncomputable def mass (b : ℕ → ℕ) (K : ℝ) (i : ℕ) : ℝ :=
  if last b i ∧ K < W b (i+1)-W b i then (W b (i+1)-W b i)/W b i else 0

lemma wp (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) (i : ℕ) : 0 < W b i := by
  have lp : 0 < lcmB b i := Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr (fun x _ => (hb x).ne'))
  exact div_pos (by exact_mod_cast lp) (by exact_mod_cast hb i)

theorem nonneg (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) (K : ℝ) (i : ℕ) :
    0 ≤ mass b K i := by
  unfold mass
  split
  · rename_i h
    exact div_nonneg (sub_nonneg.mpr (h.1 _ (by omega)).le) (wp b hb i).le
  · exact le_rfl

theorem account (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) {K C : ℝ} (k : 1 ≤ K) (cp : 0 < C)
    {m : ℕ} (nearby : ∀ a ≥ m, ∃ i ≥ a, last b i ∧ W b i ≤ W b a+C ∧ K < W b (i+1)-W b i)
    {n : ℕ} (endpt : last b n) (a : ℕ) (ma : m ≤ a) :
    Real.log (W b n) ≤ Real.log (W b a+C) +
      (C+1)*(∑ i ∈ Ico a n, mass b K i) := by
  have weak (j : ℕ) (hj : n ≤ j) : W b n ≤ W b j := by
    rcases hj.eq_or_lt with rfl | l
    · exact le_rfl
    exact (endpt _ l).le
  suffices ∀ d : ℕ, ∀ x ≥ m, n ≤ x+d →
      Real.log (W b n) ≤ Real.log (W b x+C) + (C+1)*(∑ i ∈ Ico x n, mass b K i) from
    this n a ma (by omega)
  intro d
  induction d with
  | zero =>
    intro x _ nx
    rw [Ico_eq_empty_of_le (show n ≤ x by omega),sum_empty,mul_zero,add_zero]
    exact Real.log_le_log (wp b hb n) ((weak x (by omega)).trans (by linarith))
  | succ d ih =>
    intro x mx nx
    obtain ⟨i,xi,l,top,jump⟩ := nearby x mx
    have s := nonneg b hb K
    by_cases ni : n ≤ i
    · exact le_add_of_le_of_nonneg (Real.log_le_log (wp b hb n) ((weak i ni).trans top))
        (mul_nonneg (by positivity) (sum_nonneg (fun j _ => s j)))
    have recu := ih (i+1) (by omega) (by omega)
    have pi := wp b hb i
    have pn := wp b hb (i+1)
    have step : Real.log (W b (i+1)+C) ≤ Real.log (W b x+C)+(C+1)*mass b K i := by
      have z := Real.log_le_sub_one_of_pos (div_pos (add_pos pn cp) pi)
      rw [Real.log_div (add_pos pn cp).ne' pi.ne'] at z
      rw [mass,if_pos ⟨l,jump⟩,← mul_div_assoc]
      have t : (W b (i+1)+C)/W b i-1 ≤ (C+1)*(W b (i+1)-W b i)/W b i := by
        rw [sub_le_iff_le_add,div_le_iff₀ pi,add_mul,div_mul_cancel₀ _ pi.ne']
        nlinarith
      linarith [Real.log_le_log pi top]
    have sub : insert i (Ico (i+1) n) ⊆ Ico x n := by
      intro j hj
      simp only [mem_insert,mem_Ico] at hj ⊢
      omega
    have f := sum_le_sum_of_subset_of_nonneg sub (f := mass b K) (fun j _ _ => s j)
    rw [sum_insert (by simp)] at f
    linarith [mul_le_mul_of_nonneg_left f (show 0 ≤ C+1 by positivity)]

theorem irrational (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (small : ∃ K : ℝ, 1 ≤ K ∧ Summable (mass b K)) :
    Irrational (∑' n, (1:ℝ) / b n) := by
  by_contra rat
  obtain ⟨K,k,s⟩ := small
  obtain ⟨grow,C,cp,h⟩ := near b hb lim rat K
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  have large := (Real.tendsto_log_atTop.comp grow).eventually
    (eventually_gt_atTop (Real.log (W b m+C) + (C+1)*(∑' i, mass b K i)))
  obtain ⟨N,hN⟩ := eventually_atTop.1 large
  obtain ⟨n,hn,l,_,_⟩ := hm (max N m) (le_max_right _ _)
  have f := s.sum_le_tsum (Ico m n) (fun i _ => nonneg b hb K i)
  exact (hN n (by omega)).not_ge ((account b hb k cp hm l m le_rfl).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left f (by positivity)) _))

open Classical in
noncomputable def excess (b : ℕ → ℕ) (K : ℝ) (i : ℕ) : ℝ :=
  if last b i ∧ K < W b i*(B b i^4-1) then max 0 (B b i^4-1) else 0

theorem dyadic (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (small : ∃ K : ℝ, 1 ≤ K ∧ Summable (excess b K)) :
    Irrational (∑' n, (1:ℝ) / b n) := by
  obtain ⟨K,k,s⟩ := small
  refine irrational b hb lim ⟨K,k,?_⟩
  have inv : Tendsto (B b) atTop (𝓝 1) := by
    change Tendsto (fun n => (b n:ℝ) / A n) atTop (𝓝 1)
    simpa [Pi.inv_def,inv_div] using lim.inv₀ one_ne_zero
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (inv.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)))
  apply Summable.of_norm_bounded_eventually_nat s
  filter_upwards [eventually_ge_atTop N] with i hi
  rw [Real.norm_eq_abs,abs_of_nonneg (nonneg b hb K i)]
  unfold mass
  split
  · rename_i h
    have d := jumpBound b hb h.1 (fun j hj => (hN j (hi.trans hj)).le)
    rw [excess,if_pos ⟨h.1,h.2.trans_le d⟩]
    exact le_max_of_le_right ((div_le_iff₀ (wp b hb i)).mpr (by rwa [mul_comm]))
  · unfold excess
    split
    · exact le_max_left _ _
    · exact le_rfl

#print axioms irrational
#print axioms dyadic
#print axioms near
#print axioms nonneg
#print axioms account
end ExitMass263
