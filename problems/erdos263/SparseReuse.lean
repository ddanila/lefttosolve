import Permanent

/-! Input-only obstruction allowing both sparse reuse and sparse large
permanent rises. No uniform cap on the immediate jumps is required. -/
namespace SparseReuse263
open Filter Finset Joint263 Density263 RecordSeries263 Retained263 Budget263
  ReducedSeries263 Topology

def visit (b p : ℕ → ℕ) (K i : ℕ) : ℕ :=
  if ∃ j ∈ range K, p j ∣ b i then 1 else 0

def sparse (b : ℕ → ℕ) (E : ℕ → ℝ) :=
  ∀ K : ℕ, 0 < K → ∃ p N, Group b p K N ∧
    ∀ D : ℝ, 0 < D → ∀ᶠ n in atTop,
      D * (∑ i ∈ range n, (E i + visit b p K i)) ≤ W b n

lemma pay {b U p : ℕ → ℕ} {K i : ℕ} {q C : ℝ} (qp : 0 < q)
    (big : 2*(q*C+2) ≤ K) {e : ℝ} (ep : 0 ≤ e)
    (near : ∀ j ≥ i, |(U j:ℝ)-q*W b j| < 1)
    (later : ∃ j > i, W b j ≤ W b i + C + e) :
    (fee b U p K i : ℝ) ≤ (2*q + (width p K:ℝ)+K)*(e+visit b p K i) := by
  have v : hit b U p K i ≤ visit b p K i := by
    unfold hit visit
    split
    · rename_i h
      obtain ⟨j,l,d,_⟩ := h
      rw [if_pos (show ∃ r ∈ range K, p r ∣ b i from
        ⟨_,l,d.trans (Nat.gcd_dvd_right _ _)⟩)]
    exact Nat.zero_le _
  have f : (kept U K i:ℝ) ≤ 2*q*e := by
    unfold kept
    split
    · rename_i large
      have l : low U i = U i := by
        obtain ⟨j,ij,t⟩ := attains U i
        by_cases ij' : i = j
        · subst j; exact t.symm
        have := below U (show i+1 ≤ j by omega)
        omega
      obtain ⟨j,ij,d⟩ := later
      have y : (low U (i+1):ℝ) ≤ U j := by exact_mod_cast below U (show i+1 ≤ j from ij)
      have x : (low U i:ℝ)+K < low U (i+1) := by exact_mod_cast large
      rw [Nat.cast_sub (by omega),l]
      rw [l] at x
      linarith [(abs_lt.mp (near i le_rfl)).1,(abs_lt.mp (near j ij.le)).2,
        mul_le_mul_of_nonneg_left d qp.le]
    simp only [Nat.cast_zero]
    positivity
  unfold fee
  push_cast
  have z : (hit b U p K i:ℝ) ≤ visit b p K i := by exact_mod_cast v
  have vv : 0 ≤ (visit b p K i:ℝ) := by positivity
  have w : 0 ≤ (width p K:ℝ)+K := by positivity
  linarith [mul_le_mul_of_nonneg_left z w,mul_nonneg w ep,mul_nonneg qp.le vv]

theorem irrational (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) (C : ℝ)
    (E : ℕ → ℝ) (ep : ∀ i, 0 ≤ E i)
    (later : ∀ᶠ i in atTop, ∃ j > i, W b j ≤ W b i + C + E i)
    (rare : sparse b E) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨u,v,g,U,o⟩ := Joint263.necessary b hb lim rat
  obtain ⟨q,qp,z⟩ := Permanent263.close o hb lim rat
  have qpos : 0 < (q:ℝ) := by exact_mod_cast qp
  obtain ⟨K,big⟩ := exists_nat_gt (max 0 (2*(q*C+2)))
  have kp : 0 < (K:ℝ) := (le_max_left _ _).trans_lt big
  obtain ⟨p,N,h,s⟩ := rare K (by exact_mod_cast kp)
  let c := 2*(q:ℝ)+(width p K:ℝ)+K
  have cp : 0 < c := by unfold c; positivity
  let d := ((width p K:ℝ)+1)*c
  have dp : 0 < d := by unfold d; positivity
  obtain ⟨a,ha⟩ := eventually_atTop.1
    ((eventually_ge_atTop N).and (later.and (Metric.tendsto_nhds.mp z 1 one_pos)))
  have near (j : ℕ) (aj : a ≤ j) : |(U j:ℝ)-q*W b j| < 1 := by
    simpa [Real.dist_eq] using (ha j aj).2.2
  obtain ⟨M,hm⟩ := eventually_atTop.1
    ((s (2*d/q) (by positivity)).and (o.escU.eventually
      (eventually_gt_atTop (2*(U a + width p K)+1))))
  obtain ⟨n,mn,last⟩ := Budget263.late U (max M a)
  have an : a ≤ n := by omega
  have t := account o (by exact_mod_cast kp) h (ha a le_rfl).1 an last
  have bound : (U n:ℝ) ≤ U a + (width p K:ℝ) +
      ((width p K:ℝ)+1)*∑ i ∈ Ico a n, (fee b U p K i:ℝ) := by exact_mod_cast t
  let F (i : ℕ) := E i + (visit b p K i:ℝ)
  have total : (∑ i ∈ Ico a n, (fee b U p K i:ℝ)) ≤ c * ∑ i ∈ range n, F i := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (show Ico a n ⊆ range n from fun i hi =>
        mem_range.mpr (mem_Ico.mp hi).2) (f := F)
        (fun i _ _ => add_nonneg (ep i) (by positivity))) cp.le)
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have ai := (mem_Ico.mp hi).1
    exact pay qpos ((le_max_right _ _).trans big.le) (ep i)
      (fun j ij => near j (ai.trans ij)) (ha i ai).2.1
  obtain ⟨small,large⟩ := hm n (by omega)
  change 2*d/q * (∑ i ∈ range n, F i) ≤ W b n at small
  rw [div_mul_eq_mul_div,div_le_iff₀ qpos] at small
  have endpt : 2*((U a:ℝ)+width p K)+1 < U n := by exact_mod_cast large
  unfold d at small
  linarith [(abs_lt.mp (near n an)).1,mul_le_mul_of_nonneg_left total
    (show 0 ≤ (width p K:ℝ)+1 by positivity)]

#print axioms pay
#print axioms irrational
end SparseReuse263
