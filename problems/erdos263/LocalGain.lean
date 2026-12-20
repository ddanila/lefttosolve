import RecordSeries

/-! A record criterion entirely in terms of the inputs. Both endpoints
are movable. A large rebound pays only for newly attained heights. -/
namespace LocalGain263
open Records263 RecordSeries263 ReducedSeries263 Filter Topology Finset

noncomputable def high (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => w 0
  | i+1 => max (high w i) (w (i+1))

noncomputable def part (w : ℕ → ℝ) (C y : ℝ) (i : ℕ) : ℝ :=
  if C < w (i+1)-w i then max 0 (min y (w (i+1))-high w i) else 0

noncomputable def largeGain (w : ℕ → ℝ) (C : ℝ) (a n : ℕ) : ℝ :=
  ∑ i ∈ Ico a n, part (fun j => w (max a j)) C (w n) i

theorem nonneg (w : ℕ → ℝ) (C y : ℝ) (i : ℕ) : 0 ≤ part w C y i := by
  unfold part
  split
  · exact le_max_left _ _
  · exact le_rfl

private theorem peakLo (u : ℕ → ℕ) (w : ℕ → ℝ) (q : ℝ) (qp : 0 < q)
    (close : ∀ i, |(u i:ℝ)-q*w i| < 1/4) (i : ℕ) :
    q*high w i < (peak u i:ℝ)+1/4 := by
  induction i with
  | zero =>
    rw [high,peak]
    linarith [(abs_lt.mp (close 0)).1]
  | succ i ih =>
    rw [high,peak,Nat.cast_max,mul_max_of_nonneg _ _ qp.le]
    apply max_lt
    · linarith [le_max_left ((peak u i):ℝ) (u (i+1):ℝ)]
    · linarith [(abs_lt.mp (close (i+1))).1,
        le_max_right ((peak u i):ℝ) (u (i+1):ℝ)]

theorem transfer (u : ℕ → ℕ) (w : ℕ → ℝ) (q C : ℝ) (qp : 0 < q)
    (close : ∀ i, |(u i:ℝ)-q*w i| < 1/4)
    (B : ℕ) (big : q*C+1 ≤ B) (i n : ℕ) :
    (credit u B (u n) i:ℝ) ≤ 2*q*part w C (w n) i := by
  by_cases z : credit u B (u n) i = 0
  · rw [z,Nat.cast_zero]
    exact mul_nonneg (by positivity) (nonneg _ _ _ _)
  have ex : u i+B < u (i+1) := by unfold credit at z; omega
  have large : C < w (i+1)-w i := by
    apply lt_of_mul_lt_mul_left _ qp.le
    have e : (u i:ℝ)+B < u (i+1) := by exact_mod_cast ex
    linarith [(abs_lt.mp (close i)).1,(abs_lt.mp (close (i+1))).2]
  have pay : peak u i + credit u B (u n) i ≤ u (i+1) ∧
      peak u i + credit u B (u n) i ≤ u n := by
    unfold credit at z ⊢
    rw [peak] at z ⊢
    omega
  have h : (peak u i:ℝ)+credit u B (u n) i ≤ u (i+1) ∧
      (peak u i:ℝ)+credit u B (u n) i ≤ u n := by exact_mod_cast pay
  have one : (1:ℝ) ≤ credit u B (u n) i := by
    exact_mod_cast (show 1 ≤ credit u B (u n) i by omega)
  have base := peakLo u w q qp close i
  unfold part
  rw [if_pos large]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  rcases le_total (w n) (w (i+1)) with ht | ht
  · rw [min_eq_left ht]
    linarith [(abs_lt.mp (close n)).2]
  · rw [min_eq_right ht]
    linarith [(abs_lt.mp (close (i+1))).2]

theorem necessary (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' n, (1:ℝ) / b n)) (C : ℝ) :
    ∃ (K : ℝ) (N : ℕ), 0 < K ∧ ∀ a ≥ N, ∀ n ≥ a,
      W b n - W b a ≤ K*(1 + largeGain (W b) C a n) := by
  obtain ⟨q,U,hq,_,small,_,records⟩ := RecordSeries263.necessary b hb lim rat
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨B,hB⟩ := exists_nat_gt ((q:ℝ)*C+1)
  obtain ⟨m,P,_,_,reset⟩ := records B
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.mp small (1/4) (by norm_num))
  simp only [Real.dist_eq,sub_zero] at hN
  let K := ((P:ℝ)+B+1)/q + 2*P
  refine ⟨K,max m N,by unfold K; positivity,?_⟩
  intro a ha n hn
  let V := fun i => U (max a i)
  let w := fun i => W b (max a i)
  have close (i : ℕ) : |(V i:ℝ)-q*w i| < 1/4 := hN _ (by omega)
  have pay : (score V B (U n) a n:ℝ) ≤ 2*q*largeGain (W b) C a n := by
    unfold score largeGain
    rw [mul_sum,Nat.cast_sum]
    apply sum_le_sum
    intro i hi
    have e := transfer V w q C qp close B hB.le i n
    simpa [V,w,max_eq_right hn] using e
  have low : (U n:ℝ) ≤ (U a:ℝ)+P+B+P*(score V B (U n) a n:ℝ) := by
    exact_mod_cast reset a (by omega) n hn
  have nn : 0 ≤ largeGain (W b) C a n := sum_nonneg (fun _ _ => nonneg _ _ _ _)
  have aux : W b n - W b a ≤ ((P:ℝ)+B+1)/q + 2*P*largeGain (W b) C a n := by
    rw [← sub_le_iff_le_add,le_div_iff₀ qp]
    linarith [(abs_lt.mp (hN a (by omega))).2,(abs_lt.mp (hN n (by omega))).1,
      mul_le_mul_of_nonneg_left pay (Nat.cast_nonneg P : (0:ℝ) ≤ P)]
  apply aux.trans
  unfold K
  linarith [mul_nonneg (show 0 ≤ ((P:ℝ)+B+1)/q by positivity) nn,
    (Nat.cast_nonneg P : (0:ℝ) ≤ P)]

theorem irrational (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1)) (C : ℝ)
    (quiet : ∀ K : ℝ, 0 < K → ∀ N, ∃ a ≥ N, ∃ n ≥ a,
      K*(1 + largeGain (W b) C a n) < W b n - W b a) :
    Irrational (∑' n, (1:ℝ) / b n) := by
  by_contra rat
  obtain ⟨K,N,hk,bound⟩ := necessary b hb lim rat C
  obtain ⟨a,ha,n,hn,h⟩ := quiet K hk N
  exact h.not_ge (bound a ha n hn)

#print axioms transfer
#print axioms necessary
#print axioms irrational
end LocalGain263
