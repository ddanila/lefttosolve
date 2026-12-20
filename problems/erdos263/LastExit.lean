import Overshoot
import Finance

/-! Large last exits imply an input-only irrationality test.
The hypothesis is checked only at strict right-hand minima of L_i/b_i. -/
namespace LastExit263
open Filter Topology Finset RecordSeries263 Overshoot263 ReducedSeries263

def last (b : ℕ → ℕ) (i : ℕ) := ∀ j > i, W b i < W b j

theorem jumpBound (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) {m : ℕ}
    (low : last b m) (lo : ∀ i ≥ m, 1/2 ≤ B b i) :
    W b (m+1)-W b m ≤ W b m*(B b m^4-1) := by
  let Y (j : ℕ) := B b j * W b j / W b m
  have lp (i : ℕ) : 0 < lcmB b i := Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr (fun x _ => (hb x).ne'))
  have wp (i : ℕ) : 0 < W b i := div_pos (by exact_mod_cast lp i) (by exact_mod_cast hb i)
  have ge (i : ℕ) (hi : m ≤ i) : W b m ≤ W b i := by
    rcases hi.eq_or_lt with rfl | l
    · exact le_rfl
    exact (low i l).le
  have yl (i : ℕ) (hi : m ≤ i) : 1/2 ≤ Y i :=
    (le_div_iff₀ (wp m)).mpr (mul_le_mul (lo i hi) (ge i hi) (wp m).le (by linarith [lo i hi]))
  have step (i : ℕ) : Y (i+1)*W b i ≤ Y i^2*W b m := by
    have e (j : ℕ) : Y j = lcmB b j / A j / W b m := by
      unfold Y B
      have := hb j
      have := ap j
      rw [show W b j = lcmB b j / (b j:ℝ) from rfl]
      congr 1
      field_simp
    have size : (lcmB b (i+1):ℝ) ≤ lcmB b i*(b i:ℝ) := by
      have d : lcmB b (i+1) ∣ lcmB b i*b i := by
        rw [Finance263.advance]
        exact Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (lp _) (hb _)) d
    rw [e,e,ReducedSeries263.square,show W b i = lcmB b i / (b i:ℝ) from rfl]
    have := wp m
    have := ap i
    have := hb i
    have := lp i
    field_simp
    nlinarith
  have yy := Overshoot263.floor Y m yl (fun i hi => by
    apply le_of_mul_le_mul_right _ (wp m)
    exact (mul_le_mul_of_nonneg_left (ge i hi) (by linarith [yl (i+1) (by omega)])).trans (step i))
  have a : Y (m+1) ≤ B b m ^ 2 := by
    apply le_of_mul_le_mul_right _ (wp m)
    have e := step m
    rwa [show Y m = B b m from mul_div_cancel_right₀ _ (wp m).ne'] at e
  have z : W b (m+1) ≤ B b m^4 * W b m := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul]
    exact le_trans (le_mul_of_one_le_left (wp _).le (yy (m+2) (by omega)))
      ((step (m+1)).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by linarith [yy (m+1) (by omega)]) a 2) (wp m).le))
  linarith

theorem necessary (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' n, (1:ℝ) / b n)) (C : ℝ) (N : ℕ) :
    ∃ i ≥ N, last b i ∧ C < W b (i+1)-W b i ∧ C < W b i*(B b i^4-1) := by
  obtain ⟨q,U,qp,_,zero,_,r⟩ := RecordSeries263.withLast b hb lim rat
  have inv : Tendsto (B b) atTop (𝓝 1) := by
    change Tendsto (fun n => (b n:ℝ) / A n) atTop (𝓝 1)
    simpa [Pi.inv_def,inv_div] using lim.inv₀ one_ne_zero
  obtain ⟨M,hM⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp zero (1/4) (by norm_num)).and
      (inv.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))))
  have close (i : ℕ) (hi : M ≤ i) : |(U i:ℝ)-q*W b i| < 1/4 := by
    simpa [Real.dist_eq] using (hM i hi).1
  obtain ⟨K,hK⟩ := exists_nat_gt ((q:ℝ)*C+1)
  obtain ⟨i,hi,jump,endpt⟩ := (r K).1 (max N M)
  have p : 0 < (q:ℝ) := by exact_mod_cast qp
  have l := abs_lt.mp (close i (by omega))
  have low : last b i := by
    intro j ij
    have gt : (U i:ℝ)+1 ≤ U j := by exact_mod_cast endpt j ij
    apply lt_of_mul_lt_mul_left _ p.le
    linarith [abs_lt.mp (close j (by omega))]
  have gain : C < W b (i+1)-W b i := by
    have j : (U i:ℝ)+K < U (i+1) := by exact_mod_cast jump
    apply lt_of_mul_lt_mul_left _ p.le
    linarith [abs_lt.mp (close (i+1) (by omega))]
  exact ⟨i,by omega,low,gain,gain.trans_le (jumpBound b hb low
    (fun j hj => (hM j (by omega)).2.le))⟩

theorem irrational (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (cap : ∃ C : ℝ, ∀ᶠ i in atTop, last b i → W b i*(B b i^4-1) ≤ C) :
    Irrational (∑' n, (1:ℝ) / b n) := by
  by_contra rat
  obtain ⟨C,h⟩ := cap
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨i,hi,l,_,z⟩ := necessary b hb lim rat C N
  exact z.not_ge (hN i hi l)

#print axioms jumpBound
#print axioms necessary
#print axioms irrational
end LastExit263
