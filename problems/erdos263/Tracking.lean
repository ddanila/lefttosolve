import Mathlib

/-! The transfer equation for log of normalized inverse tails.
The displacement must have one consistent value over all future windows. -/
namespace Tracking263
open Filter Topology

theorem transfer (a x r y : ℝ) (ha : 0 < a) (hx : 0 < x) (hr : 0 < r)
    (step : y = x*(x+r)/r) :
    Real.log (y/a^2) = 2*Real.log (x/a) - Real.log (r*x/(x+r)) := by
  rw [step, show (2:ℝ) * Real.log (x/a) = Real.log ((x/a)^2) by rw [Real.log_pow]; norm_num, ← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp

theorem telescope (D F : ℕ → ℝ) (step : ∀ i, D (i+1) = 2*D i-F i)
    (m k : ℕ) :
    D m = (∑ j ∈ Finset.range k, F (m+j)/2^(j+1)) + D (m+k)/2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,← Nat.add_assoc,step,pow_succ]
    conv => lhs; rw [ih]
    ring

/-- Bounded observations pin down the infinite weighted sum, even
before imposing convergence of the normalized inverse tails. -/
theorem pinned (D F : ℕ → ℝ) (step : ∀ i, D (i+1) = 2*D i-F i)
    (B : ℝ) (bound : ∀ i, |D i| ≤ B) (m : ℕ) :
    Tendsto (fun k : ℕ => ∑ j ∈ Finset.range k, F (m+j)/2^(j+1)) atTop (𝓝 (D m)) := by
  have decay : Tendsto (fun k : ℕ => B/(2:ℝ)^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  rw [Metric.tendsto_nhds]
  intro ε ep
  filter_upwards [decay.eventually (gt_mem_nhds ep)] with k small
  rw [Real.dist_eq]
  have e := telescope D F step m k
  rw [show (∑ j ∈ Finset.range k, F (m+j)/2^(j+1)) - D m = -(D (m+k)/2^k) by
        linarith,abs_neg,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^k)]
  exact (div_le_div_of_nonneg_right (bound _) (by positivity)).trans_lt small

/-- A lower bound for all future forcing transfers to the present. -/
theorem lower (D F : ℕ → ℝ) (step : ∀ i, D (i+1) = 2*D i-F i)
    (B : ℝ) (bound : ∀ i, |D i| ≤ B) (m : ℕ) (L : ℝ)
    (floorF : ∀ j ≥ m, L ≤ F j) : L ≤ D m := by
  by_contra! h
  have ceiling (k : ℕ) : D (m+k) ≤ L-2^k*(L-D m) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc,step,pow_succ]
      linarith [floorF (m+k) (by omega)]
  obtain ⟨k,hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually (eventually_gt_atTop ((L+B)/(L-D m))) |>.exists
  have := (div_lt_iff₀ (sub_pos.mpr h)).mp hk
  linarith [ceiling k,(abs_le.mp (bound (m+k))).1]

/-- At a positive absolute record the displacement is strictly positive.
Otherwise all subsequent forcing would have to remain at the opposite extreme. -/
theorem record (D F : ℕ → ℝ) (step : ∀ i, D (i+1) = 2*D i-F i)
    (B : ℝ) (bound : ∀ i, |D i| ≤ B) (vanish : Tendsto F atTop (𝓝 0))
    (m : ℕ) (positive : 0 < F m) (recF : ∀ j ≥ m, |F j| ≤ F m) : 0 < D m := by
  by_contra! h
  have forced : ∀ j ≥ m+1, D j ≤ -F m := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => linarith [step m]
    | succ j hj ih => linarith [step j,(abs_le.mp (recF j (by omega))).1]
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (vanish.eventually (lt_mem_nhds (show -F m/2 < 0 by linarith)))
  let j := max N (m+1)
  have := lower D F step B bound j (-F m/2) (fun i hi =>
    (hN i ((le_max_left N (m+1)).trans hi)).le)
  linarith [forced j (le_max_right _ _)]

#print axioms transfer
#print axioms pinned
#print axioms record
end Tracking263
