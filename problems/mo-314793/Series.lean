import Mathlib
import OMAStatements.S_mo_314793

namespace MO314793

open OMA.S_mo_314793

theorem hitMass_one (i : ℕ) : hitMass 1 i = if i = 0 then 1 else 0 := by
  cases i with
  | zero => norm_num [hitMass]
  | succ i => simp [hitMass]

theorem winProbability_one (v : ℝ) : winProbability 1 v = closedForm 1 v := by
  classical
  have inner (i : ℕ) :
      (∑' j : ℕ, hitMass 1 i * hitMass 1 j * winsGivenCounts (v / (1 + v)) i j) =
        hitMass 1 i * winsGivenCounts (v / (1 + v)) i 0 := by
    rw [tsum_eq_single 0]
    · simp [hitMass_one]
    · intro j hj
      simp [hitMass_one, hj]
  unfold winProbability
  simp_rw [inner]
  rw [tsum_eq_single 0]
  · simp [hitMass_one, winsGivenCounts, closedForm]
  · intro i hi
    simp [hitMass_one, hi]

theorem hitMass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (i : ℕ) :
    0 ≤ hitMass p i := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  unfold hitMass
  positivity

theorem hitMass_le_geometric {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (i : ℕ) :
    hitMass p i ≤ p * (4 * p * (1 - p)) ^ i := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hdenom : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
  have hc : (Nat.choose (2 * i) i : ℝ) ≤ (2 : ℝ) ^ (2 * i) := by
    exact_mod_cast Nat.choose_le_two_pow (2 * i) i
  have hdiv : (Nat.choose (2 * i) i : ℝ) / ((i + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * i) :=
    (div_le_self (by positivity) hdenom).trans hc
  unfold hitMass
  calc
    _ ≤ (2 : ℝ) ^ (2 * i) * p ^ (i + 1) * (1 - p) ^ i :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv (by positivity)) (by positivity)
    _ = _ := by
      rw [pow_mul, pow_succ p, mul_pow, mul_pow]
      norm_num
      ring

theorem summable_hitMass {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) :
    Summable (hitMass p) := by
  have hp0 : 0 ≤ p := by linarith
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hratio : 4 * p * (1 - p) < 1 := by
    nlinarith [sq_pos_of_pos (show 0 < 2 * p - 1 by linarith)]
  exact Summable.of_nonneg_of_le (hitMass_nonneg hp0 hp1) (hitMass_le_geometric hp0 hp1)
    ((summable_geometric_of_lt_one (by positivity) hratio).mul_left p)

private theorem catalan_quarter_step (n : ℕ) :
    (catalan n : ℝ) * (1 / 4) ^ n =
      2 * ((n.centralBinom : ℝ) * (1 / 4) ^ n -
        ((n + 1).centralBinom : ℝ) * (1 / 4) ^ (n + 1)) := by
  have hcat : ((n : ℝ) + 1) * (catalan n : ℝ) = n.centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have hnext : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have h : (catalan n : ℝ) = 2 * (n.centralBinom : ℝ) - ((n + 1).centralBinom : ℝ) / 2 := by
    apply mul_left_cancel₀ (show (n : ℝ) + 1 ≠ 0 by positivity)
    linear_combination hcat + hnext / 2
  rw [h, pow_succ]
  ring

private theorem catalan_partial_le_two {x : ℝ} (hx : 0 ≤ x) (hx4 : x ≤ 1 / 4) (n : ℕ) :
    ∑ i ∈ Finset.range n, (catalan i : ℝ) * x ^ i ≤ 2 := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, (catalan i : ℝ) * (1 / 4) ^ i :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hx4 i) (by positivity)
    _ = 2 * (1 - (n.centralBinom : ℝ) * (1 / 4) ^ n) := by
      simp_rw [catalan_quarter_step]
      rw [← Finset.mul_sum, Finset.sum_range_sub']
      norm_num
    _ ≤ 2 := by
      have h : 0 ≤ (n.centralBinom : ℝ) * (1 / 4) ^ n := by positivity
      linarith

theorem catalan_tsum {x : ℝ} (hx : 0 ≤ x) (hx4 : x < 1 / 4) :
    (∑' i : ℕ, (catalan i : ℝ) * x ^ i) = 2 / (1 + Real.sqrt (1 - 4 * x)) := by
  let f (i : ℕ) := (catalan i : ℝ) * x ^ i
  have hnonneg : ∀ i, 0 ≤ f i := fun i => by dsimp [f]; positivity
  have hbound : ∀ n, ∑ i ∈ Finset.range n, f i ≤ 2 := catalan_partial_le_two hx hx4.le
  have hsum : Summable f := summable_of_sum_range_le hnonneg hbound
  have habs : Summable fun i => ‖f i‖ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)] using hsum
  let s := ∑' i : ℕ, f i
  have hle : s ≤ 2 := Real.tsum_le_of_sum_range_le hnonneg hbound
  have hrec (n : ℕ) : f (n + 1) =
      x * ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, f ij.1 * f ij.2 := by
    unfold f
    rw [catalan_succ', Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ij hij
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [Nat.cast_mul, pow_succ, ← hs, pow_add]
    ring
  have hquad : s = 1 + x * s ^ 2 := by
    calc
      s = f 0 + ∑' i : ℕ, f (i + 1) := hsum.tsum_eq_zero_add
      _ = 1 + x * (∑' i : ℕ, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal i, f ij.1 * f ij.2) := by
        simp only [hrec, tsum_mul_left, f, catalan_zero, Nat.cast_one, pow_zero, mul_one]
      _ = _ := by
        rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm habs habs, ← sq]
  have hdisc : 0 < 1 - 4 * x := by linarith
  have hsqrt := Real.sq_sqrt hdisc.le
  have hspos : 0 < Real.sqrt (1 - 4 * x) := Real.sqrt_pos.2 hdisc
  have hsign : 0 ≤ 1 - 2 * x * s := by
    have hm := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * x by positivity)
    nlinarith
  have hsquare : (1 - 2 * x * s) ^ 2 = 1 - 4 * x := by
    linear_combination -4 * x * hquad
  have hroot : 1 - 2 * x * s = Real.sqrt (1 - 4 * x) := by
    rw [← hsquare, Real.sqrt_sq_eq_abs, abs_of_nonneg hsign]
  change s = _
  apply (eq_div_iff (show 1 + Real.sqrt (1 - 4 * x) ≠ 0 by positivity)).2
  linear_combination 2 * hquad - s * hroot

theorem hitMass_eq_catalan (p : ℝ) (i : ℕ) :
    hitMass p i = p * ((catalan i : ℝ) * (p * (1 - p)) ^ i) := by
  have hc : ((i + 1 : ℕ) : ℝ) * (catalan i : ℝ) = Nat.choose (2 * i) i := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom i
  have hdiv : (Nat.choose (2 * i) i : ℝ) / ((i + 1 : ℕ) : ℝ) = catalan i := by
    apply (div_eq_iff (by positivity)).2
    exact hc.symm.trans (mul_comm _ _)
  rw [hitMass, hdiv, pow_succ p, mul_pow]
  ring

theorem hitMass_transform {p z : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑' i : ℕ, hitMass p i * z ^ (2 * i + 1)) =
      2 * p * z / (1 + Real.sqrt (1 - 4 * (p * (1 - p) * z ^ 2))) := by
  have hp0 : 0 ≤ p := by linarith
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hratio : p * (1 - p) < 1 / 4 := by
    nlinarith [sq_pos_of_pos (show 0 < 2 * p - 1 by linarith)]
  have hx : p * (1 - p) * z ^ 2 < 1 / 4 :=
    (mul_le_of_le_one_right (by positivity : 0 ≤ p * (1 - p)) (by nlinarith)).trans_lt hratio
  calc
    _ = ∑' i : ℕ, (p * z) * ((catalan i : ℝ) * (p * (1 - p) * z ^ 2) ^ i) := by
      apply tsum_congr
      intro i
      rw [hitMass_eq_catalan, pow_succ z (2 * i), pow_mul z 2 i]
      simp only [mul_pow]
      ring
    _ = _ := by
      rw [tsum_mul_left, catalan_tsum (by positivity) hx]
      ring

theorem tsum_hitMass {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) :
    ∑' i : ℕ, hitMass p i = 1 := by
  have hs : Real.sqrt (1 - 4 * (p * (1 - p))) = 2 * p - 1 := by
    rw [show 1 - 4 * (p * (1 - p)) = (2 * p - 1) ^ 2 by ring,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith)]
  simpa [hs, show 1 + (2 * p - 1) = 2 * p by ring,
    show 2 * p ≠ 0 by linarith] using hitMass_transform hp hp1 (z := 1) zero_le_one le_rfl

theorem hitMass_laplace {p y : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (hy : 1 ≤ y) :
    (∑' i : ℕ, hitMass p i * y⁻¹ ^ (2 * i + 1)) =
      (y - Real.sqrt (y ^ 2 - 4 * p * (1 - p))) / (2 * (1 - p)) := by
  have hy0 : 0 < y := by linarith
  have hd : 0 ≤ y ^ 2 - 4 * p * (1 - p) := by
    nlinarith [sq_nonneg (2 * p - 1), mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ y + 1 by linarith)]
  have hr :
      Real.sqrt (1 - 4 * (p * (1 - p) * y⁻¹ ^ 2)) =
        Real.sqrt (y ^ 2 - 4 * p * (1 - p)) / y := by
    rw [show 1 - 4 * (p * (1 - p) * y⁻¹ ^ 2) =
        (y ^ 2 - 4 * p * (1 - p)) / y ^ 2 by field_simp, Real.sqrt_div hd,
      Real.sqrt_sq_eq_abs, abs_of_pos hy0]
  rw [hitMass_transform hp hp1.le (inv_nonneg.mpr hy0.le) (inv_le_one_of_one_le₀ hy), hr]
  have hsq := Real.sq_sqrt hd
  have ht : 0 ≤ Real.sqrt (y ^ 2 - 4 * p * (1 - p)) := Real.sqrt_nonneg _
  set t := Real.sqrt (y ^ 2 - 4 * p * (1 - p))
  field_simp [hy0.ne', sub_ne_zero.mpr hp1.ne.symm,
    show 1 + t / y ≠ 0 by positivity]
  linear_combination hsq

end MO314793
