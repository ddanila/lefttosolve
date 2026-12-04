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

end MO314793
