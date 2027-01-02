module

public import ReflectedPrimes.Analytic

@[expose] public section

open Filter Asymptotics Finset
open Real (log exp sqrt)
open scoped Topology
noncomputable section
namespace Reflected

/-! Bounds uniform in all ranks between n/2 and 2n. -/

theorem rank_eventual : ∀ᶠ k : ℕ in atTop,
    3/4 * ((k:ℝ) * log k) ≤ (Nat.nth Nat.Prime k : ℝ) ∧
    (Nat.nth Nat.Prime k : ℝ) ≤ 2 * ((k:ℝ) * log k) := by
  obtain ⟨φ,hφ,e⟩ := Nat.isEquivalent_nth_prime.exists_eq_mul
  filter_upwards [e, hφ.eventually (Ioo_mem_nhds (show (3:ℝ)/4 < 1 by norm_num)
    (show (1:ℝ) < 2 by norm_num)), eventually_ge_atTop 1] with k ek hk hl
  change (Nat.nth Nat.Prime k : ℝ) = φ k * ((k:ℝ) * log k) at ek
  have t := mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
    (Real.log_nonneg (show 1 ≤ (k:ℝ) by exact_mod_cast hl))
  rw [ek]
  exact ⟨mul_le_mul_of_nonneg_right hk.1.le t, mul_le_mul_of_nonneg_right hk.2.le t⟩

/-- Uniformity in the rank will allow us to choose the scale only after n. -/
theorem rank_uniform : ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, n ≤ 2*i → i ≤ 2*n →
    (n:ℝ) * log n ≤ 8 * p i ∧ p i ≤ 8 * (n:ℝ) * log n ∧
    (n:ℝ) ≤ p i ∧ log n ≤ 2 * log (p i) ∧ log (p i) ≤ 2 * log n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp rank_eventual
  have cast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (3*N+12),
    cast.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 8),
    cast.eventually (TauCeti.Real.eventually_const_mul_log_pow_le 8 1 1)] with n hn hn' small
  simp only [one_mul, pow_one] at small
  intro i hi hj
  let k := i-1
  have hk : N ≤ k := by dsimp [k]; omega
  have h₁ : 3 ≤ (k:ℝ) := by exact_mod_cast (show 3 ≤ k by dsimp [k]; omega)
  have h₂ : (n:ℝ) ≤ 3 * k := by exact_mod_cast (show n ≤ 3*k by dsimp [k]; omega)
  have h₃ : (k:ℝ) ≤ 2 * n := by exact_mod_cast (show k ≤ 2*n by dsimp [k]; omega)
  have np : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have hl := Real.log_le_log (show (0:ℝ) < n by linarith)
    (show (n:ℝ) ≤ k^2 by nlinarith)
  have hu := Real.log_le_log (show (0:ℝ) < k by linarith)
    (show (k:ℝ) ≤ n^2 by nlinarith)
  rw [Real.log_pow] at hl hu
  norm_num at hl hu
  obtain ⟨lower, upper⟩ := hN k hk
  have lr : (n:ℝ) * log n ≤ 8 * p i := by
    calc
      _ ≤ 3 * k * (2 * log k) := by gcongr
      _ = 8 * (3/4 * ((k:ℝ) * log k)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left lower (by norm_num)
  have ur : p i ≤ 8 * (n:ℝ) * log n := by
    calc
      _ ≤ 2 * ((k:ℝ) * log k) := upper
      _ ≤ 2 * (2 * n * (2 * log n)) := by gcongr
      _ = _ := by ring
  have lb : (n:ℝ) ≤ p i := by nlinarith
  have ub : p i ≤ (n:ℝ)^2 := by nlinarith
  have a := Real.log_le_log (show (0:ℝ) < n by linarith) lb
  have b := Real.log_le_log (p_pos i) ub
  rw [Real.log_pow] at b
  norm_num at b
  exact ⟨lr,ur,lb,by linarith,b⟩

end Reflected
