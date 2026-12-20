import Joint

/-! A bound on positive jumps charges the full height of every cancellation
against the length of the interval, even across intervening decreases. -/
namespace Recovery263
open Filter Topology Finset Joint263
variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem charge {K : ℕ} (cap : ∀ᶠ i in atTop, u (i+1) ≤ u i + K) :
    ∀ᶠ m in atTop, ∀ n ≥ m,
      (∑ i ∈ Ico m n, if 1 < g i then u i else 0) + 3*u n ≤
        3*u m + 3*K*(n-m) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (cap.and (h.limit.eventually (gt_mem_nhds (show (1:ℝ) < 4/3 by norm_num))))
  filter_upwards [eventually_ge_atTop N] with m hm
  intro n mn
  induction n, mn using Nat.le_induction with
  | base => simp
  | succ n le ih =>
    obtain ⟨small,r⟩ := hN n (hm.trans le)
    have step : (if 1 < g n then u n else 0) + 3*u (n+1) ≤ 3*u n + 3*K := by
      split
      · rename_i large
        have l : (2:ℝ) ≤ g n := by exact_mod_cast (show 2 ≤ g n by omega)
        have a : (3:ℝ)*u (n+1) ≤ 2*u n := by
          nlinarith [h.ru n, mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α := ℝ) (u (n+1))),
            mul_le_mul_of_nonneg_right r.le (Nat.cast_nonneg (α := ℝ) (u n))]
        have d : 3*u (n+1) ≤ 2*u n := by exact_mod_cast a
        omega
      · omega
    rw [sum_Ico_succ_top le,show n+1-m = n-m+1 by omega,mul_add,mul_one]
    omega

theorem returnTime {K : ℕ} (cap : ∀ᶠ i in atTop, u (i+1) ≤ u i + K) :
    ∀ᶠ i in atTop, ∀ n ≥ i+1, u i ≤ u n → u i ≤ u (i+1) + K*(n-(i+1)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (charge h cap)
  filter_upwards [eventually_ge_atTop N] with i hi
  intro n hn ret
  have t := hN (i+1) (by omega) n hn
  rw [mul_assoc] at t
  omega

#print axioms charge
#print axioms returnTime
end Recovery263
