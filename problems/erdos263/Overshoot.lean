import FirstGain
import Tracking

/-! A one-sided test at every product minimum. The proof uses all future
partial rate products, and only a lower band on future dyadic inputs. -/
namespace Overshoot263
open Filter Topology Finset Budget263 Joint263 ReducedSeries263

noncomputable def B (b : ℕ → ℕ) (i : ℕ) := (b i:ℝ) / A i

theorem floor (Y : ℕ → ℝ) (m : ℕ)
    (lo : ∀ i ≥ m, 1/2 ≤ Y i) (step : ∀ i ≥ m, Y (i+1) ≤ Y i ^ 2) :
    ∀ i ≥ m, 1 ≤ Y i := by
  intro i hi
  by_contra! less
  have yp : 0 ≤ Y i := by linarith [lo i hi]
  have z : Tendsto (fun n : ℕ => Y i ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one yp less
  have decay (j : ℕ) : Y (i+j) ≤ Y i ^ (j+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have p : 0 ≤ Y (i+j) := by linarith [lo (i+j) (by omega)]
      have l := ih.trans (pow_le_of_le_one yp less.le (Nat.succ_ne_zero j))
      rw [pow_succ (Y i) (j+1), ← Nat.add_assoc]
      exact (step _ (by omega)).trans (by rw [sq]; exact mul_le_mul ih l p (by positivity))
  obtain ⟨j,hj⟩ := eventually_atTop.1 (z.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))
  exact (hj _ (Nat.le_succ j)).not_ge ((lo (i+j) (by omega)).trans (decay j))

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem inputStep (i : ℕ) (big : rate b (i+1) < b i) :
    rate b i * B b (i+1) < B b i ^ 2 := by
  have e := Reduced263.consecutive (h.move i).2.1 (h.move i).2.2 (h.move (i+1)).2.1
  have f : (b i:ℝ)^2*u i + g i*(g (i+1):ℝ)*u (i+2) =
      (b i+(b (i+1):ℝ))*g i*u (i+1) := by exact_mod_cast e
  have p (j : ℕ) : 0 < (u j:ℝ) := by
    exact_mod_cast Nat.pos_of_mul_pos_right (show 0 < u j*U j from h.flow.hp _)
  have gp : (0:ℝ) < g i := by exact_mod_cast (h.move i).1
  have t : rate b i * (b (i+1):ℝ) < (b i:ℝ) ^ (2:ℕ) := by
    apply lt_of_mul_lt_mul_right _ (p i).le
    have d := mul_lt_mul_of_pos_right big (mul_pos gp (p (i+1)))
    linear_combination d - f - (b (i+1):ℝ)*h.ru i + (g i:ℝ)*h.ru (i+1)
  unfold B
  rw [ReducedSeries263.square,div_pow,← mul_div_assoc]
  exact div_lt_div_of_pos_right t (pow_pos (ap i) 2)

theorem overshoot {m : ℕ} (low : Low (height u U) m)
    (lo : ∀ i ≥ m, 1/2 ≤ B b i)
    (big : ∀ i ≥ m, rate b (i+1) < b i) :
    rate b m < B b m ^ 4 := by
  let G (i : ℕ) := ∏ j ∈ Ico m i, rate b j
  let Y (i : ℕ) := B b i * G i
  have gp (i : ℕ) : 0 < G i := prod_pos fun j _ => h.flow.rp j
  have ge (i : ℕ) (hi : m ≤ i) : 1 ≤ G i := by
    have one : (1:ℝ) ≤ ((∏ j ∈ Ico m i, cost g b j : ℕ):ℝ) := by
      exact_mod_cast (show 1 ≤ ∏ j ∈ Ico m i, cost g b j from prod_pos fun j _ => h.flow.cp j)
    have t : 1 ≤ G i ^ 2 := one.trans (bound h.flow low hi)
    nlinarith [gp i]
  have small (i : ℕ) (hi : m ≤ i) : Y (i+1)*G i < Y i ^ 2 := by
    have e : G (i+1) = G i * rate b i := prod_Ico_succ_top hi _
    unfold Y
    rw [e,mul_pow]
    have cmp := mul_lt_mul_of_pos_right (inputStep h i (big i hi)) (pow_pos (gp i) 2)
    exact lt_of_eq_of_lt (by ring) cmp
  have yl (i : ℕ) (hi : m ≤ i) : 1/2 ≤ Y i :=
    (lo i hi).trans (le_mul_of_one_le_right (by linarith [lo i hi]) (ge i hi))
  have lower := floor Y m yl (fun i hi => lt_of_le_of_lt
    (le_mul_of_one_le_right (by linarith [yl (i+1) (by omega)]) (ge i hi)) (small i hi) |>.le)
  have s := small m le_rfl
  have d := small (m+1) (by omega)
  have e : G m = 1 := by simp [G]
  have f : G (m+1) = rate b m := by simp [G,prod_Ico_succ_top]
  rw [e,mul_one,show Y m = B b m by simp [Y,e]] at s
  rw [f] at d
  rw [show (4:ℕ) = 2*2 by decide,pow_mul]
  exact lt_trans (lt_of_le_of_lt (le_mul_of_one_le_left (h.flow.rp m).le
    (lower (m+2) (by omega))) d)
    (pow_lt_pow_left₀ s (by linarith [lower (m+1) (by omega)]) (by decide))

#print axioms floor
#print axioms inputStep
#print axioms overshoot
end Overshoot263
