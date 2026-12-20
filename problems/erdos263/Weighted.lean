import NearDouble
import Overshoot

/-! Dyadic weights at future minima. The recursive product squares all
previous factors when a new one is appended. -/
namespace Weighted263
open Filter Topology Budget263 Density263 Joint263 Overshoot263

noncomputable def weight (F : ℕ → ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => weight F m k ^ 2 * F (m+k)

theorem iterate (F Y : ℕ → ℝ) (m : ℕ)
    (fp : ∀ i ≥ m, 1 ≤ F i) (lo : ∀ i ≥ m, 1/2 ≤ Y i)
    (s : ∀ i ≥ m, Y (i+1)*F i < Y i^2) (k : ℕ) :
    weight F m (k+1) < Y m ^ (2^(k+1) : ℕ) := by
  have yl := Overshoot263.floor Y m lo (fun i hi =>
    (le_mul_of_one_le_right (by linarith [lo (i+1) (by omega)]) (fp i hi)).trans (s i hi).le)
  have aux (j : ℕ) : 1 ≤ weight F m j ∧
      weight F m j * Y (m+j) ≤ Y m ^ (2^j : ℕ) := by
    induction j with
    | zero => simp [weight]
    | succ j ih =>
      rw [weight,pow_succ (2:ℕ),pow_mul,← Nat.add_assoc]
      have p := one_le_pow₀ ih.1 (n := 2)
      refine ⟨one_le_mul_of_one_le_of_one_le p (fp _ (by omega)),?_⟩
      rw [mul_assoc,mul_comm (F _)]
      refine le_trans (mul_le_mul_of_nonneg_left (s _ (by omega)).le (sq_nonneg _)) ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (by linarith [ih.1])
        (by linarith [yl (m+j) (by omega)])) ih.2 _
  obtain ⟨p,h⟩ := aux k
  have z := lt_of_le_of_lt (le_mul_of_one_le_left
    (show 0 ≤ F (m+k) by linarith [fp (m+k) (by omega)])
    (yl (m+k+1) (by omega))) (s (m+k) (by omega))
  rw [weight,pow_succ (2:ℕ),pow_mul]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_left z (pow_pos (by linarith : 0 < weight F m k) 2)) ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith [yl (m+k) (by omega)])) h _

noncomputable def factor (b U : ℕ → ℕ) (m i : ℕ) : ℝ :=
  shared b i * (U i:ℝ) / U m

theorem bound {b u v g U : ℕ → ℕ} (h : Orbit b u v g U) (hb : ∀ i, 0 < b i)
    {m : ℕ} (low : Low U m) (lo : ∀ i ≥ m, 1/2 ≤ B b i)
    (big : ∀ i ≥ m, rate b (i+1) < b i) (k : ℕ) :
    weight (factor b U m) m (k+1) < B b m ^ (2^(k+1) : ℕ) := by
  let Y (i : ℕ) := B b i * (U i:ℝ) / U m
  have p (i : ℕ) : 0 < (U i:ℝ) := by
    exact_mod_cast Nat.pos_of_mul_pos_left (show 0 < u i*U i from h.flow.hp _)
  have ge (i : ℕ) (hi : m ≤ i) : (U m:ℝ) ≤ U i := by exact_mod_cast low i hi
  have f (i : ℕ) (hi : m ≤ i) : 1 ≤ factor b U m i := by
    have d : (1:ℝ) ≤ shared b i := by
      exact_mod_cast (show 1 ≤ shared b i from Nat.gcd_pos_of_pos_right _ (hb i))
    exact (one_le_div (p m)).mpr ((ge i hi).trans (le_mul_of_one_le_left (p i).le d))
  have y (i : ℕ) (hi : m ≤ i) : 1/2 ≤ Y i :=
    (le_div_iff₀ (p m)).mpr (mul_le_mul (lo i hi) (ge i hi) (p m).le (by linarith [lo i hi]))
  have s (i : ℕ) (hi : m ≤ i) : Y (i+1)*factor b U m i < Y i^2 := by
    unfold Y factor
    rw [div_mul_div_comm,div_pow,sq (U m:ℝ)]
    apply div_lt_div_of_pos_right _ (mul_pos (p m) (p m))
    have z := mul_lt_mul_of_pos_right (inputStep h i (big i hi)) (pow_pos (p i) 2)
    linear_combination z + B b (i+1)*(U i:ℝ)*(NearDouble263.scaled h i)
  simpa only [show Y m = B b m from mul_div_cancel_right₀ _ (p m).ne'] using iterate _ Y m f y s k

#print axioms iterate
#print axioms bound
end Weighted263
