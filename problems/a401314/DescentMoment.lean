import Mathlib

open scoped BigOperators

namespace A401314

/-- The nontrivial affine branches permute the residue classes modulo
any power of two after division by their branch modulus. -/
theorem affine_three_bijective (k : ℕ) (b : ZMod (2^k)) :
    Function.Bijective (fun z : ZMod (2^k) => 3*z+b) := by
  have hc : Nat.Coprime 3 (2^k) := (show Nat.Coprime 3 2 by decide).pow_right k
  let u := ZMod.unitOfCoprime 3 hc
  have hu : (u : ZMod (2^k)) = 3 := by
    exact ZMod.coe_unitOfCoprime 3 hc
  rw [← hu]
  exact (Equiv.addRight b).bijective.comp u.mulLeft_bijective

noncomputable def weight (b : Fin 3) : ℝ := ![(1/2 : ℝ), 1/4, 1/4] b

noncomputable def slope (b : Fin 3) : ℝ := ![(3/2 : ℝ), 3/4, 1/4] b

theorem weighted_sqrt_bound :
    (∑ b : Fin 3, weight b * Real.sqrt (slope b)) ≤ 24/25 := by
  have h₁ : Real.sqrt (3/2 : ℝ) ≤ 123/100 := by
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 3/2 by norm_num)
    nlinarith [Real.sqrt_nonneg (3/2 : ℝ)]
  have h₂ : Real.sqrt (3/4 : ℝ) ≤ 87/100 := by
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 3/4 by norm_num)
    nlinarith [Real.sqrt_nonneg (3/4 : ℝ)]
  have h₃ : Real.sqrt (1/4 : ℝ) ≤ 1/2 := by
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 1/4 by norm_num)
    nlinarith [Real.sqrt_nonneg (1/4 : ℝ)]
  rw [Fin.sum_univ_three]
  change (1/2 : ℝ) * Real.sqrt (3/2) + (1/4) * Real.sqrt (3/4) +
    (1/4) * Real.sqrt (1/4) ≤ 24/25
  linarith

/-- The probability weight of itineraries with slope at least one
is bounded by the t-th power of the one-step square-root moment. -/
theorem expanding_weight_bound (t : ℕ) :
    (∑ w ∈ (Finset.univ : Finset (Fin t → Fin 3)).filter
        (fun w => 1 ≤ ∏ i, Real.sqrt (slope (w i))),
      ∏ i, weight (w i)) ≤ (24/25 : ℝ)^t := by
  classical
  have hweight (b : Fin 3) : 0 ≤ weight b := by
    fin_cases b <;> norm_num [weight]
  have hsum : 0 ≤ ∑ b : Fin 3, weight b * Real.sqrt (slope b) :=
    Finset.sum_nonneg fun b _ => mul_nonneg (hweight b) (Real.sqrt_nonneg _)
  let W := (Finset.univ : Finset (Fin t → Fin 3))
  let good := W.filter (fun w => 1 ≤ ∏ i, Real.sqrt (slope (w i)))
  calc
    (∑ w ∈ good, ∏ i, weight (w i)) ≤
        ∑ w ∈ good, (∏ i, weight (w i)) * (∏ i, Real.sqrt (slope (w i))) := by
      apply Finset.sum_le_sum
      intro w hw
      exact le_mul_of_one_le_right (Finset.prod_nonneg fun i _ => hweight (w i))
        (Finset.mem_filter.mp hw).2
    _ ≤ ∑ w ∈ W, (∏ i, weight (w i)) * (∏ i, Real.sqrt (slope (w i))) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro w _ _
      exact mul_nonneg (Finset.prod_nonneg fun i _ => hweight (w i))
        (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _)
    _ = (∑ b : Fin 3, weight b * Real.sqrt (slope b))^t := by
      simp only [W, ← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun (_ : Fin t) b => weight b * Real.sqrt (slope b))]
      simp
    _ ≤ (24/25 : ℝ)^t := pow_le_pow_left₀ hsum weighted_sqrt_bound _

#print axioms expanding_weight_bound

end A401314
