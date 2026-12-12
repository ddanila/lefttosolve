import Mathlib

namespace Erdos99Local

variable {V I : Type*} [Fintype V] [Fintype I]

/-- At each vertex away from the crease, choose the side of a hinge that
vanishes on the vertex and its neighbors. The other coefficients are
nonnegative, so the resulting load is nonnegative there. -/
theorem hinge_load (M : V → V → ℝ) (h : V → ℝ) (a b : V)
    (flip : ∀ i, i ≠ a → i ≠ b → ∃ g : V → ℝ,
      (∀ j, 0 ≤ g j) ∧ (∀ j, M i j < 0 → g j = 0) ∧
      ∑ j, M i j * (g j - h j) = 0) :
    ∀ i, i ≠ a → i ≠ b → 0 ≤ ∑ j, M i j * h j := by
  intro i ha hb
  obtain ⟨g, hg, hz, he⟩ := flip i ha hb
  simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at he
  rw [← he]
  refine Finset.sum_nonneg fun j _ => ?_
  rcases lt_or_ge (M i j) 0 with hn | hn
  · rw [hz j hn, mul_zero]
  · exact mul_nonneg hn (hg j)

/-- A second noncrossing hinge can be flipped so it vanishes at both
endpoints of the first crease. Flipping changes heights by a null vector. -/
theorem hinge_pair (M : V → V → ℝ) (symm : ∀ i j, M i j = M j i)
    (h f g : V → ℝ) (a b : V)
    (load : ∀ i, i ≠ a → i ≠ b → 0 ≤ ∑ j, M i j * h j)
    (hg : ∀ i, 0 ≤ g i) (ha : g a = 0) (hb : g b = 0)
    (flip : ∀ i, ∑ j, M i j * (g j - f j) = 0) :
    0 ≤ ∑ i, f i * ∑ j, M i j * h j := by
  have he : ∑ i, (g i - f i) * ∑ j, M i j * h j = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    convert congrArg (fun t : ℝ => t * h j) (flip j) using 1
    · simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [symm i j]; ring
    · simp
  simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at he
  rw [← he]
  refine Finset.sum_nonneg fun i _ => ?_
  by_cases ia : i = a
  · simp [ia, ha]
  by_cases ib : i = b
  · simp [ib, hb]
  exact mul_nonneg (hg i) (load i ia ib)

/-- If the lower hull expresses the heights modulo the nullspace as a
finite sum of compatible folds (with positive scales absorbed in the
folds), the quadratic energy is nonnegative. -/
theorem hinge_energy (M : V → V → ℝ) (symm : ∀ i j, M i j = M j i)
    (f : V → ℝ) (h : I → V → ℝ) (a b : I → V)
    (localFlip : ∀ r i, i ≠ a r → i ≠ b r → ∃ g : V → ℝ,
      (∀ j, 0 ≤ g j) ∧ (∀ j, M i j < 0 → g j = 0) ∧
      ∑ j, M i j * (g j - h r j) = 0)
    (compatible : ∀ r s, ∃ g : V → ℝ, (∀ i, 0 ≤ g i) ∧
      g (a r) = 0 ∧ g (b r) = 0 ∧ ∀ i, ∑ j, M i j * (g j - h s j) = 0)
    (rep : ∀ i, ∑ j, M i j * f j = ∑ r, ∑ j, M i j * h r j) :
    0 ≤ ∑ i, f i * ∑ j, M i j * f j := by
  have swap (x y : V → ℝ) :
      ∑ i, x i * ∑ j, M i j * y j = ∑ i, y i * ∑ j, M i j * x j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [symm i j]; ring
  simp_rw [rep, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun r _ => ?_
  simp only [← Finset.mul_sum]
  rw [swap f (h r)]
  simp_rw [rep, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun s _ => ?_
  simp only [← Finset.mul_sum]
  obtain ⟨g, hg, ha, hb, hf⟩ := compatible s r
  exact hinge_pair M symm (h s) (h r) g (a s) (b s)
    (hinge_load M (h s) (a s) (b s) (localFlip s)) hg ha hb hf

#print axioms hinge_load
#print axioms hinge_pair
#print axioms hinge_energy
end Erdos99Local
