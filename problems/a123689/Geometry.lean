import Mathlib

namespace A123689
open Set

def centers (p : ℤ × ℤ) (r : ℝ) : Set (ℝ × ℝ) :=
  {c | ((p.1 : ℝ) - c.1)^2 + ((p.2 : ℝ) - c.2)^2 ≤ r^2}

/-- A lattice point covered at every vertex is covered throughout the cell. -/
theorem centers_convex (p : ℤ × ℤ) (r : ℝ) : Convex ℝ (centers p r) := by
  intro x hx y hy a b ha hb hab
  simp only [centers, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at hx hy ⊢
  have h := mul_nonneg (mul_nonneg ha hb)
    (add_nonneg (sq_nonneg (x.1 - y.1)) (sq_nonneg (x.2 - y.2)))
  have he (z u v : ℝ) :
      (z - (a*u + b*v))^2 =
        a*(z-u)^2 + b*(z-v)^2 - a*b*(u-v)^2 := by
    linear_combination
      (a*u^2 + b*v^2 - z^2) * hab
  rw [he, he]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
    congrArg (fun t : ℝ => t * r^2) hab]

theorem covers_cell {p : ℤ × ℤ} {r : ℝ} {verts : Set (ℝ × ℝ)} {c : ℝ × ℝ}
    (hv : verts ⊆ centers p r) (hc : c ∈ convexHull ℝ verts) : c ∈ centers p r :=
  convexHull_min hv (centers_convex p r) hc

end A123689
