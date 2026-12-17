import OMAReductions.R_mo_178693_R1

open OMA.S_mo_178693
open scoped InnerProductSpace

noncomputable section
namespace Latitude

def flat (x : E) : E := WithLp.toLp 2 ![x 0, x 1, 0]
def axis (x : E) : E := WithLp.toLp 2 ![0, 0, x 2]
def turn (x : E) : E := WithLp.toLp 2 ![-x 1, x 0, 0]
def rot (s : ℝ) (x : E) : E :=
  Real.cos s • flat x + Real.sin s • turn x + axis x

lemma stays (s : ℝ) (x : E) (hx : x ∈ sphere) : rot s x ∈ sphere := by
  simp only [sphere, Metric.mem_sphere, dist_zero_right] at hx ⊢
  have eq : ‖rot s x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, rot, flat, turn, axis,
      Real.norm_eq_abs, sq_abs]
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq s
  rw [hx] at eq
  nlinarith [norm_nonneg (rot s x)]

lemma generates (X : E → E) (f : ℝ → ℝ)
    (h : ∀ x ∈ sphere, X x = f (x 2) • turn x) :
    GeneratesFlow X (fun t x => rot (f (x 2) * t) x) := by
  intro x hx
  constructor
  · ext i
    fin_cases i <;> simp [rot, flat, turn, axis]
  intro t
  have hs := stays (f (x 2) * t) x hx
  refine ⟨hs, ?_⟩
  have hd : HasDerivAt (fun s : ℝ => f (x 2) * s) (f (x 2)) t := by
    simpa using (hasDerivAt_id' t).const_mul (f (x 2))
  rw [h _ hs]
  convert ((hd.cos.smul_const (flat x)).add
    (hd.sin.smul_const (turn x))).add_const (axis x) using 1 <;> try rfl
  ext i
  fin_cases i <;> simp [rot, flat, turn, axis] <;> ring

lemma model (x : E) :
    compactified (-MvPolynomial.X 1) (MvPolynomial.X 0) x = turn x := by
  have orth : ⟪x, turn x⟫_ℝ = 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_succ, turn]
    ring
  simp [compactified, show ⟪x, (WithLp.toLp 2 ![-x 1, x 0, 0] : E)⟫_ℝ = 0 from orth, turn]

end Latitude

open Latitude in
theorem OMA.solution : OMA.R_mo_178693_R1.H1 := by
  intro X f _ h
  refine ⟨fun t x => rot (f (x 2) * t) x, fun t x => rot (1 * t) x,
    generates X f h, generates _ (fun _ => 1) ?_, ?_⟩
  · intro x _
    rw [model, one_smul]
  · intros
    simp
