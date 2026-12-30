import OMAStatements.S_mo_346877

/-!
Comparison with Daniel Kmita and Carlos Lizama, Theorem 2.1, p. 3.
https://hexagonmath.org/pdf/2612.12523v1#page=3
The paper's Euclidean approximation result is an explicit premise.
The estimates at the end are independent checks of scalar steps.
-/

open OMA.S_mo_346877
namespace EuclideanApprox

abbrev Plane := EuclideanSpace ℝ (Fin 2)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every operator from the zero space attains its norm on the closed ball. -/
theorem zeroDomain [Subsingleton X] (T : X →L[ℝ] Plane) :
    T ∈ NormAttaining X := by
  have h : T = 0 := by
    ext x
    rw [Subsingleton.elim x (0 : X)]
    simp
  exact ⟨0, by simp, by simp [h]⟩

theorem unitCriterion [Nontrivial X] (T : X →L[ℝ] Plane) :
    T ∈ NormAttaining X ↔ ∃ x : X, ‖x‖ = 1 ∧ ‖T x‖ = ‖T‖ := by
  constructor
  · rintro ⟨x, hx, ht⟩
    by_cases h : T = 0
    · obtain ⟨y, hy⟩ := exists_ne (0 : X)
      refine ⟨(‖y‖⁻¹ : ℝ) • y, ?_, by simp [h]⟩
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)
    · refine ⟨x, le_antisymm hx ?_, ht⟩
      apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr h)).mp
      rw [mul_one]
      exact ht ▸ T.le_opNorm x
  · rintro ⟨x, hx, ht⟩
    exact ⟨x, hx.le, ht⟩

/-- The nonzero real-domain result on page 3, including range preservation. -/
def PlaneApproximation : Prop :=
  ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [Nontrivial Y] (T : Y →L[ℝ] Plane) (ε : ℝ), 0 < ε →
    ∃ (S : Y →L[ℝ] Plane) (x : Y), ‖x‖ = 1 ∧ ‖S - T‖ < ε ∧
      ‖S x‖ = ‖S‖ ∧ Set.range S = Set.range T

theorem density (h : PlaneApproximation) : type_of% @OMA.S_mo_346877.main := by
  intro Y _ _ _ T
  cases subsingleton_or_nontrivial Y with
  | inl hs =>
    exact subset_closure (zeroDomain T)
  | inr hn =>
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨S, x, hx, hST, he, _⟩ := h Y T ε hε
    refine ⟨S, ⟨x, hx.le, he⟩, ?_⟩
    rwa [dist_comm, dist_eq_norm]

/-- The antiderivative behind the uniform heat-time bound in Lemma 5.1. -/
theorem heat (u v : ℝ) (hu : 0 ≤ u) (hv : 0 < v) :
    HasDerivAt (fun t : ℝ => t^2 / (t + v/2)^2) (u*v / (u + v/2)^3) u := by
  have hn : (u + v/2) ≠ 0 := by positivity
  convert ((hasDerivAt_id' u).pow 2).div (((hasDerivAt_id' u).add_const (v/2)).pow 2)
    (pow_ne_zero 2 hn) using 1
  all_goals try rfl
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- The local quadratic estimate in section 7, with c = α² b'. -/
theorem localBound {c s r : ℝ} (hs : |s| ≤ r) (hc : c + c^2*r^2/4 ≤ 1) :
    (1 + c*s^2/2)^2 ≤ 1 + s^2 := by
  have h : s^2 ≤ r^2 := by simpa using pow_le_pow_left₀ (abs_nonneg s) hs 2
  have h' : c + c^2*s^2/4 ≤ 1 := by
    nlinarith only [hc, mul_le_mul_of_nonneg_left h (sq_nonneg c)]
  nlinarith only [mul_le_mul_of_nonneg_left h' (sq_nonneg s)]

/-- Large-angle case in section 7. -/
theorem away {r u v α : ℝ} (hr : 0 < r) (hn : u^2 + v^2 = 1)
    (hv : r * |u| < |v|) (ha : α^2 < 1) :
    u^2 + (α*v)^2 < 1 - (1-α^2)*r^2/(1+r^2) := by
  have h : r^2*u^2 < v^2 := by
    have := pow_lt_pow_left₀ hv (show 0 ≤ r * |u| by positivity) (by decide : 2 ≠ 0)
    simpa [mul_pow] using this
  have he : r^2/(1+r^2) < v^2 := by
    rw [div_lt_iff₀ (by positivity : 0 < 1+r^2)]
    nlinarith [congrArg (fun z : ℝ => r^2*z) hn]
  rw [mul_div_assoc]
  nlinarith only [hn, mul_lt_mul_of_pos_left he (sub_pos.mpr ha)]

theorem coords (y : Plane) : ‖y‖^2 = (y 0)^2 + (y 1)^2 := by
  simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs]

/-- Recover norm attainment once the two angular bounds are established. -/
theorem recover (S : X →L[ℝ] Plane) (x₀ : X) (hx₀ : ‖x₀‖ = 1)
    (ha : (S x₀) 0 = 1)
    (h : ∀ u v : ℝ, u^2 + v^2 = 1 → ∀ x : X,
      u * (S x) 0 + v * (S x) 1 ≤ ‖x‖) :
    ‖S‖ = 1 ∧ S ∈ NormAttaining X := by
  have contraction : ‖S‖ ≤ 1 := by
    apply S.opNorm_le_bound zero_le_one
    intro x
    rw [one_mul]
    by_cases hz : S x = 0
    · simp [hz]
    have hn : 0 < ‖S x‖ := norm_pos_iff.mpr hz
    have hdir : ((S x) 0 / ‖S x‖)^2 + ((S x) 1 / ‖S x‖)^2 = 1 := by
      rw [div_pow, div_pow, ← add_div, ← coords, div_self (by positivity)]
    refine le_trans (le_of_eq ?_) (h _ _ hdir x)
    field_simp
    nlinarith only [coords (S x)]
  have he : 1 ≤ ‖S x₀‖ := by
    have e := coords (S x₀)
    rw [ha] at e
    nlinarith [norm_nonneg (S x₀), sq_nonneg ((S x₀) 1)]
  have le := S.le_opNorm x₀
  rw [hx₀, mul_one] at le
  exact ⟨le_antisymm contraction (he.trans le), x₀, hx₀.le,
     le_antisymm le (contraction.trans he)⟩

/-- Combine the near-axis tangent estimate and far-axis rotation estimate
    into a contraction attaining its norm. The second row of S already
    includes the shrinkage factor, and c is the quadratic coefficient. -/
theorem patch (S : X →L[ℝ] Plane) (x₀ : X) (hx₀ : ‖x₀‖ = 1)
    (ha : (S x₀) 0 = 1) {r c α η : ℝ} (hr : 0 < r)
    (hc : c + c^2*r^2/4 ≤ 1) (halpha : α^2 < 1)
    (he : η ≤ 1 - Real.sqrt (1 - (1-α^2)*r^2/(1+r^2)))
    (near : ∀ s : ℝ, |s| ≤ r → ∀ x : X,
      |(S x) 0 + s * (S x) 1| ≤ (1+c*s^2/2)*‖x‖)
    (far : ∀ u v : ℝ, u^2 + v^2 = 1 → ∀ x : X,
      u * (S x) 0 + v * (S x) 1 ≤ (Real.sqrt (u^2 + (α*v)^2) + η) * ‖x‖) :
    ‖S‖ = 1 ∧ S ∈ NormAttaining X := by
  apply recover S x₀ hx₀ ha
  intro u v huv x
  by_cases hv : |v| ≤ r * |u|
  · have hu : u ≠ 0 := by
      intro hz
      have hv0 : v = 0 := abs_nonpos_iff.mp (by simpa [hz] using hv)
      simp [hz, hv0] at huv
    have hs : |v/u| ≤ r := by
      rw [abs_div, div_le_iff₀ (abs_pos.mpr hu)]
      exact hv
    have hm : |u| * (1+c*(v/u)^2/2) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left (localBound hs hc) (sq_nonneg u)
      rw [mul_add, mul_one, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hu),
        huv] at h
      have hsq : (|u| * (1+c*(v/u)^2/2))^2 ≤ 1 := by
        simpa only [mul_pow, sq_abs, div_pow] using h
      nlinarith
    calc
      _ = u * ((S x) 0 + v/u * (S x) 1) := by field_simp
      _ ≤ |u * ((S x) 0 + v/u * (S x) 1)| := le_abs_self _
      _ ≤ |u| * ((1+c*(v/u)^2/2) * ‖x‖) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (near _ hs x) (abs_nonneg _)
      _ ≤ ‖x‖ := by rw [← mul_assoc]; exact mul_le_of_le_one_left (norm_nonneg _) hm
  · have h := Real.sqrt_le_sqrt (away hr huv (lt_of_not_ge hv) halpha).le
    exact (far _ _ huv x).trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith))

#print axioms patch

#print axioms heat
#print axioms localBound
#print axioms away
#print axioms coords
#print axioms recover

#print axioms zeroDomain
#print axioms unitCriterion
#print axioms density

end EuclideanApprox
