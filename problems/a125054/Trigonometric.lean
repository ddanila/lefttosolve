import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Moments
import Entringer

namespace A125054

open Filter Finset Real
open scoped Topology

noncomputable def secant (x : ℝ) : ℝ := (cos x)⁻¹

noncomputable def secantAddTangent : ℝ → ℝ := secant + tan

theorem secant_smooth (n : Nat) : ContDiffAt ℝ n secant 0 :=
  Real.contDiff_cos.contDiffAt.inv (by simp)

theorem tangent_smooth (n : Nat) : ContDiffAt ℝ n tan 0 :=
  Real.contDiffAt_tan.mpr (by simp)

theorem cos_nonzero_near_zero : ∀ᶠ x : ℝ in 𝓝 0, cos x ≠ 0 :=
  Real.continuous_cos.continuousAt.eventually_ne (by simp)

theorem secantAddTangent_identity :
    cos + sin * secantAddTangent =ᶠ[𝓝 (0 : ℝ)] secantAddTangent := by
  filter_upwards [cos_nonzero_near_zero] with x hx
  have h := Real.sin_sq_add_cos_sq x
  change cos x + sin x * (secant x + tan x) = secant x + tan x
  rw [secant, Real.tan_eq_sin_div_cos]
  field_simp
  nlinarith

noncomputable def trigEndpoint (n : Nat) : ℝ := iteratedDeriv n secantAddTangent 0

theorem sin_derivative_zero (j : Nat) :
    iteratedDeriv j sin 0 = if j % 2 = 1 then (-1 : ℝ)^(j/2) else 0 := by
  by_cases odd : j % 2 = 1
  · rw [if_pos odd]
    conv_lhs => rw [show j = 2*(j/2)+1 by omega]
    simp
  · rw [if_neg odd]
    conv_lhs => rw [show j = 2*(j/2) by omega]
    simp [Real.iteratedDeriv_even_sin]

theorem cos_derivative_zero (n : Nat) :
    iteratedDeriv n cos 0 = if n % 2 = 1 then 0 else (-1 : ℝ)^(n/2) := by
  by_cases odd : n % 2 = 1
  · rw [if_pos odd]
    conv_lhs => rw [show n = 2*(n/2)+1 by omega]
    simp
  · rw [if_neg odd]
    conv_lhs => rw [show n = 2*(n/2) by omega]
    simp [Real.iteratedDeriv_even_cos]

theorem trigEndpoint_recurrence (n : Nat) :
    trigEndpoint n = iteratedDeriv n cos 0 +
      ∑ j ∈ range (n+1), (n.choose j : ℝ) * iteratedDeriv j sin 0 * trigEndpoint (n-j) := by
  have hs : ContDiffAt ℝ n secantAddTangent 0 := (secant_smooth n).add (tangent_smooth n)
  rw [trigEndpoint, ← secantAddTangent_identity.iteratedDeriv_eq n,
    iteratedDeriv_add Real.contDiff_cos.contDiffAt (show ContDiffAt ℝ n (sin * secantAddTangent) 0 from Real.contDiff_sin.contDiffAt.mul hs),
    iteratedDeriv_mul Real.contDiff_sin.contDiffAt hs]
  rfl

theorem trigEndpoint_eq_endpoint (n : Nat) : trigEndpoint n = (endpoint n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [trigEndpoint_recurrence, endpoint_recurrence n, Int.cast_sum]
    have single :
        (∑ j ∈ range (n+1), if j = n then iteratedDeriv n cos 0 else 0) =
          iteratedDeriv n cos 0 := by
      rw [sum_eq_single n]
      · simp
      · intro j _ h
        simp [h]
      · simp
    rw [← single, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ n := by simpa using hj
    rw [sin_derivative_zero, cos_derivative_zero]
    by_cases odd : j % 2 = 1
    · rw [if_pos odd, ih (n-j) (by omega)]
      by_cases last : j = n
      · subst j
        simp [endpointTerm, odd]
      · simp [endpointTerm, odd, last, mul_assoc]
    · rw [if_neg odd]
      by_cases last : j = n
      · subst j
        simp [endpointTerm, odd]
      · simp [endpointTerm, odd, last]

theorem secant_odd_derivative_zero (k : Nat) : iteratedDeriv (2*k+1) secant 0 = 0 := by
  have even : (fun x => secant (-x)) = secant := by
    funext x
    simp [secant]
  have h := iteratedDeriv_comp_neg (2*k+1) secant (0 : ℝ)
  rw [even, neg_zero, pow_succ, pow_mul] at h
  simp at h
  linarith

theorem tangent_odd_derivative_eq_endpoint (k : Nat) :
    iteratedDeriv (2*k+1) tan 0 = (endpoint (2*k+1) : ℝ) := by
  simpa [trigEndpoint, secantAddTangent,
    iteratedDeriv_add (secant_smooth _) (tangent_smooth _), secant_odd_derivative_zero]
    using trigEndpoint_eq_endpoint (2*k+1)

open Polynomial

noncomputable def tangentPolynomial : Nat → ℝ[X]
  | 0 => 1
  | n+1 => derivative ((1+X^2) * tangentPolynomial n)

theorem tangentPolynomial_coeff (n j : Nat) :
    (tangentPolynomial n).coeff j = (iterate derivativeStep n origin j : ℝ) := by
  induction n generalizing j with
  | zero =>
    cases j <;> simp [tangentPolynomial, iterate, origin, Polynomial.coeff_one]
  | succ n ih =>
    rw [tangentPolynomial, coeff_derivative, add_mul, one_mul, coeff_add, coeff_X_pow_mul']
    cases j with
    | zero =>
      simp [iterate, derivativeStep, ih]
    | succ j =>
      rw [if_pos (by omega : 2 ≤ j+1+1), show j+1+1-2 = j by omega, ih, ih]
      simp [iterate, derivativeStep]
      ring

noncomputable def tangentExpression (n : Nat) (x : ℝ) : ℝ :=
  ((1+X^2) * tangentPolynomial n).eval (tan x)

theorem tangent_hasDerivAt {x : ℝ} (hx : cos x ≠ 0) :
    HasDerivAt tan (1 + tan x ^ 2) x := by
  convert Real.hasDerivAt_tan hx using 1
  rw [Real.tan_eq_sin_div_cos]
  have h := Real.sin_sq_add_cos_sq x
  field_simp
  linarith

theorem tangentExpression_deriv (n : Nat) :
    deriv (tangentExpression n) =ᶠ[𝓝 (0 : ℝ)] tangentExpression (n+1) := by
  filter_upwards [cos_nonzero_near_zero] with x hx
  have h := ((1+X^2) * tangentPolynomial n).hasDerivAt (tan x)
  have d := h.comp x (tangent_hasDerivAt hx)
  exact d.deriv.trans (by simp [tangentExpression, tangentPolynomial, mul_comm])

theorem tangentExpression_iterated (n : Nat) :
    iteratedDeriv (n+1) tan =ᶠ[𝓝 (0 : ℝ)] tangentExpression n := by
  induction n with
  | zero =>
    filter_upwards [cos_nonzero_near_zero] with x hx
    simpa [tangentExpression, tangentPolynomial] using (tangent_hasDerivAt hx).deriv
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv.trans (tangentExpression_deriv n)

theorem tangent_derivative_moment (n : Nat) :
    iteratedDeriv (n+1) tan 0 = (moment derivativeStep n : ℝ) := by
  rw [(tangentExpression_iterated n).eq_of_nhds, tangentExpression]
  simp [← coeff_zero_eq_eval_zero, tangentPolynomial_coeff, moment]

theorem endpoint_eq_derivative_moment (k : Nat) :
    entringer (2*k+1) (2*k+1) = moment derivativeStep (2*k) := by
  have h := (tangent_odd_derivative_eq_endpoint k).symm.trans (tangent_derivative_moment (2*k))
  simp only [endpoint, row, Int.cast_natCast] at h
  exact_mod_cast h

#print axioms endpoint_eq_derivative_moment

end A125054
