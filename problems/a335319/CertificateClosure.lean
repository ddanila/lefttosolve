
namespace A335319

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem tableLower_checked :
    certificateCenter - certificateTolerance ≤
      initialFactor * ∏ s ∈ Finset.Icc 2 80, tableLower s := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem tableUpper_checked :
    initialFactor * (∏ s ∈ Finset.Icc 2 80, tableUpper s) ≤
      certificateCenter + certificateTolerance := by decide +kernel

theorem h2_checked :
    |(initialFactor : ℝ) * (∏ s ∈ Finset.Icc 2 80, smallZeta s ^ exponentAt s) -
       (certificateCenter : ℝ)| ≤ (certificateTolerance : ℝ) := by
  have hinit : 0 ≤ initialFactor := by
    apply Finset.prod_nonneg
    intro p _
    positivity
  apply certificate_sound (fun s hs => (factorCheck_all hs).1)
  · refine tableLower_checked.trans (mul_le_mul_of_nonneg_left ?_ hinit)
    apply Finset.prod_le_prod
    · intro s _
      unfold tableLower
      positivity
    · intro s hs
      exact (factorCheck_all hs).2.1
  · refine (mul_le_mul_of_nonneg_left ?_ hinit).trans tableUpper_checked
    apply Finset.prod_le_prod
    · intro s hs
      have h := targetFactor_bounds (Finset.mem_Icc.mp hs).1 (factorCheck_all hs).1
      exact (Rat.cast_nonneg (K := ℝ)).mp (h.1.trans (h.2.1.trans h.2.2))
    · intro s hs
      exact (factorCheck_all hs).2.2

end A335319

theorem OMA.solution : OMA.R_oeis_a335319_R1.H2 := by
  simpa [OMA.R_oeis_a335319_R1.H2, A335319.initialFactor, A335319.primesCutoff,
    A335319.smallZeta, A335319.primeCorrection, A335319.exponentAt, A335319.exponents,
    A335319.certificateCenter, A335319.certificateTolerance, Rat.cast_prod] using
    A335319.h2_checked
