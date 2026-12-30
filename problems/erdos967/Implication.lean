import OMAReductions.R_Erdos967_erdos_967_variants_two_three_five_R2
import Statement
import ThreePrimes967

/-!
Comparison with @muhuuh's independent three-prime deduction.
The imported R2 is by @samuelmichelich. We use its change of variable
in reverse and take the real and imaginary parts of the normalized sum.
The six-variable transcendence bound is an explicit hypothesis below.
-/

namespace ThreePrimeComparison

open OMA.R_Erdos967_erdos_967_variants_two_three_five_R2

/-- The nonvanishing assertion of the external paper rules out even
unrestricted simultaneous real and imaginary zeros. -/
theorem fromNonvanishing (h : Erdos967Targets.two_three_five) : H2 := by
  unfold H2
  intro frequency radius MeetsWindows HasRealZero HasImagZero phaseTerm
    r _ _ _ him hre
  let t := -(r * Real.pi) / Real.log 2
  have ht : -(t * Real.log 2) / Real.pi = r := by
    have hl := (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne'
    dsimp only [t]
    field_simp [Real.pi_ne_zero, hl]
  have equal :
      30 + 15 * phaseTerm (-(t * Real.log 2) / Real.pi) 0 +
        10 * phaseTerm (-(t * Real.log 2) / Real.pi) 1 +
        6 * phaseTerm (-(t * Real.log 2) / Real.pi) 2 =
        30 * (1 + ∑ n ∈ ({2,3,5} : Finset ℕ), Erdos967Targets.summand t n) :=
    normalizedSum_from_time t
  rw [ht] at equal
  have vanishes : 30 + 15 * phaseTerm r 0 + 10 * phaseTerm r 1 + 6 * phaseTerm r 2 = 0 := by
    dsimp only [HasImagZero] at him
    dsimp only [HasRealZero] at hre
    apply Complex.ext
    · simpa only [phaseTerm, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re,
        Complex.zero_re] using hre
    · simpa only [phaseTerm, Complex.add_im, Complex.mul_im, Complex.re_ofNat,
        Complex.im_ofNat, zero_mul, add_zero, zero_add, Complex.exp_ofReal_mul_I_im,
        Complex.zero_im] using him
  exact mul_ne_zero (show (30 : ℂ) ≠ 0 by norm_num) (h t) (equal.symm.trans vanishes)

/-- This specializes the published argument to exactly the input used in
the external replay. The bound remains a hypothesis in this local check. -/
theorem fromSixInputs
    (lower : ∀ z : Fin 6 → ℂ, LinearIndependent ℚ z →
      ((6 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        (Set.range z ∪ Set.range (Complex.exp ∘ z)))) : H2 :=
  fromNonvanishing (Rank967.three_primes lower)

#print axioms fromNonvanishing
#print axioms fromSixInputs

end ThreePrimeComparison
