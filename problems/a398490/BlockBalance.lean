import PrimeBalance
import QuadraticPhase

namespace A398490

open scoped Real

/-- The signed valuation of a chord at the chosen root orientation. -/
def valuationCharge (p : ℕ) (r : ℤ) (a b M : ℕ) : ℤ :=
  if (p : ℤ) ∣ (a : ℤ)+r*b then (padicValInt p M : ℤ) else -(padicValInt p M : ℤ)

/-- The prime charges of one rational angle block cancel. A major arc uses
the conjugate of the complementary rotation and reverses the charge. -/
theorem quadrant_block_balance {d p k : ℕ} (hd : 0 < d) (hp : p.Prime) (r : ℤ)
    (hroot : (p : ℤ) ∣ r^2+d) (hsimple : ¬ (p : ℤ) ∣ 2*r)
    (a b M : Fin k → ℕ) (angle : Fin k → ℝ) (quarters : ℤ)
    (hM : ∀ i, M i ≠ 0) (hcop : ∀ i, (a i).Coprime (b i))
    (hnorm : ∀ i, (a i)^2+d*(b i)^2=(M i)^2)
    (hsum : (∑ i, angle i) = (quarters : ℝ)*π/2)
    (hsin : ∀ i, (M i : ℝ)*Real.sin (angle i) = a i)
    (hcos : ∀ i, (M i : ℝ)*Real.cos (angle i) =
      (if angle i ≤ π/2 then (b i : ℝ) else -(b i : ℝ))*Real.sqrt (d : ℝ)) :
    (∑ i, if angle i ≤ π/2 then valuationCharge p r (a i) (b i) (M i)
      else -valuationCharge p r (a i) (b i) (M i)) = 0 := by
  classical
  let signedB : Fin k → ℤ := fun i => if angle i ≤ π/2 then (b i : ℤ) else -(b i : ℤ)
  let total := ∑ i, padicValInt p (M i)
  obtain ⟨s, hsr, hsroot⟩ := quadratic_root_mod_pow hp hroot hsimple (2*total)
  have hsimple' : ¬ (p : ℤ) ∣ 2*s := by
    intro h
    apply hsimple
    rw [show 2*r = 2*s-2*(s-r) by ring]
    exact dvd_sub h (dvd_mul_of_dvd_right hsr 2)
  obtain ⟨sign, hsign, hphase⟩ := squared_phase_of_quadrants hd
    (fun i => a i) signedB (fun i => M i) angle quarters hsum
    (fun i => by exact_mod_cast hsin i) (fun i => by
      by_cases hi : angle i ≤ π/2 <;> simpa [signedB, hi] using hcos i)
  let num : Fin k → ℤ := fun i => (a i : ℤ)+s*signedB i
  let den : Fin k → ℤ := fun i => (M i : ℤ)
  have hsmall (i : Fin k) : (p : ℤ)^(2*padicValInt p (M i)+1) ∣ s^2+d := by
    have hi : padicValInt p (M i) ≤ total := by
      unfold total
      exact Finset.single_le_sum
        (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (padicValInt p (M j)))
        (Finset.mem_univ i)
    exact dvd_trans (pow_dvd_pow _ (by omega)) hsroot
  have hn (i : Fin k) : (a i : ℤ)^2+(d : ℤ)*(b i : ℤ)^2=(M i : ℤ)^2 := by
    exact_mod_cast hnorm i
  have hv (i : Fin k) := chord_evaluation_valuation hp (by exact_mod_cast hM i) (hn i) (hsmall i)
  have hnum (i : Fin k) : num i ≠ 0 := by
    by_cases hi : angle i ≤ π/2
    · simpa [num, signedB, hi] using (hv i).1
    · simpa [num, signedB, hi, sub_eq_add_neg] using (hv i).2.1
  have horientation (i : Fin k) : ((p : ℤ) ∣ (a i : ℤ)+s*b i) ↔
      ((p : ℤ) ∣ (a i : ℤ)+r*b i) := by
    have hdiff : (p : ℤ) ∣ (s-r)*(b i : ℤ) := dvd_mul_of_dvd_left hsr _
    constructor
    · intro h
      rw [show (a i : ℤ)+r*b i = ((a i : ℤ)+s*b i)-(s-r)*b i by ring]
      exact dvd_sub h hdiff
    · intro h
      rw [show (a i : ℤ)+s*b i = ((a i : ℤ)+r*b i)+(s-r)*b i by ring]
      exact dvd_add h hdiff
  have hval (i : Fin k) : (padicValInt p ((a i : ℤ)+s*b i) : ℤ) - padicValInt p (M i) =
      valuationCharge p r (a i) (b i) (M i) := by
    simpa only [valuationCharge, horientation i] using
      signed_primitive_valuation hp (hM i) (hcop i) (hn i) hsimple' (hsmall i)
  have hval' (i : Fin k) :
      (padicValInt p (num i) : ℤ) - padicValInt p (den i) =
        if angle i ≤ π/2 then valuationCharge p r (a i) (b i) (M i)
        else -valuationCharge p r (a i) (b i) (M i) := by
    by_cases hi : angle i ≤ π/2
    · simpa [num, den, signedB, hi] using hval i
    · simp only [num, den, signedB, hi, ↓reduceIte, mul_neg, ← sub_eq_add_neg]
      rw [← hval i]
      have h := (hv i).2.2
      omega
  have hcong := evaluate_squared_phase (fun i => (a i : ℤ)) signedB den hsroot hphase
  have hsumval := sum_valuations_of_squared_product hp num den hnum
    (fun i => by dsimp [den]; exact_mod_cast hM i) hsign (by dsimp [den, total]; omega) hcong
  simp_rw [← hval']
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (by exact_mod_cast hsumval)

end A398490
