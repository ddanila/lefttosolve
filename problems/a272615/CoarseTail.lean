import ContinuedFraction
import TailGrid

namespace A272615Reduction

private def pTail : ℤ :=
  1318466985549484752923741928582068607542945649833116511014809453159709758436251652197675241407637509405879707
private def qTail : ℤ :=
  2089720730534795844377584745069755489973429470301685313222884366028703709159435100421313736328829849481334614
private def scaleQ : ℚ := (qTail : ℚ) * scale

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem tailApproximationCheck : rationalError pTail qTail 400 < (1 : ℚ) / 10^109 := by
  decide +kernel

/-- The cutoff-320 error budget is smaller than one unit of the integer grid. -/
theorem coarse_tail_budget :
    (qTail : ℝ) * (18 * Real.exp (-320)) +
        10^56 * |(qTail : ℝ) * (Real.log 2 / Real.log 3) - pTail| < 1 / (scale : ℝ) := by
  have hexp : 18 * Real.exp (-320) < (1 : ℝ) / 10^135 := by
    simpa only [Nat.cast_ofNat] using exp_gap_bound 320 (1 / 10^135) (by
      rw [show (320 : ℕ) = 160 + 160 by decide, pow_add]
      norm_num)
  have approx : |(qTail : ℝ) * (Real.log 2 / Real.log 3) - pTail| <
      (1 : ℝ) / 10^109 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using
      approximation_of_rational_check pTail qTail 400 _
        (by norm_num [pTail]) (by norm_num [qTail]) tailApproximationCheck
  calc
    _ ≤ (qTail : ℝ) * (1 / 10^135) + 10^56 * (1 / 10^109) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hexp.le (by norm_num [qTail]))
        (mul_le_mul_of_nonneg_left approx.le (by norm_num))
    _ < _ := by norm_num [qTail, scale]

private def reciprocalLeft (d : ℕ) : ℚ := (1 - 1 / (2 : ℚ)^d)⁻¹
private def leftTerms (d : ℕ) : ℕ := if d = 1 then 140 else 200 / d + 2
private def rightTerms (g : ℕ) : ℕ := 130 / (g + 1) + 2

private def centerCertificate (r : ℚ) (k : ℤ) (N : ℕ) (shift : Bool) : Prop :=
  let lo := lowerLog r N + if shift then lowerLog 2 210 else 0
  let hi := upperLog r N + if shift then upperLog 2 210 else 0
  0 < r ∧ 1 ≤ k ∧
  ((k : ℚ) - 1) * upperLog 3 210 < scaleQ * lo ∧
  scaleQ * hi < ((k : ℚ) + 2) * lowerLog 3 210

private instance (r : ℚ) (k : ℤ) (N : ℕ) (shift : Bool) :
    Decidable (centerCertificate r k N shift) := by
  unfold centerCertificate
  infer_instance

private theorem gridBounds (r : ℚ) (k : ℤ) (N : ℕ) (shift : Bool)
    (cert : centerCertificate r k N shift) :
    let x := Real.log (r : ℝ) + if shift then Real.log 2 else 0
    (k : ℝ) - 1 < (scale : ℝ) * ((qTail : ℝ) * (x / Real.log 3)) ∧
      (scale : ℝ) * ((qTail : ℝ) * (x / Real.log 3)) < (k : ℝ) + 2 := by
  let extra := if shift then Real.log 2 else 0
  have h3 := abs_le.mp (rational_log_enclosure 3 (by norm_num) 210)
  have h2 := abs_le.mp (rational_log_enclosure 2 (by norm_num) 210)
  have hr := abs_le.mp (rational_log_enclosure r cert.1 N)
  norm_num only [Rat.cast_ofNat] at h2 h3
  have low3 : (lowerLog 3 210 : ℝ) ≤ Real.log 3 := by push_cast [lowerLog]; linarith [h3.1]
  have high3 : Real.log 3 ≤ (upperLog 3 210 : ℝ) := by push_cast [upperLog]; linarith [h3.2]
  have lowX : ((lowerLog r N + if shift then lowerLog 2 210 else 0 : ℚ) : ℝ) ≤
      Real.log (r : ℝ) + extra := by
    cases shift <;> simp [extra, lowerLog] <;> linarith [hr.1, h2.1]
  have highX : Real.log (r : ℝ) + extra ≤
      ((upperLog r N + if shift then upperLog 2 210 else 0 : ℚ) : ℝ) := by
    cases shift <;> simp [extra, upperLog] <;> linarith [hr.2, h2.2]
  have lo := (Rat.cast_lt (K := ℝ)).mpr cert.2.2.1
  have hi := (Rat.cast_lt (K := ℝ)).mpr cert.2.2.2
  push_cast [scaleQ] at lo hi lowX highX
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast cert.2.1
  have hq : (0 : ℝ) ≤ (qTail : ℝ) * scale := by norm_num [qTail, scale]
  have h3pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have lo' := (lt_div_iff₀ h3pos).2 <|
    (mul_le_mul_of_nonneg_left high3 (show 0 ≤ (k : ℝ) - 1 by linarith)).trans_lt <|
      lo.trans_le (mul_le_mul_of_nonneg_left lowX hq)
  have hi' := (div_lt_iff₀ h3pos).2 <|
    (mul_le_mul_of_nonneg_left highX hq).trans_lt <|
      hi.trans_le (mul_le_mul_of_nonneg_left low3 (show 0 ≤ (k : ℝ) + 2 by linarith))
  change (k : ℝ) - 1 < (scale : ℝ) * ((qTail : ℝ) * ((Real.log (r : ℝ) + extra) / Real.log 3)) ∧
    (scale : ℝ) * ((qTail : ℝ) * ((Real.log (r : ℝ) + extra) / Real.log 3)) < (k : ℝ) + 2
  have reorder : (scale : ℝ) * ((qTail : ℝ) * ((Real.log (r : ℝ) + extra) / Real.log 3)) =
      ((qTail : ℝ) * scale * (Real.log (r : ℝ) + extra)) / Real.log 3 := by ring
  rw [reorder]
  exact ⟨lo', hi'⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem leftCenterChecks :
    ∀ (i : Fin 34) (j : Fin 10), let d := 10 * i.val + j.val + 1
      d ≤ 335 → centerCertificate (reciprocalLeft d) (leftCenter d) (leftTerms d) false := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rightCenterChecks :
    ∀ (i : Fin 22) (j : Fin 10), let g := 10 * i.val + j.val + 1
      g ≤ 212 → centerCertificate (rightCorrection g / 2) (rightCenter g) (rightTerms g) true := by
  intro i
  fin_cases i <;> decide +kernel

private theorem left_grid (d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 335) :
    0 < reciprocalLeft d ∧
    (leftCenter d : ℝ) - 1 < (scale : ℝ) * ((qTail : ℝ) * (Real.log (reciprocalLeft d : ℝ) / Real.log 3)) ∧
    (scale : ℝ) * ((qTail : ℝ) * (Real.log (reciprocalLeft d : ℝ) / Real.log 3)) < (leftCenter d : ℝ) + 2 := by
  let i : Fin 34 := ⟨(d - 1) / 10, by omega⟩
  let j : Fin 10 := ⟨(d - 1) % 10, by omega⟩
  have index : 10 * i.val + j.val + 1 = d := by dsimp [i, j]; omega
  have cert := leftCenterChecks i j
  dsimp only at cert
  rw [index] at cert
  have checked := cert hd'
  exact ⟨checked.1, by simpa using gridBounds _ _ _ false checked⟩

private theorem right_grid (g : ℕ) (hg : g ≤ 212) :
    0 < rightCorrection g ∧
    (rightCenter g : ℝ) - 1 < (scale : ℝ) * ((qTail : ℝ) * (Real.log (rightCorrection g : ℝ) / Real.log 3)) ∧
    (scale : ℝ) * ((qTail : ℝ) * (Real.log (rightCorrection g : ℝ) / Real.log 3)) < (rightCenter g : ℝ) + 2 := by
  by_cases zero : g = 0
  · subst g
    have center : rightCenter 0 = 0 := by decide +kernel
    norm_num [center, rightCorrection]
  · let i : Fin 22 := ⟨(g - 1) / 10, by omega⟩
    let j : Fin 10 := ⟨(g - 1) % 10, by omega⟩
    have index : 10 * i.val + j.val + 1 = g := by dsimp [i, j]; omega
    have cert := rightCenterChecks i j
    dsimp only at cert
    rw [index] at cert
    have checked := cert hg
    have positive : 0 < rightCorrection g := by have := checked.1; linarith
    have split : Real.log ((rightCorrection g / 2 : ℚ) : ℝ) + Real.log 2 =
        Real.log (rightCorrection g : ℝ) := by
      rw [← Real.log_mul (by exact_mod_cast checked.1.ne') (by norm_num)]
      congr 1
      push_cast
      ring
    exact ⟨positive, by simpa only [if_true, split] using gridBounds _ _ _ true checked⟩

private theorem grid_distance (c : ℤ) {x : ℝ}
    (bounds : (c : ℝ) - 2 < (scale : ℝ) * x ∧ (scale : ℝ) * x < (c : ℝ) + 4)
    (margin : 5 ≤ c % scale ∧ c % scale ≤ scale - 5) (z : ℤ) :
    1 / (scale : ℝ) < |x - z| := by
  let k := c / scale
  have eq := Int.emod_add_mul_ediv c scale
  have lo : scale * k + 5 ≤ c := by linarith [margin.1]
  have hi : c ≤ scale * (k + 1) - 5 := by dsimp [k]; linarith [margin.2]
  have lo' : (scale : ℝ) * (k : ℝ) + 5 ≤ c := by exact_mod_cast lo
  have hi' : (c : ℝ) ≤ scale * ((k : ℝ) + 1) - 5 := by exact_mod_cast hi
  have pos : 0 < (scale : ℝ) := by norm_num [scale]
  apply distance_of_adjacent_bounds k _ _ z
  · apply (div_lt_iff₀ pos).2
    rw [sub_mul, mul_comm x]
    linarith [bounds.1]
  · apply (div_lt_iff₀ pos).2
    rw [sub_mul, mul_comm x]
    linarith [bounds.2]

private theorem mixed_nonhomogeneous_distance (d g : ℕ)
    (hd : 1 ≤ d) (hd' : d ≤ 335) (hg : g ≤ 212) (eligible : ¬ tailExceptional d g) (z : ℤ) :
    1 / (scale : ℝ) <
      |(qTail : ℝ) * (Real.log (mixedCorrections d g : ℝ) / Real.log 3) - z| := by
  obtain ⟨leftPos, leftLo, leftHi⟩ := left_grid d hd hd'
  obtain ⟨rightPos, rightLo, rightHi⟩ := right_grid g hg
  have product : mixedCorrections d g = reciprocalLeft d * rightCorrection g := by
    unfold mixedCorrections reciprocalLeft rightCorrection
    rw [div_eq_mul_inv, mul_comm]
  have addLogs : Real.log (mixedCorrections d g : ℝ) =
      Real.log (reciprocalLeft d : ℝ) + Real.log (rightCorrection g : ℝ) := by
    rw [product, Rat.cast_mul, Real.log_mul (by exact_mod_cast leftPos.ne')
      (by exact_mod_cast rightPos.ne')]
  let i : Fin 34 := ⟨(d - 1) / 10, by omega⟩
  let j : Fin 10 := ⟨(d - 1) % 10, by omega⟩
  let gi : Fin 213 := ⟨g, by omega⟩
  have index : 10 * i.val + j.val + 1 = d := by dsimp [i, j]; omega
  have cert := separationChecks i j gi
  dsimp only at cert
  rw [index] at cert
  apply grid_distance (leftCenter d + rightCenter g) _ (cert hd' eligible) z
  push_cast
  rw [addLogs, add_div, mul_add, mul_add]
  exact ⟨by linarith, by linarith⟩

/-- All nonhomogeneous mixed correction ratios in the first-pass cutoff-320 test. -/
theorem exclude_coarse_tail_nonhomogeneous (d g : ℕ)
    (hd : 1 ≤ d) (hd' : d ≤ 335) (hg : g ≤ 212) (eligible : ¬ tailExceptional d g)
    (m n : ℤ) (hm : |(m : ℝ)| ≤ 10^56)
    (near : |(m : ℝ) * (Real.log 2 / Real.log 3) - n -
      Real.log (mixedCorrections d g : ℝ) / Real.log 3| ≤ 18 * Real.exp (-320)) : False := by
  apply inhomogeneous_exclusion _ _ _ _ pTail qTail m n
    (by norm_num [qTail]) hm _ near
  exact fun z => coarse_tail_budget.trans (mixed_nonhomogeneous_distance d g hd hd' hg eligible z)

private theorem exclude_coarse_tail_power (d g e f : ℕ) (m n : ℤ)
    (ratio : mixedCorrections d g = (2 : ℚ)^e / (3 : ℚ)^f) (he : e ≤ 4)
    (hm : |(m : ℝ)| ≤ 10^55)
    (hne : (m : ℝ) * (Real.log 2 / Real.log 3) - n -
      Real.log (mixedCorrections d g : ℝ) / Real.log 3 ≠ 0)
    (near : |(m : ℝ) * (Real.log 2 / Real.log 3) - n -
      Real.log (mixedCorrections d g : ℝ) / Real.log 3| ≤ 18 * Real.exp (-320)) : False := by
  have shift : Real.log (mixedCorrections d g : ℝ) / Real.log 3 =
      (e : ℝ) * (Real.log 2 / Real.log 3) - f := by
    rw [ratio]
    push_cast
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne']
  have same : (m : ℝ) * (Real.log 2 / Real.log 3) - n -
      Real.log (mixedCorrections d g : ℝ) / Real.log 3 =
        ((m - e : ℤ) : ℝ) * (Real.log 2 / Real.log 3) - ((n - f : ℤ) : ℝ) := by
    rw [shift]
    push_cast
    ring
  rw [same] at hne near
  have he' : (e : ℝ) ≤ 4 := by exact_mod_cast he
  have hshifted : |((m - e : ℤ) : ℝ)| ≤ 10^56 := by
    have nonneg : 0 ≤ (e : ℝ) := by positivity
    push_cast
    linarith [abs_sub (m : ℝ) (e : ℝ), abs_of_nonneg nonneg]
  have hi : |m - e| ≤ (10 : ℤ)^56 := by exact_mod_cast hshifted
  rw [← Int.natCast_natAbs] at hi
  have hn : (m - e).natAbs ≤ 10^56 := by exact_mod_cast hi
  have tiny : 18 * Real.exp (-320) < (1 : ℝ) / 10^63 := by
    simpa only [Nat.cast_ofNat] using exp_gap_bound 320 (1 / 10^63) (by
      rw [show (320 : ℕ) = 160 + 160 by decide, pow_add]
      norm_num)
  exact first_homogeneous_exclusion (m - e) (n - f) (hn.trans_lt (by decide +kernel))
    hshifted hne (near.trans tiny.le)

/-- All 71,355 mixed ratios in the first-pass cutoff-320 test. -/
theorem exclude_coarse_tail (d g : ℕ)
    (hd : 1 ≤ d) (hd' : d ≤ 335) (hg : g ≤ 212) (m n : ℤ) (hm : |(m : ℝ)| ≤ 10^55)
    (hne : (m : ℝ) * (Real.log 2 / Real.log 3) - n -
      Real.log (mixedCorrections d g : ℝ) / Real.log 3 ≠ 0)
    (near : |(m : ℝ) * (Real.log 2 / Real.log 3) - n -
      Real.log (mixedCorrections d g : ℝ) / Real.log 3| ≤ 18 * Real.exp (-320)) : False := by
  by_cases exceptional : tailExceptional d g
  · rcases exceptional with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact exclude_coarse_tail_power 1 0 1 0 m n (by norm_num [mixedCorrections])
        (by decide) hm hne near
    · exact exclude_coarse_tail_power 2 0 2 1 m n (by norm_num [mixedCorrections])
        (by decide) hm hne near
    · exact exclude_coarse_tail_power 4 1 4 2 m n (by norm_num [mixedCorrections])
        (by decide) hm hne near
  · exact exclude_coarse_tail_nonhomogeneous d g hd hd' hg exceptional m n (hm.trans (by norm_num)) near

#print axioms exclude_coarse_tail

end A272615Reduction
