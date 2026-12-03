open scoped BigOperators

namespace A335319

def certificatePrecision : ℕ := 10^150

def primesCutoff : Finset ℕ := Nat.primesBelow 128

def exponents : List ℤ :=
  [0,0,1,1,1,1,0,0,-1,-1,-1,0,0,1,1,0,0,-1,-1,-1,0,1,2,2,1,-1,-3,-3,-3,0,
    3,5,5,2,-2,-7,-8,-6,1,8,14,13,4,-8,-21,-24,-17,3,25,40,37,12,-25,-60,-68,
    -44,15,80,120,105,26,-87,-188,-209,-125,56,253,368,310,60,-289,-584,-630,
    -345,223,826,1146,920,111,-990,-1870]

def exponentAt (s : ℕ) : ℤ := exponents[s]?.getD 0

def primeCorrection (s : ℕ) : ℚ :=
  ∏ p ∈ primesCutoff, (1 - 1 / (p : ℚ)^s)

def initialFactor : ℚ :=
  ∏ p ∈ primesCutoff, (1 + (p : ℚ)/(((p : ℚ)-1)^2*((p : ℚ)+1)))

def smallZetaLower (s : ℕ) : ℚ :=
  zetaRoundedLower s 380 certificatePrecision * primeCorrection s

def smallZetaUpper (s : ℕ) : ℚ :=
  zetaRoundedUpper s 380 certificatePrecision * primeCorrection s

noncomputable def smallZeta (s : ℕ) : ℝ :=
  (∑' n : ℕ, 1 / (n : ℝ)^s) * (primeCorrection s : ℝ)

theorem primeCorrection_pos {s : ℕ} (hs : 2 ≤ s) : 0 < primeCorrection s := by
  apply Finset.prod_pos
  intro p hp
  have hp' : Nat.Prime p := Nat.prime_of_mem_primesBelow hp
  have hple : (1 : ℚ) < p := by exact_mod_cast hp'.one_lt
  apply sub_pos.mpr
  apply (div_lt_one (by positivity)).mpr
  exact one_lt_pow₀ hple (by omega)

theorem smallZeta_bounds {s : ℕ} (hs : 2 ≤ s) :
    (smallZetaLower s : ℝ) ≤ smallZeta s ∧ smallZeta s ≤ (smallZetaUpper s : ℝ) := by
  obtain ⟨hl, hh⟩ := zeta_rounded_enclosure hs 380
    (scale := certificatePrecision) (by unfold certificatePrecision; positivity)
  have hc : (0 : ℝ) ≤ (primeCorrection s : ℝ) := by
    exact_mod_cast (primeCorrection_pos hs).le
  simpa only [smallZetaLower, smallZetaUpper, smallZeta, Rat.cast_mul] using
    And.intro (mul_le_mul_of_nonneg_right hl hc) (mul_le_mul_of_nonneg_right hh hc)

def roundDown (a : ℚ) : ℚ :=
  (⌊a * certificatePrecision⌋ : ℚ) / certificatePrecision

def roundUp (a : ℚ) : ℚ :=
  ((⌊a * certificatePrecision⌋ : ℚ) + 1) / certificatePrecision

theorem roundDown_bounds {a : ℚ} (ha : 0 ≤ a) : 0 ≤ roundDown a ∧ roundDown a ≤ a := by
  have hd : (0 : ℚ) < certificatePrecision := by unfold certificatePrecision; positivity
  exact ⟨div_nonneg (by exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg ha hd.le)) hd.le,
    (div_le_iff₀ hd).mpr (Int.floor_le _)⟩

theorem le_roundUp (a : ℚ) : a ≤ roundUp a := by
  have hd : (0 : ℚ) < certificatePrecision := by unfold certificatePrecision; positivity
  exact (le_div_iff₀ hd).mpr (Int.lt_floor_add_one _).le

def powWithRounding (round : ℚ → ℚ) (a : ℚ) : ℕ → ℚ
  | 0 => 1
  | k+1 => round (powWithRounding round a k * a)

theorem powWithRounding_lower {a : ℚ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ powWithRounding roundDown (roundDown a) n ∧
      powWithRounding roundDown (roundDown a) n ≤ a^n := by
  obtain ⟨hb, hba⟩ := roundDown_bounds ha
  induction n with
  | zero => simp [powWithRounding]
  | succ n ih =>
    rw [powWithRounding, pow_succ]
    have h := roundDown_bounds (mul_nonneg ih.1 hb)
    exact ⟨h.1, h.2.trans (mul_le_mul ih.2 hba hb (pow_nonneg ha _))⟩

theorem powWithRounding_upper {a : ℚ} (ha : 0 ≤ a) (n : ℕ) :
    a^n ≤ powWithRounding roundUp (roundUp a) n := by
  have hb := le_roundUp a
  induction n with
  | zero => simp [powWithRounding]
  | succ n ih =>
    rw [powWithRounding, pow_succ]
    exact (mul_le_mul ih hb ha ((pow_nonneg ha _).trans ih)).trans (le_roundUp _)

def lowerBase (l u : ℚ) (n : ℤ) : ℚ := if 0 ≤ n then l else u⁻¹

def upperBase (l u : ℚ) (n : ℤ) : ℚ := if 0 ≤ n then u else l⁻¹

theorem lowerBase_pow (l u : ℚ) (n : ℤ) :
    lowerBase l u n ^ n.natAbs = poweredLower l u n := by
  by_cases hn : 0 ≤ n
  · rw [lowerBase, poweredLower, if_pos hn, if_pos hn, ← zpow_natCast, Int.natAbs_of_nonneg hn]
  · rw [lowerBase, poweredLower, if_neg hn, if_neg hn, inv_pow, ← zpow_natCast,
      ← zpow_neg, ← Int.eq_neg_natAbs_of_nonpos (le_of_not_ge hn)]

theorem upperBase_pow (l u : ℚ) (n : ℤ) :
    upperBase l u n ^ n.natAbs = poweredUpper l u n := by
  by_cases hn : 0 ≤ n
  · rw [upperBase, poweredUpper, if_pos hn, if_pos hn, ← zpow_natCast, Int.natAbs_of_nonneg hn]
  · rw [upperBase, poweredUpper, if_neg hn, if_neg hn, inv_pow, ← zpow_natCast,
      ← zpow_neg, ← Int.eq_neg_natAbs_of_nonpos (le_of_not_ge hn)]

def targetFactorLower (s : ℕ) : ℚ :=
  if exponentAt s = 0 then 1 else
    powWithRounding roundDown
      (roundDown (lowerBase (smallZetaLower s) (smallZetaUpper s) (exponentAt s)))
      (exponentAt s).natAbs

def targetFactorUpper (s : ℕ) : ℚ :=
  if exponentAt s = 0 then 1 else
    powWithRounding roundUp
      (roundUp (upperBase (smallZetaLower s) (smallZetaUpper s) (exponentAt s)))
      (exponentAt s).natAbs

theorem targetFactor_bounds {s : ℕ} (hs : 2 ≤ s)
    (hpos : exponentAt s ≠ 0 → 0 < smallZetaLower s) :
    0 ≤ (targetFactorLower s : ℝ) ∧
      (targetFactorLower s : ℝ) ≤ smallZeta s ^ exponentAt s ∧
      smallZeta s ^ exponentAt s ≤ (targetFactorUpper s : ℝ) := by
  by_cases hn : exponentAt s = 0
  · simp [targetFactorLower, targetFactorUpper, hn]
  have hl : (0 : ℝ) < (smallZetaLower s : ℝ) := by exact_mod_cast hpos hn
  obtain ⟨hlo, hhi⟩ := smallZeta_bounds hs
  obtain ⟨_, h1, h2⟩ := powered_interval hl hlo hhi (exponentAt s)
  have hcastL : ((poweredLower (smallZetaLower s) (smallZetaUpper s) (exponentAt s) : ℚ) : ℝ) =
      poweredLower (smallZetaLower s : ℝ) (smallZetaUpper s : ℝ) (exponentAt s) := by
    by_cases h : 0 ≤ exponentAt s <;> simp [poweredLower, h]
  have hcastU : ((poweredUpper (smallZetaLower s) (smallZetaUpper s) (exponentAt s) : ℚ) : ℝ) =
      poweredUpper (smallZetaLower s : ℝ) (smallZetaUpper s : ℝ) (exponentAt s) := by
    by_cases h : 0 ≤ exponentAt s <;> simp [poweredUpper, h]
  have hu : 0 < smallZetaUpper s := by
    exact_mod_cast hl.trans_le (hlo.trans hhi)
  have hlbase : 0 ≤ lowerBase (smallZetaLower s) (smallZetaUpper s) (exponentAt s) := by
    unfold lowerBase
    split
    · exact (hpos hn).le
    · positivity
  have hubase : 0 ≤ upperBase (smallZetaLower s) (smallZetaUpper s) (exponentAt s) := by
    unfold upperBase
    split
    · exact hu.le
    · exact inv_nonneg.mpr (hpos hn).le
  obtain ⟨hL0, hL⟩ := powWithRounding_lower hlbase (exponentAt s).natAbs
  have hU := powWithRounding_upper hubase (exponentAt s).natAbs
  rw [lowerBase_pow] at hL
  rw [upperBase_pow] at hU
  simp only [targetFactorLower, targetFactorUpper, if_neg hn]
  refine ⟨by exact_mod_cast hL0, ?_, ?_⟩
  · have hb := (Rat.cast_mono (K := ℝ) hL)
    rw [hcastL] at hb
    exact hb.trans h1
  · have hb := (Rat.cast_mono (K := ℝ) hU)
    rw [hcastU] at hb
    exact h2.trans hb

end A335319

namespace A335319

def certificateLower : ℚ :=
  initialFactor * ∏ s ∈ Finset.Icc 2 80, targetFactorLower s

def certificateUpper : ℚ :=
  initialFactor * ∏ s ∈ Finset.Icc 2 80, targetFactorUpper s

def certificateCenter : ℚ :=
  22038565964378597878728283164800896625671731937878586341704955448716688681185269549757266041901395625 / 10^100

def certificateTolerance : ℚ := 1 / 10^100

theorem certificate_sound
    (hpos : ∀ s ∈ Finset.Icc 2 80, exponentAt s ≠ 0 → 0 < smallZetaLower s)
    (hlo : certificateCenter - certificateTolerance ≤ certificateLower)
    (hhi : certificateUpper ≤ certificateCenter + certificateTolerance) :
    |(initialFactor : ℝ) * (∏ s ∈ Finset.Icc 2 80, smallZeta s ^ exponentAt s) -
       (certificateCenter : ℝ)| ≤ (certificateTolerance : ℝ) := by
  let S := Finset.Icc 2 80
  have hb (s : ℕ) (hs : s ∈ S) :=
    targetFactor_bounds (Finset.mem_Icc.mp hs).1 (hpos s hs)
  have hi : (0 : ℝ) ≤ (initialFactor : ℝ) := by
    unfold initialFactor
    rw [Rat.cast_prod]
    apply Finset.prod_nonneg
    intro p _
    push_cast
    positivity
  have hL : (certificateLower : ℝ) ≤
      (initialFactor : ℝ) * ∏ s ∈ S, smallZeta s ^ exponentAt s := by
    rw [certificateLower, Rat.cast_mul, Rat.cast_prod]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun s hs => (hb s hs).1) (fun s hs => (hb s hs).2.1)) hi
  have hU : (initialFactor : ℝ) * (∏ s ∈ S, smallZeta s ^ exponentAt s) ≤
      (certificateUpper : ℝ) := by
    rw [certificateUpper, Rat.cast_mul, Rat.cast_prod]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun s hs => (hb s hs).1.trans (hb s hs).2.1)
        (fun s hs => (hb s hs).2.2)) hi
  have hLo := Rat.cast_mono (K := ℝ) hlo
  have hHi := Rat.cast_mono (K := ℝ) hhi
  push_cast at hLo hHi
  exact abs_le.mpr ⟨by linarith only [hLo, hL], by linarith only [hHi, hU]⟩

end A335319
