import SymbolicReuse

namespace OMA.S_oeis_a383586

def affineStepGap (amounts : Fin 4 → AffineAmount) (i j : Fin 4) : AffineAmount :=
  ((amounts j).1 - (amounts i).1, (amounts j).2 - (amounts i).2)

def affineStepAmounts (amounts : Fin 4 → AffineAmount) (i j : Fin 4) :
    Fin 4 → AffineAmount :=
  Function.update (Function.update amounts i (2 * (amounts i).1, 2 * (amounts i).2)) j
    (affineStepGap amounts i j)

def affineStepBounds (bounds : ℤ × ℤ) (amounts : Fin 4 → AffineAmount)
    (i j : Fin 4) : ℤ × ℤ :=
  let f := affineStepGap amounts i j
  if 0 < f.1 then (max bounds.1 (-(f.2 / f.1)), bounds.2)
  else if f.1 < 0 then (bounds.1, min bounds.2 (f.2 / (-f.1)))
  else if f.2 < 0 then (1, 0)
  else bounds

theorem affineSafeOn_of_steps (width fuel : ℕ) (target : BitVec width) (bounds : ℤ × ℤ)
    (amounts : Fin 4 → AffineAmount)
    (terminal : affineSafeOn width 0 target bounds amounts)
    (steps : ∀ i j : Fin 4, i ≠ j →
      affineSafeOn width fuel target (affineStepBounds bounds amounts i j) (affineStepAmounts amounts i j)) :
    affineSafeOn width (fuel + 1) target bounds amounts := by
  intro n state index selected lower upper rep reached
  rcases reached with zero | ⟨_, ⟨i, j, distinct, ordered, rfl⟩, reached⟩
  · exact terminal n state index selected lower upper rep zero
  · have gapEval : affineAmountAt n (affineStepGap amounts i j) = (state j : ℤ) - state i := by
      rw [← rep i, ← rep j]
      simp only [affineStepGap, affineAmountAt]
      ring
    have doubleEval : affineAmountAt n (2 * (amounts i).1, 2 * (amounts i).2) =
        2 * (state i : ℤ) := by
      rw [← rep i]
      simp only [affineAmountAt]
      ring
    have inside : (affineStepBounds bounds amounts i j).1 ≤ (n : ℤ) ∧
        (n : ℤ) ≤ (affineStepBounds bounds amounts i j).2 :=
      (restrictAffineNonneg_spec bounds (affineStepGap amounts i j) n).mpr
        ⟨lower, upper, by rw [gapEval]; exact sub_nonneg.mpr (by exact_mod_cast ordered)⟩
    refine steps i j distinct n _ index selected inside.1 inside.2 ?_ reached
    intro k
    by_cases last : k = j
    · subst k
      simp [affineStepAmounts, gapEval, Int.ofNat_sub ordered]
    · by_cases first : k = i
      · subst k
        simp [affineStepAmounts, last, doubleEval]
      · simp [affineStepAmounts, first, last, rep]

end OMA.S_oeis_a383586
