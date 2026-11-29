import FastCount

namespace A339752Rival

open OMA.S_oeis_a339752

def DigitHit (d n : ℕ) : Prop := digitTotal d (n - 1) < n ∧ n ≤ digitTotal d n

def ruledOut (d lo hi : ℕ) : Prop :=
  hi ≤ fastTotal d (lo - 1) ∨ fastTotal d hi < lo

instance (d lo hi : ℕ) : Decidable (ruledOut d lo hi) := by
  unfold ruledOut
  infer_instance

def scan (d : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, lo, hi => if ruledOut d lo hi then [] else [lo]
  | fuel + 1, lo, hi =>
    if ruledOut d lo hi then []
    else if lo = hi then [lo]
    else
      let mid := (lo + hi) / 2
      scan d fuel lo mid ++ scan d fuel (mid + 1) hi

private theorem ruledOut_sound (d lo hi n : ℕ) (hlo : lo ≤ n) (hhi : n ≤ hi)
    (hno : ruledOut d lo hi) : ¬ DigitHit d n := by
  unfold DigitHit
  unfold ruledOut at hno
  simp only [fastTotal_eq] at hno
  rcases hno with h | h
  · have hm := digitTotal_mono d (show lo - 1 ≤ n - 1 by omega)
    omega
  · have hm := digitTotal_mono d hhi
    omega

private theorem singleton_correct (d lo n : ℕ) (h : ¬ ruledOut d lo lo) :
    n ∈ [lo] ↔ lo ≤ n ∧ n ≤ lo ∧ DigitHit d n := by
  simp only [List.mem_singleton]
  constructor
  · intro he
    subst n
    unfold ruledOut at h
    unfold DigitHit
    simp only [fastTotal_eq] at h
    omega
  · omega

theorem scan_correct (d fuel lo hi n : ℕ) (horder : lo ≤ hi) (hwidth : hi - lo < 2 ^ fuel) :
    n ∈ scan d fuel lo hi ↔ lo ≤ n ∧ n ≤ hi ∧ DigitHit d n := by
  induction fuel generalizing lo hi with
  | zero =>
    have hw : hi - lo < 1 := hwidth
    have he : hi = lo := by omega
    subst hi
    rw [scan]
    split
    · rename_i h
      simp only [List.not_mem_nil, false_iff, not_and]
      intro hl hu
      exact ruledOut_sound d lo lo n hl hu h
    · exact singleton_correct d lo n (by assumption)
  | succ fuel ih =>
    rw [scan]
    split
    · rename_i h
      simp only [List.not_mem_nil, false_iff, not_and]
      intro hl hu
      exact ruledOut_sound d lo hi n hl hu h
    · rename_i h
      split
      · rename_i he
        subst hi
        exact singleton_correct d lo n h
      · rename_i hne
        rw [pow_succ] at hwidth
        simp only [List.mem_append]
        rw [ih lo _ (by omega) (by omega), ih _ hi (by omega) (by omega)]
        constructor
        · rintro (⟨h₁, h₂, hh⟩ | ⟨h₁, h₂, hh⟩) <;> exact ⟨by omega, by omega, hh⟩
        · rintro ⟨h₁, h₂, hh⟩
          by_cases hm : n ≤ (lo + hi) / 2
          · exact Or.inl ⟨h₁, hm, hh⟩
          · exact Or.inr ⟨by omega, h₂, hh⟩

end A339752Rival
