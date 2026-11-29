import Counter
import Mathlib.Tactic.IntervalCases

namespace A339752

open OMA.S_oeis_a339752

theorem cumulative_mono (d : ℕ) : Monotone (cumulative d) :=
  monotone_nat_of_le_succ fun n => by rw [cumulative]; omega

theorem fastCount_mono (d : ℕ) (hd : d < 10) : Monotone (fastCount d) := by
  intro a b hab
  rw [fastCount_eq d hd, fastCount_eq d hd]
  exact cumulative_mono d hab

theorem fastCount_lower (d n : ℕ) (hn : 10 ≤ n) :
    10 * fastCount d (n / 10 - 1) + (n / 10 - 1) ≤ fastCount d n := by
  conv_rhs => rw [fastCount, if_neg (by omega)]
  dsimp only
  omega

def prunable (d lo hi : ℕ) : Prop :=
  hi < lo ∨ hi ≤ fastCount d (lo - 1) ∨ fastCount d hi < lo

instance (d lo hi : ℕ) : Decidable (prunable d lo hi) := by
  unfold prunable
  infer_instance

/-- Verify an interval by monotonicity, subdividing only if necessary. -/
def excludes (d : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => decide (prunable d lo hi)
  | fuel + 1, lo, hi =>
    if prunable d lo hi then true
    else
      let mid := (lo + hi) / 2
      excludes d fuel lo mid && excludes d fuel (mid + 1) hi

private theorem prunable_sound (d lo hi n : ℕ) (hd : d < 10)
    (hlo : lo ≤ n) (hhi : n ≤ hi) (hp : prunable d lo hi) :
    ¬ (fastCount d (n - 1) < n ∧ n ≤ fastCount d n) := by
  rcases hp with h | h | h
  · omega
  · have hm := fastCount_mono d hd (show lo - 1 ≤ n - 1 by omega)
    omega
  · have hm := fastCount_mono d hd hhi
    omega

theorem excludes_sound (d : ℕ) (hd : d < 10) (fuel lo hi n : ℕ)
    (hlo : lo ≤ n) (hhi : n ≤ hi) (hc : excludes d fuel lo hi = true) :
    ¬ (fastCount d (n - 1) < n ∧ n ≤ fastCount d n) := by
  induction fuel generalizing lo hi with
  | zero =>
    exact prunable_sound d lo hi n hd hlo hhi (of_decide_eq_true hc)
  | succ fuel ih =>
    rw [excludes] at hc
    split at hc
    · rename_i hp
      exact prunable_sound d lo hi n hd hlo hhi hp
    · simp only [Bool.and_eq_true] at hc
      by_cases hm : n ≤ (lo + hi) / 2
      · exact ih lo _ hlo hm hc.1
      · exact ih _ hi (by omega) hhi hc.2

end A339752

namespace A339752

open OMA.S_oeis_a339752

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem finite_certificate (d : ℕ) (hd : d < 10) :
    excludes d 45 100559404367 20000000000000 = true := by
  interval_cases d <;> decide +kernel

theorem solution : IsGreatest {n : ℕ | Coincidence n} 100559404366 := by
  constructor
  · change Coincidence 100559404366
    refine ⟨by decide, 0, by decide, ?_⟩
    rw [← fastCount_eq 0 (by decide), ← fastCount_eq 0 (by decide)]
    decide +kernel
  · intro n hn
    change Coincidence n at hn
    rcases hn with ⟨_, d, hd, hbefore, hat⟩
    by_contra! h
    by_cases hcap : n ≤ 20000000000000
    · exact excludes_sound d hd 45 _ _ n (by omega) hcap (finite_certificate d hd)
        ⟨by rwa [fastCount_eq d hd], by rwa [fastCount_eq d hd]⟩
    · have htail := digit_count_tail (fastCount d) (fastCount_lower d)
        (n - 1) (by omega)
      rw [fastCount_eq d hd] at htail
      omega

end A339752
