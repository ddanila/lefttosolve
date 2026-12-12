import OMAStatements.S_oeis_a069198

namespace A069198

open OMA.S_oeis_a069198

private def lower (n : ℕ) := min (a (n + 1)) (a (n + 2))

private theorem recurrence (n : ℕ) :
    a (n + 3) = step (a (n + 1) + a (n + 2)) := by
  rw [a, Nat.add_comm]

/-- Without division by three, the new value is at least the average of
the preceding two values. -/
private theorem twice_step_ge (s : ℕ) (h : ¬ 3 ∣ s) : s ≤ 2 * step s := by
  unfold step
  rw [if_neg h]
  split <;> omega

private theorem lower_monotone_at (n : ℕ) (hn : ¬ 3 ∣ a (n + 1) + a (n + 2)) :
    lower n ≤ lower (n + 1) := by
  have h₁ := min_le_left (a (n + 1)) (a (n + 2))
  have h₂ := min_le_right (a (n + 1)) (a (n + 2))
  have h₃ := twice_step_ge _ hn
  rw [← recurrence n] at h₃
  change _ ≤ min (a (n + 2)) (a (n + 3))
  exact le_min h₂ (by unfold lower; omega)

/-- A bounded tail that never divides by three must eventually be constant. -/
theorem eventually_constant_of_bounded_noThree (B N : ℕ) (hB : ∀ n, a n ≤ B)
    (hN : ∀ n ≥ N, ¬ 3 ∣ a (n + 1) + a (n + 2)) :
    ∃ T c : ℕ, ∀ n ≥ T, a n = c := by
  classical
  let values := (Finset.range (B + 1)).filter (fun c => ∃ n ≥ N, lower n = c)
  have hmem (n : ℕ) (hn : N ≤ n) : lower n ∈ values := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, n, hn, rfl⟩
    exact Nat.lt_succ_of_le ((min_le_left _ _).trans (hB (n + 1)))
  have hne : values.Nonempty := ⟨lower N, hmem N le_rfl⟩
  let c := values.max' hne
  obtain ⟨_, T, hT, hc⟩ := Finset.mem_filter.mp (values.max'_mem hne)
  have hmono : Monotone (fun k => lower (T + k)) :=
    monotone_nat_of_le_succ (fun k => lower_monotone_at (T + k) (hN _ (by omega)))
  have hlevel (n : ℕ) (hn : T ≤ n) : lower n = c := by
    apply le_antisymm (values.le_max' _ (hmem n (by omega)))
    have hh := hmono (show 0 ≤ n - T by omega)
    simp only [Nat.add_zero, hc] at hh
    rwa [Nat.add_sub_of_le hn] at hh
  have heq (n : ℕ) (hn : T ≤ n) : a (n + 1) = c := by
    have h₀ := hlevel n hn
    have h₁ := hlevel (n + 1) (by omega)
    have h₂ := hlevel (n + 2) (by omega)
    have h₃ := twice_step_ge _ (hN n (by omega))
    have h₄ := twice_step_ge _ (hN (n + 1) (by omega))
    rw [← recurrence n] at h₃
    rw [← recurrence (n + 1)] at h₄
    simp only [lower] at h₀ h₁ h₂
    change min (a (n + 2)) (a (n + 3)) = c at h₁
    change min (a (n + 3)) (a (n + 4)) = c at h₂
    change a (n + 2) + a (n + 3) ≤ 2 * a (n + 4) at h₄
    omega
  exact ⟨T + 1, c, fun n hn => by
    have hh := heq (n - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hh⟩

private theorem step_dvd (s : ℕ) : step s ∣ s := by
  unfold step
  split
  · rename_i h
    exact Nat.div_dvd_of_dvd h
  · split
    · rename_i h
      exact Nat.div_dvd_of_dvd h
    · exact dvd_rfl

theorem consecutive_coprime (n : ℕ) : Nat.Coprime (a (n + 1)) (a (n + 2)) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change Nat.Coprime (a (n + 2)) (a (n + 3))
    rw [recurrence]
    exact (Nat.coprime_add_self_right.mpr ih.symm).of_dvd_right (step_dvd _)

/-- If a bounded orbit avoids division by three from some point onward,
it reaches the fixed pair (1, 1). -/
theorem eventually_one_of_bounded_noThree (B N : ℕ) (hB : ∀ n, a n ≤ B)
    (hN : ∀ n ≥ N, ¬ 3 ∣ a (n + 1) + a (n + 2)) :
    ∃ T, ∀ n ≥ T, a n = 1 := by
  obtain ⟨T, c, hc⟩ := eventually_constant_of_bounded_noThree B N hB hN
  have hd := consecutive_coprime T
  rw [hc _ (by omega), hc _ (by omega), Nat.coprime_self] at hd
  exact ⟨T, fun n hn => (hc n hn).trans hd⟩

private def upper (n : ℕ) := max (a (n + 1)) (a (n + 2))

private theorem twice_step_le_of_divided (s : ℕ) (h : 2 ∣ s ∨ 3 ∣ s) :
    2 * step s ≤ s := by
  unfold step
  split
  · omega
  · split
    · omega
    · tauto

/-- If every sufficiently late step divides the sum, the orbit reaches (1, 1). -/
theorem eventually_one_of_eventually_divided (N : ℕ)
    (hN : ∀ n ≥ N, 2 ∣ a (n + 1) + a (n + 2) ∨ 3 ∣ a (n + 1) + a (n + 2)) :
    ∃ T, ∀ n ≥ T, a n = 1 := by
  classical
  have havg (n : ℕ) (hn : N ≤ n) : 2 * a (n + 3) ≤ a (n + 1) + a (n + 2) := by
    rw [recurrence]
    exact twice_step_le_of_divided _ (hN n hn)
  have hstep (n : ℕ) (hn : N ≤ n) : upper (n + 1) ≤ upper n := by
    have h := havg n hn
    change max (a (n + 2)) (a (n + 3)) ≤ max (a (n + 1)) (a (n + 2))
    omega
  have hex : ∃ c : ℕ, ∃ n ≥ N, upper n = c := ⟨upper N, N, le_rfl, rfl⟩
  let c := Nat.find hex
  obtain ⟨T, hT, hc⟩ := Nat.find_spec hex
  have hmono : Antitone (fun k => upper (T + k)) :=
    antitone_nat_of_succ_le (fun k => hstep (T + k) (by omega))
  have hlevel (n : ℕ) (hn : T ≤ n) : upper n = c := by
    apply le_antisymm
    · have h := hmono (show 0 ≤ n - T by omega)
      simp only [Nat.add_zero, hc] at h
      rwa [Nat.add_sub_of_le hn] at h
    · exact Nat.find_min' hex ⟨n, by omega, rfl⟩
  have heq (n : ℕ) (hn : T ≤ n) : a (n + 1) = c := by
    have h₀ := hlevel n hn
    have h₁ := hlevel (n + 1) (by omega)
    have h₂ := hlevel (n + 2) (by omega)
    have h₃ := havg n (by omega)
    have h₄ := havg (n + 1) (by omega)
    change max (a (n + 1)) (a (n + 2)) = c at h₀
    change max (a (n + 2)) (a (n + 3)) = c at h₁
    change max (a (n + 3)) (a (n + 4)) = c at h₂
    change 2 * a (n + 4) ≤ a (n + 2) + a (n + 3) at h₄
    omega
  have hc' := consecutive_coprime T
  rw [heq T le_rfl, show a (T + 2) = c from heq (T + 1) (by omega),
    Nat.coprime_self] at hc'
  exact ⟨T + 1, fun n hn => by
    have hh := heq (n - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hh
    exact hh.trans hc'⟩

/-- A bounded orbit other than the fixed tail needs arbitrarily late
division-by-three steps and arbitrarily late undivided steps. -/
theorem bounded_nonconstant_needs_both (B : ℕ) (hB : ∀ n, a n ≤ B)
    (h : ¬ ∃ T, ∀ n ≥ T, a n = 1) :
    (∀ N, ∃ n ≥ N, 3 ∣ a (n + 1) + a (n + 2)) ∧
    (∀ N, ∃ n ≥ N, ¬ 2 ∣ a (n + 1) + a (n + 2) ∧ ¬ 3 ∣ a (n + 1) + a (n + 2)) := by
  constructor
  · intro N
    by_contra! hN
    exact h (eventually_one_of_bounded_noThree B N hB hN)
  · intro N
    by_contra! hN
    apply h (eventually_one_of_eventually_divided N ?_)
    intro n hn
    by_cases h₂ : 2 ∣ a (n + 1) + a (n + 2)
    · exact Or.inl h₂
    · exact Or.inr (hN n hn h₂)

/-- The positive predecessor set of the fixed pair (1, 1). -/
def fixedBasin (x y : ℕ) : Prop :=
  (x = 1 ∧ y = 1) ∨ (x = 2 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨
    (x = 3 ∧ y = 1) ∨ (x = 5 ∧ y = 1)

theorem fixedBasin_predecessor {x y : ℕ} (hx : 0 < x)
    (h : fixedBasin y (step (x + y))) : fixedBasin x y := by
  unfold fixedBasin step at *
  split at h
  · omega
  · split at h <;> omega

private theorem positive_step {s : ℕ} (hs : 0 < s) : 0 < step s := by
  unfold step
  split
  · omega
  · split <;> omega

private theorem positive_pair (n : ℕ) : 0 < a (n + 1) ∧ 0 < a (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 0 < a (n + 2) ∧ 0 < a (n + 3)
    rw [recurrence]
    exact ⟨ih.2, positive_step (by omega)⟩

theorem starting_orbit_avoids_fixedBasin (n : ℕ) :
    ¬ fixedBasin (a (n + 1)) (a (n + 2)) := by
  induction n with
  | zero => norm_num [a, fixedBasin]
  | succ n ih =>
    change ¬ fixedBasin (a (n + 2)) (a (n + 3))
    rw [recurrence]
    exact fun h => ih (fixedBasin_predecessor (positive_pair n).1 h)

/-- Every bounded orbit from (1, 6) must keep using both types of steps,
since its starting pair lies outside the closed predecessor set of (1, 1). -/
theorem bounded_orbit_needs_both (B : ℕ) (hB : ∀ n, a n ≤ B) :
    (∀ N, ∃ n ≥ N, 3 ∣ a (n + 1) + a (n + 2)) ∧
    (∀ N, ∃ n ≥ N, ¬ 2 ∣ a (n + 1) + a (n + 2) ∧ ¬ 3 ∣ a (n + 1) + a (n + 2)) := by
  apply bounded_nonconstant_needs_both B hB
  rintro ⟨T, hT⟩
  apply starting_orbit_avoids_fixedBasin T
  exact Or.inl ⟨hT _ (by omega), hT _ (by omega)⟩

end A069198
