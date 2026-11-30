import GapSets

namespace A343017

inductive Update where
  | baseline | middle | earlier

def step {R : Type*} [Add R] (mode : Update) (v : Fin 6 → R) : Fin 6 → R :=
  ![match mode with
    | .baseline => v 0 + v 1 + v 3 + v 4 + v 5
    | .middle => v 0 + v 2 + v 3 + v 4 + v 5
    | .earlier => v 0 + v 1 + v 3 + v 5,
    v 0, v 1, v 2, v 3, v 4 + v 5]

def growthBase : ℚ := 1863 / 1000

def comparisonVector : Fin 6 → ℚ :=
  ![1, growthBase⁻¹, (growthBase ^ 2)⁻¹, (growthBase ^ 3)⁻¹,
    (growthBase ^ 4)⁻¹, (growthBase ^ 4 * (growthBase - 1))⁻¹]

def baseSteps {R : Type*} [Add R] (k : ℕ) (v : Fin 6 → R) : Fin 6 → R :=
  (step .baseline)^[k] v

theorem certificate_middle :
    ∀ i, baseSteps 7 (step .middle comparisonVector) i ≤ growthBase ^ 8 * comparisonVector i := by
  decide +kernel

theorem certificate_earlier :
    ∀ i, baseSteps 5 (step .earlier (baseSteps 2 comparisonVector)) i ≤
      growthBase ^ 8 * comparisonVector i := by
  decide +kernel

theorem comparison_pos : ∀ i, 0 < comparisonVector i := by
  decide +kernel

theorem step_mono (mode : Update) {u v : Fin 6 → ℝ} (h : u ≤ v) :
    step mode u ≤ step mode v := by
  intro i
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  cases mode <;> fin_cases i <;> simp [step] <;> linarith

theorem baseSteps_mono (k : ℕ) {u v : Fin 6 → ℝ} (h : u ≤ v) :
    baseSteps k u ≤ baseSteps k v :=
  (show Monotone (step .baseline : (Fin 6 → ℝ) → Fin 6 → ℝ) from
    fun _ _ huv => step_mono _ huv).iterate k h

theorem step_scale (mode : Update) (c : ℝ) (v : Fin 6 → ℝ) :
    step mode (fun i => c * v i) = fun i => c * step mode v i := by
  funext i
  cases mode <;> fin_cases i <;> simp [step] <;> ring

theorem step_cast (mode : Update) (v : Fin 6 → ℚ) :
    step mode (fun i => (v i : ℝ)) = fun i => (step (R := ℚ) mode v i : ℝ) := by
  funext i
  cases mode <;> fin_cases i <;> simp [step]

theorem baseSteps_succ {R : Type*} [Add R] (k : ℕ) (v : Fin 6 → R) :
    baseSteps (k + 1) v = step .baseline (baseSteps k v) := by
  simp [baseSteps, Function.iterate_succ_apply']

theorem baseSteps_scale (k : ℕ) (c : ℝ) (v : Fin 6 → ℝ) :
    baseSteps k (fun i => c * v i) = fun i => c * baseSteps k v i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [baseSteps_succ, ih, step_scale]; simp only [baseSteps_succ]

theorem baseSteps_cast (k : ℕ) (v : Fin 6 → ℚ) :
    baseSteps k (fun i => (v i : ℝ)) = fun i => (baseSteps (R := ℚ) k v i : ℝ) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [baseSteps_succ, ih, step_cast]; simp only [baseSteps_succ]

open OMA.S_oeis_a343017

noncomputable def stateNat (n : ℕ) : Fin 6 → ℕ :=
  ![a (n + 5), a (n + 4), a (n + 3), a (n + 2), a (n + 1), prefixSum n]

noncomputable def state (n : ℕ) (i : Fin 6) : ℝ := stateNat n i

theorem state_next (mode : Update) {n : ℕ}
    (h : state (n + 1) 0 ≤ step mode (state n) 0) :
    state (n + 1) ≤ step mode (state n) := by
  intro i
  fin_cases i
  · exact h
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · change (prefixSum (n + 1) : ℝ) ≤ (a (n + 1) : ℝ) + prefixSum n
    rw [prefixSum_succ, Nat.cast_add, add_comm]

theorem state_baseline (n : ℕ) (hn : 1 ≤ n) :
    state (n + 1) ≤ step .baseline (state n) := by
  apply state_next
  have h := baseline_update (n + 5) (by omega)
  simp only [show n + 5 - 2 = n + 3 by omega] at h
  change (a (n + 6) : ℝ) ≤ (a (n + 5) : ℝ) + a (n + 4) +
    a (n + 2) + a (n + 1) + prefixSum n
  rw [prefixSum_succ (n + 4), prefixSum_succ (n + 3), prefixSum_succ (n + 2),
    prefixSum_succ (n + 1), prefixSum_succ n] at h
  norm_num only [Nat.add_assoc] at h
  exact_mod_cast (show a (n + 6) ≤ a (n + 5) + a (n + 4) +
    a (n + 2) + a (n + 1) + prefixSum n by omega)

theorem state_middle (n : ℕ) (hn : 2 ≤ n) (hmid : 2 ≤ (middleGaps (n + 5)).card) :
    state (n + 1) ≤ step .middle (state n) := by
  apply state_next
  have h := improved_update_of_middle (by omega : 6 ≤ n + 5) hmid
  simp only [show n + 5 - 1 = n + 4 by omega] at h
  change (a (n + 6) : ℝ) ≤ (a (n + 5) : ℝ) + a (n + 3) +
    a (n + 2) + a (n + 1) + prefixSum n
  rw [prefixSum_succ (n + 4), prefixSum_succ (n + 3), prefixSum_succ (n + 2),
    prefixSum_succ (n + 1), prefixSum_succ n] at h
  norm_num only [Nat.add_assoc] at h
  exact_mod_cast (show a (n + 6) ≤ a (n + 5) + a (n + 3) +
    a (n + 2) + a (n + 1) + prefixSum n by omega)

theorem state_earlier (n : ℕ) (hn : 2 ≤ n) (hmid : (middleGaps (n + 5)).card ≤ 1) :
    state (n + 3) ≤ step .earlier (state (n + 2)) := by
  apply state_next
  have h := improved_update_of_earlier (by omega : 7 ≤ n + 5) hmid
  simp only [show n + 5 - 2 = n + 3 by omega] at h
  change (a (n + 8) : ℝ) ≤ (a (n + 7) : ℝ) + a (n + 6) +
    a (n + 4) + prefixSum (n + 2)
  rw [prefixSum_succ (n + 6), prefixSum_succ (n + 5), prefixSum_succ (n + 4),
    prefixSum_succ (n + 3), prefixSum_succ (n + 2)] at h
  norm_num only [Nat.add_assoc] at h
  exact_mod_cast (show a (n + 8) ≤ a (n + 7) + a (n + 6) +
    a (n + 4) + prefixSum (n + 2) by omega)

theorem state_baseSteps (n k : ℕ) (hn : 1 ≤ n) :
    state (n + k) ≤ baseSteps k (state n) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [baseSteps_succ]
    exact (state_baseline (n + k) (by omega)).trans (step_mono _ ih)

noncomputable def baseReal : ℝ := growthBase

noncomputable def realComparison (i : Fin 6) : ℝ := comparisonVector i

theorem real_certificate_middle :
    baseSteps 7 (step .middle realComparison) ≤
      fun i => baseReal ^ 8 * realComparison i := by
  unfold realComparison baseReal
  rw [step_cast, baseSteps_cast]
  intro i
  dsimp only
  exact_mod_cast certificate_middle i

theorem real_certificate_earlier :
    baseSteps 5 (step .earlier (baseSteps 2 realComparison)) ≤
      fun i => baseReal ^ 8 * realComparison i := by
  unfold realComparison baseReal
  rw [baseSteps_cast, step_cast, baseSteps_cast]
  intro i
  dsimp only
  exact_mod_cast certificate_earlier i

theorem block_bound {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 0 ≤ c)
    (h : state n ≤ fun i => c * realComparison i) :
    state (n + 8) ≤ fun i => (c * baseReal ^ 8) * realComparison i := by
  by_cases hm : 2 ≤ (middleGaps (n + 5)).card
  · have hs := state_baseSteps (n + 1) 7 (by omega)
    have hb := (state_middle n hn hm).trans (step_mono _ h)
    have hh := hs.trans (baseSteps_mono 7 hb)
    rw [step_scale, baseSteps_scale] at hh
    intro i
    exact (hh i).trans (by
      dsimp only
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (real_certificate_middle i) hc)
  · have hs := state_baseSteps (n + 3) 5 (by omega)
    have hb := (state_baseSteps n 2 (by omega)).trans (baseSteps_mono 2 h)
    have he := (state_earlier n hn (by omega : (middleGaps (n + 5)).card ≤ 1)).trans
      (step_mono _ hb)
    have hh := hs.trans (baseSteps_mono 5 he)
    rw [baseSteps_scale, step_scale, baseSteps_scale] at hh
    intro i
    exact (hh i).trans (by
      dsimp only
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (real_certificate_earlier i) hc)

theorem one_lt_baseReal : 1 < baseReal := by
  norm_num [baseReal, growthBase]

theorem baseReal_lt_established : baseReal < establishedBase := by
  have h5 : (223 / 100 : ℝ) < Real.sqrt 5 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs : (1363 / 500 : ℝ) < Real.sqrt (3 + 2 * Real.sqrt 5) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  unfold establishedBase
  norm_num [baseReal, growthBase]
  linarith

theorem realComparison_pos (i : Fin 6) : 0 < realComparison i := by
  unfold realComparison
  exact_mod_cast comparison_pos i

theorem growth_state_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ n ≥ 2,
    state n ≤ fun i => (c * baseReal ^ n) * realComparison i := by
  let ratio : Fin 10 × Fin 6 → ℝ := fun p =>
    state p.1 p.2 / (baseReal ^ (p.1 : ℕ) * realComparison p.2)
  obtain ⟨bound, hbound⟩ := (Set.finite_range ratio).bddAbove
  let c := max bound 0
  have hc : 0 ≤ c := le_max_right _ _
  have hr : 0 < baseReal := zero_lt_one.trans one_lt_baseReal
  refine ⟨c, hc, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n < 10
    · intro i
      have h := hbound (Set.mem_range_self ((⟨n, hsmall⟩ : Fin 10), i))
      have hratio : ratio ((⟨n, hsmall⟩ : Fin 10), i) ≤ c :=
        h.trans (le_max_left _ _)
      have hd := mul_pos (pow_pos hr n) (realComparison_pos i)
      have h' := (div_le_iff₀ hd).mp hratio
      simpa only [mul_assoc] using h'
    · let m := n - 8
      have hm : 2 ≤ m := by dsimp [m]; omega
      have hmn : m < n := by dsimp [m]; omega
      have he : m + 8 = n := by dsimp [m]; omega
      have h := block_bound hm (mul_nonneg hc (pow_nonneg hr.le m)) (ih m hmn hm)
      have hp : c * baseReal ^ m * baseReal ^ 8 = c * baseReal ^ n := by
        rw [mul_assoc, ← pow_add, he]
      rw [he, hp] at h
      exact h

theorem growth_main : ∃ r : ℝ, 1 < r ∧ r < establishedBase ∧
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => r ^ n) := by
  refine ⟨baseReal, one_lt_baseReal, baseReal_lt_established, ?_⟩
  obtain ⟨c, hc, hbound⟩ := growth_state_bound
  apply Asymptotics.IsBigO.of_bound c
  filter_upwards [Filter.eventually_ge_atTop (7 : ℕ)] with n hn
  have hm : 2 ≤ n - 5 := by omega
  have he : n - 5 + 5 = n := by omega
  have h := hbound (n - 5) hm 0
  change (a (n - 5 + 5) : ℝ) ≤ (c * baseReal ^ (n - 5)) * realComparison 0 at h
  rw [he, show realComparison 0 = 1 by norm_num [realComparison, comparisonVector], mul_one] at h
  have ha0 : (0 : ℝ) ≤ a n := Nat.cast_nonneg _
  have hr0 : 0 ≤ baseReal ^ n := pow_nonneg (zero_le_one.trans one_lt_baseReal.le) _
  simp only [Real.norm_eq_abs, abs_of_nonneg ha0, abs_of_nonneg hr0]
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ one_lt_baseReal.le (Nat.sub_le _ _)) hc)

end A343017
