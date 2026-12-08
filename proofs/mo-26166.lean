import OMAStatements.S_mo_26166
import Mathlib

namespace MO26166
open OMA.S_mo_26166 Finset Real
open scoped BigOperators

private theorem prob_sum {n : ℕ} (w : Weight n) {i j : Fin n} (h : i ≠ j) :
    prob n w i j = ∑ r : Ranking n, if r i < r j then w r else 0 := by
  simp [prob, h, sum_filter]

private theorem exists_order {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    ∃ r : Ranking n, r i < r j := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨1, h⟩
  · exact ⟨Equiv.swap i j, by simpa using h⟩

theorem pair_bounds {n : ℕ} {w : Weight n} (hw : admissible n w) (i j : Fin n) :
    0 < prob n w i j ∧ prob n w i j < 1 ∧ prob n w i j + prob n w j i = 1 := by
  by_cases hij : i = j
  · subst j
    norm_num [prob]
  have pos (i j : Fin n) (h : i ≠ j) : 0 < prob n w i j := by
    obtain ⟨r, hr⟩ := exists_order h
    rw [prob_sum w h]
    apply sum_pos'
    · intro s _
      split <;> simp [le_of_lt (hw.1 s)]
    · exact ⟨r, mem_univ _, by simpa [hr] using hw.1 r⟩
  have hc : prob n w i j + prob n w j i = 1 := by
    rw [prob_sum w hij, prob_sum w (Ne.symm hij), ← sum_add_distrib, ← hw.2]
    apply sum_congr rfl
    intro r _
    rcases lt_or_gt_of_ne (r.injective.ne hij) with h | h
    · simp [h, not_lt_of_gt h]
    · simp [h, not_lt_of_gt h]
  exact ⟨pos i j hij, by linarith [pos j i (Ne.symm hij)], hc⟩

theorem triangle_bounds {n : ℕ} {w : Weight n} (hw : admissible n w)
    (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    1 ≤ prob n w i j + prob n w j k + prob n w k i ∧
      prob n w i j + prob n w j k + prob n w k i ≤ 2 := by
  rw [prob_sum w hij, prob_sum w hjk, prob_sum w hki,
    ← sum_add_distrib, ← sum_add_distrib]
  let score (r : Ranking n) :=
    (if r i < r j then w r else 0) + (if r j < r k then w r else 0) +
      (if r k < r i then w r else 0)
  have h (r : Ranking n) : w r ≤ score r ∧ score r ≤ 2 * w r := by
    dsimp [score]
    have h₁ := r.injective.ne hij
    have h₂ := r.injective.ne hjk
    have h₃ := r.injective.ne hki
    have hp := hw.1 r
    split <;> split <;> split <;> constructor <;> first | omega | linarith
  constructor
  · rw [← hw.2]
    exact sum_le_sum (fun r _ => (h r).1)
  · calc
      _ ≤ ∑ r : Ranking n, 2 * w r := sum_le_sum (fun r _ => (h r).2)
      _ = 2 := by rw [← mul_sum, hw.2, mul_one]

private theorem weight_le_one {n : ℕ} {w : Weight n} (hw : admissible n w) (r : Ranking n) :
    w r ≤ 1 := by
  rw [← hw.2]
  exact single_le_sum (fun s _ => (hw.1 s).le) (mem_univ r)

private theorem loss_ge_weight {n : ℕ} {w : Weight n} (hw : admissible n w)
    (W : Fin n → Fin n → ℕ) {lam : ℝ} (hlam : 0 < lam) (r : Ranking n) :
    -(lam * log (w r)) ≤ loss n W lam w := by
  have hp (s : Ranking n) : log (w s) ≤ 0 := log_nonpos (hw.1 s).le (weight_le_one hw s)
  have hh : -log (w r) ≤ ∑ s : Ranking n, -log (w s) :=
    single_le_sum (fun s _ => neg_nonneg.mpr (hp s)) (mem_univ r)
  rw [sum_neg_distrib] at hh
  have hlik : (∑ i : Fin n, ∑ j : Fin n,
      if i = j then 0 else (W i j : ℝ) * log (prob n w i j)) ≤ 0 := by
    refine sum_nonpos (fun i _ => sum_nonpos fun j _ => ?_)
    split
    · exact le_rfl
    · exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (log_nonpos (pair_bounds hw i j).1.le (pair_bounds hw i j).2.1.le)
  unfold loss
  linarith [mul_le_mul_of_nonneg_left hh hlam.le]

private theorem continuous_prob (n : ℕ) (i j : Fin n) : Continuous (fun w : Weight n => prob n w i j) := by
  by_cases h : i = j
  · simp [prob, h, continuous_const]
  · simp only [prob, if_neg h]
    exact continuous_finsetSum _ (fun r _ => continuous_apply r)

private theorem continuousOn_loss (n : ℕ) (W : Fin n → Fin n → ℕ) (lam : ℝ) :
    ContinuousOn (loss n W lam) {w | admissible n w} := by
  have hp (i j : Fin n) : ContinuousOn (fun w => log (prob n w i j)) {w | admissible n w} :=
    continuousOn_log.comp (continuous_prob n i j).continuousOn
      (fun _ hw => (pair_bounds hw i j).1.ne')
  have hw (r : Ranking n) : ContinuousOn (fun w : Weight n => log (w r)) {w | admissible n w} :=
    continuousOn_log.comp (continuous_apply r).continuousOn (fun _ hw => (hw.1 r).ne')
  unfold loss
  refine (continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ fun j _ => ?_)).neg.sub
    (continuousOn_const.mul (continuousOn_finsetSum _ fun r _ => hw r))
  by_cases h : i = j
  · simp only [if_pos h]
    exact continuousOn_const
  · simp only [if_neg h]
    exact continuousOn_const.mul (hp i j)

theorem exists_minimizer (n : ℕ) (W : Fin n → Fin n → ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ w : Weight n, admissible n w ∧ ∀ v, admissible n v → loss n W lam w ≤ loss n W lam v := by
  let N := Fintype.card (Ranking n)
  have hN : (0 : ℝ) < N := by positivity
  let u : Weight n := fun _ => (N : ℝ)⁻¹
  have hu : admissible n u := by
    refine ⟨fun _ => inv_pos.mpr hN, ?_⟩
    simp only [u, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hN.ne'
  let B := loss n W lam u
  let K : Set (Weight n) :=
    (Set.univ.pi fun _ => Set.Icc (exp (-B / lam)) 1) ∩ {w | ∑ r, w r = 1}
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_eq (continuous_finsetSum _ fun r _ => continuous_apply r) continuous_const)
  have adm (w : Weight n) (hw : w ∈ K) : admissible n w :=
    ⟨fun r => (exp_pos _).trans_le (hw.1 r (Set.mem_univ r)).1, hw.2⟩
  have mem (w : Weight n) (hw : admissible n w) (hb : loss n W lam w ≤ B) : w ∈ K := by
    refine ⟨fun r _ => ⟨?_, weight_le_one hw r⟩, hw.2⟩
    change exp (-B / lam) ≤ w r
    rw [← log_le_log_iff (exp_pos _) (hw.1 r), log_exp, div_le_iff₀ hlam]
    have hr := (loss_ge_weight hw W hlam r).trans hb
    linarith
  obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn ⟨u, mem u hu le_rfl⟩
    ((continuousOn_loss n W lam).mono (fun w hw => adm w hw))
  refine ⟨w, adm w hw, fun v hv => ?_⟩
  by_cases hb : loss n W lam v ≤ B
  · exact hmin (mem v hv hb)
  · exact (hmin (mem u hu le_rfl)).trans (le_of_not_ge hb)

noncomputable def middle {n : ℕ} (u v : Weight n) : Weight n := fun r => (u r + v r) / 2

theorem admissible_middle {n : ℕ} {u v : Weight n}
    (hu : admissible n u) (hv : admissible n v) : admissible n (middle u v) := by
  refine ⟨fun r => by dsimp [middle]; positivity [hu.1 r, hv.1 r], ?_⟩
  change (∑ r, (u r + v r) / 2) = 1
  rw [← sum_div, sum_add_distrib, hu.2, hv.2]
  norm_num

private theorem prob_middle {n : ℕ} (u v : Weight n) (i j : Fin n) :
    prob n (middle u v) i j = (prob n u i j + prob n v i j) / 2 := by
  by_cases h : i = j
  · norm_num [prob, h]
  · simp only [prob, if_neg h]
    change (∑ r ∈ univ.filter (fun r : Ranking n => r i < r j), (u r + v r) / 2) = _
    rw [← sum_div, sum_add_distrib]

private theorem log_middle_lt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    (log x + log y) / 2 < log ((x + y) / 2) := by
  have half (a b : ℝ) : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
  simpa only [smul_eq_mul, half] using strictConcaveOn_log_Ioi.2 hx hy hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)

private theorem log_middle_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (log x + log y) / 2 ≤ log ((x + y) / 2) := by
  by_cases h : x = y
  · subst y
    rw [add_self_div_two, add_self_div_two]
  · exact (log_middle_lt hx hy h).le

private noncomputable def likelihoodTerm {n : ℕ} (W : Fin n → Fin n → ℕ) (w : Weight n) (i j : Fin n) : ℝ :=
  if i = j then 0 else (W i j : ℝ) * log (prob n w i j)

theorem loss_middle_lt {n : ℕ} (W : Fin n → Fin n → ℕ) {lam : ℝ} (hlam : 0 < lam)
    {u v : Weight n} (hu : admissible n u) (hv : admissible n v) (hne : u ≠ v) :
    loss n W lam (middle u v) < (loss n W lam u + loss n W lam v) / 2 := by
  have hp (i j : Fin n) :
      (likelihoodTerm W u i j + likelihoodTerm W v i j) / 2 ≤ likelihoodTerm W (middle u v) i j := by
    by_cases h : i = j
    · simp [likelihoodTerm, h]
    · simp only [likelihoodTerm, if_neg h, prob_middle]
      have hlog := log_middle_le (pair_bounds hu i j).1 (pair_bounds hv i j).1
      linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (W i j))]
  have hs : ((∑ i, ∑ j, likelihoodTerm W u i j) + (∑ i, ∑ j, likelihoodTerm W v i j)) / 2 ≤
      ∑ i, ∑ j, likelihoodTerm W (middle u v) i j := by
    simp only [← sum_add_distrib, sum_div]
    gcongr with i _ j _
    exact hp i j
  have hw : ((∑ r, log (u r)) + (∑ r, log (v r))) / 2 <
      ∑ r, log (middle u v r) := by
    rw [← sum_add_distrib, sum_div]
    refine sum_lt_sum (fun r _ => log_middle_le (hu.1 r) (hv.1 r)) ?_
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
    exact ⟨r, mem_univ _, log_middle_lt (hu.1 r) (hv.1 r) hr⟩
  let L (w : Weight n) := ∑ i, ∑ j, likelihoodTerm W w i j
  let R (w : Weight n) := ∑ r, log (w r)
  change -L (middle u v) - lam * R (middle u v) <
    ((-L u - lam * R u) + (-L v - lam * R v)) / 2
  change (L u + L v) / 2 ≤ L (middle u v) at hs
  change (R u + R v) / 2 < R (middle u v) at hw
  linarith [mul_lt_mul_of_pos_left hw hlam]

end MO26166

open MO26166 OMA.S_mo_26166

theorem OMA.solution : type_of% @OMA.S_mo_26166.main := by
  intro n W lam hlam
  obtain ⟨w, hw, hmin⟩ := exists_minimizer n W hlam
  refine ⟨w, hw, hmin, ?_, pair_bounds hw, fun i j k hij hjk hik =>
    triangle_bounds hw i j k hij hjk hik⟩
  intro v hv he
  by_contra hn
  have hm := loss_middle_lt W hlam hv hw hn
  have h := hmin (middle v w) (admissible_middle hv hw)
  linarith

