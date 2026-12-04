import OMAStatements.S_mo_26166
import Mathlib

namespace MO26166
open OMA.S_mo_26166
open scoped BigOperators

private theorem prob_sum {n : ℕ} (w : Weight n) {i j : Fin n} (h : i ≠ j) :
    prob n w i j = ∑ r : Ranking n, if r i < r j then w r else 0 := by
  simp [prob, h, Finset.sum_filter]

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
    apply Finset.sum_pos'
    · intro s _
      split <;> simp [le_of_lt (hw.1 s)]
    · exact ⟨r, Finset.mem_univ _, by simpa [hr] using hw.1 r⟩
  have hc : prob n w i j + prob n w j i = 1 := by
    rw [prob_sum w hij, prob_sum w (Ne.symm hij), ← Finset.sum_add_distrib, ← hw.2]
    apply Finset.sum_congr rfl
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
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have h (r : Ranking n) :
      w r ≤ ((if r i < r j then w r else 0) + (if r j < r k then w r else 0)) +
          (if r k < r i then w r else 0) ∧
      ((if r i < r j then w r else 0) + (if r j < r k then w r else 0)) +
          (if r k < r i then w r else 0) ≤ 2 * w r := by
    have h₁ := r.injective.ne hij
    have h₂ := r.injective.ne hjk
    have h₃ := r.injective.ne hki
    have hp := hw.1 r
    split <;> split <;> split <;> constructor <;> first | omega | linarith
  constructor
  · rw [← hw.2]
    exact Finset.sum_le_sum (fun r _ => (h r).1)
  · calc
      _ ≤ ∑ r : Ranking n, 2 * w r := Finset.sum_le_sum (fun r _ => (h r).2)
      _ = 2 := by rw [← Finset.mul_sum, hw.2, mul_one]

end MO26166

namespace MO26166
open OMA.S_mo_26166
open scoped BigOperators

private theorem weight_le_one {n : ℕ} {w : Weight n} (hw : admissible n w) (r : Ranking n) :
    w r ≤ 1 := by
  rw [← hw.2]
  exact Finset.single_le_sum (fun s _ => (hw.1 s).le) (Finset.mem_univ r)

private theorem loss_ge_weight {n : ℕ} {w : Weight n} (hw : admissible n w)
    (W : Fin n → Fin n → ℕ) {lam : ℝ} (hlam : 0 < lam) (r : Ranking n) :
    -(lam * Real.log (w r)) ≤ loss n W lam w := by
  have hp (s : Ranking n) : Real.log (w s) ≤ 0 := Real.log_nonpos (hw.1 s).le (weight_le_one hw s)
  have hh : -Real.log (w r) ≤ ∑ s : Ranking n, -Real.log (w s) :=
    Finset.single_le_sum (fun s _ => neg_nonneg.mpr (hp s)) (Finset.mem_univ r)
  rw [Finset.sum_neg_distrib] at hh
  have hlik : (∑ i : Fin n, ∑ j : Fin n,
      if i = j then 0 else (W i j : ℝ) * Real.log (prob n w i j)) ≤ 0 := by
    refine Finset.sum_nonpos (fun i _ => Finset.sum_nonpos fun j _ => ?_)
    split
    · exact le_rfl
    · exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (Real.log_nonpos (pair_bounds hw i j).1.le (pair_bounds hw i j).2.1.le)
  unfold loss
  linarith [mul_le_mul_of_nonneg_left hh hlam.le]

private theorem continuous_prob (n : ℕ) (i j : Fin n) : Continuous (fun w : Weight n => prob n w i j) := by
  by_cases h : i = j
  · simp [prob, h, continuous_const]
  · simp only [prob, if_neg h]
    exact continuous_finsetSum _ (fun r _ => continuous_apply r)

private theorem continuousOn_loss (n : ℕ) (W : Fin n → Fin n → ℕ) (lam : ℝ) :
    ContinuousOn (loss n W lam) {w | admissible n w} := by
  have hp (i j : Fin n) : ContinuousOn (fun w => Real.log (prob n w i j)) {w | admissible n w} :=
    Real.continuousOn_log.comp (continuous_prob n i j).continuousOn
      (fun _ hw => (pair_bounds hw i j).1.ne')
  have hw (r : Ranking n) : ContinuousOn (fun w : Weight n => Real.log (w r)) {w | admissible n w} :=
    Real.continuousOn_log.comp (continuous_apply r).continuousOn (fun _ hw => (hw.1 r).ne')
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
  have hN : (0 : ℝ) < N := by
    exact_mod_cast Fintype.card_pos (α := Ranking n)
  let u : Weight n := fun _ => (N : ℝ)⁻¹
  have hu : admissible n u := by
    refine ⟨fun _ => inv_pos.mpr hN, ?_⟩
    simp only [u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hN.ne'
  let B := loss n W lam u
  let a := Real.exp (-B / lam)
  let K : Set (Weight n) := (Set.univ.pi fun _ => Set.Icc a 1) ∩ {w | ∑ r, w r = 1}
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_eq (continuous_finsetSum _ fun r _ => continuous_apply r) continuous_const)
  have adm (w : Weight n) (hw : w ∈ K) : admissible n w :=
    ⟨fun r => (Real.exp_pos _).trans_le (hw.1 r (Set.mem_univ r)).1, hw.2⟩
  have mem (w : Weight n) (hw : admissible n w) (hb : loss n W lam w ≤ B) : w ∈ K := by
    refine ⟨fun r _ => ⟨?_, weight_le_one hw r⟩, hw.2⟩
    change Real.exp (-B / lam) ≤ w r
    rw [← Real.log_le_log_iff (Real.exp_pos _) (hw.1 r), Real.log_exp, div_le_iff₀ hlam]
    have hr := (loss_ge_weight hw W hlam r).trans hb
    linarith
  obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn ⟨u, mem u hu le_rfl⟩
    ((continuousOn_loss n W lam).mono (fun w hw => adm w hw))
  refine ⟨w, adm w hw, fun v hv => ?_⟩
  by_cases hb : loss n W lam v ≤ B
  · exact hmin (mem v hv hb)
  · exact (hmin (mem u hu le_rfl)).trans (le_of_not_ge hb)

private noncomputable def middle {n : ℕ} (u v : Weight n) : Weight n := fun r => (u r + v r) / 2

private theorem admissible_middle {n : ℕ} {u v : Weight n}
    (hu : admissible n u) (hv : admissible n v) : admissible n (middle u v) := by
  refine ⟨fun r => by dsimp [middle]; positivity [hu.1 r, hv.1 r], ?_⟩
  change (∑ r, (u r + v r) / 2) = 1
  rw [← Finset.sum_div, Finset.sum_add_distrib, hu.2, hv.2]
  norm_num

private theorem prob_middle {n : ℕ} (u v : Weight n) (i j : Fin n) :
    prob n (middle u v) i j = (prob n u i j + prob n v i j) / 2 := by
  by_cases h : i = j
  · norm_num [prob, h]
  · simp only [prob, if_neg h]
    change (∑ r ∈ Finset.univ.filter (fun r : Ranking n => r i < r j), (u r + v r) / 2) = _
    rw [← Finset.sum_div, Finset.sum_add_distrib]

private theorem log_middle_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.log x + Real.log y) / 2 ≤ Real.log ((x + y) / 2) := by
  have half (a b : ℝ) : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
  simpa only [smul_eq_mul, half] using strictConcaveOn_log_Ioi.concaveOn.2 hx hy
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)

private theorem log_middle_lt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    (Real.log x + Real.log y) / 2 < Real.log ((x + y) / 2) := by
  have half (a b : ℝ) : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
  simpa only [smul_eq_mul, half] using strictConcaveOn_log_Ioi.2 hx hy hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)

private noncomputable def likelihoodTerm {n : ℕ} (W : Fin n → Fin n → ℕ) (w : Weight n) (i j : Fin n) : ℝ :=
  if i = j then 0 else (W i j : ℝ) * Real.log (prob n w i j)

theorem loss_middle_lt {n : ℕ} (W : Fin n → Fin n → ℕ) {lam : ℝ} (hlam : 0 < lam)
    {u v : Weight n} (hu : admissible n u) (hv : admissible n v) (hne : u ≠ v) :
    loss n W lam (middle u v) < (loss n W lam u + loss n W lam v) / 2 := by
  have hp (i j : Fin n) :
      (likelihoodTerm W u i j + likelihoodTerm W v i j) / 2 ≤ likelihoodTerm W (middle u v) i j := by
    by_cases h : i = j
    · simp [likelihoodTerm, h]
    · simp only [likelihoodTerm, if_neg h, prob_middle]
      have hlog := log_middle_le (pair_bounds hu i j).1 (pair_bounds hv i j).1
      calc
        _ = (W i j : ℝ) * ((Real.log (prob n u i j) + Real.log (prob n v i j)) / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
  have hs : ((∑ i, ∑ j, likelihoodTerm W u i j) + (∑ i, ∑ j, likelihoodTerm W v i j)) / 2 ≤
      ∑ i, ∑ j, likelihoodTerm W (middle u v) i j := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_le_sum (fun j _ => hp i j)
  have hw : ((∑ r, Real.log (u r)) + (∑ r, Real.log (v r))) / 2 <
      ∑ r, Real.log (middle u v r) := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_lt_sum (fun r _ => log_middle_le (hu.1 r) (hv.1 r)) ?_
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
    exact ⟨r, Finset.mem_univ _, log_middle_lt (hu.1 r) (hv.1 r) hr⟩
  change -(∑ i, ∑ j, likelihoodTerm W (middle u v) i j) -
    lam * (∑ r, Real.log (middle u v r)) <
    ((-(∑ i, ∑ j, likelihoodTerm W u i j) - lam * (∑ r, Real.log (u r))) +
     (-(∑ i, ∑ j, likelihoodTerm W v i j) - lam * (∑ r, Real.log (v r)))) / 2
  linarith [mul_lt_mul_of_pos_left hw hlam]

theorem solve (n : ℕ) (W : Fin n → Fin n → ℕ) (lam : ℝ) (hlam : 0 < lam) :
    ∃ w : Weight n, admissible n w ∧
      (∀ v, admissible n v → loss n W lam w ≤ loss n W lam v) ∧
      (∀ v, admissible n v → loss n W lam v = loss n W lam w → v = w) ∧
      (∀ i j, 0 < prob n w i j ∧ prob n w i j < 1 ∧ prob n w i j + prob n w j i = 1) ∧
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        1 ≤ prob n w i j + prob n w j k + prob n w k i ∧
        prob n w i j + prob n w j k + prob n w k i ≤ 2) := by
  obtain ⟨w, hw, hmin⟩ := exists_minimizer n W hlam
  refine ⟨w, hw, hmin, ?_, pair_bounds hw, fun i j k hij hjk hik =>
    triangle_bounds hw i j k hij hjk hik⟩
  intro v hv he
  by_contra hn
  have hm := loss_middle_lt W hlam hv hw hn
  have h := hmin (middle v w) (admissible_middle hv hw)
  linarith

end MO26166

theorem OMA.solution : type_of% @OMA.S_mo_26166.main := MO26166.solve
