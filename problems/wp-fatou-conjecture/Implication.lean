import FatouOpen
import FormalConjectures.Wikipedia.Mandelbrot

/-!
Comparison with Jaswal, Corollary 1.3. The only external input to the
interior argument is that an interior parameter has a finite attracting cycle.
Openness is @PhantasticUniverse's merged proof (PR 211566). The critical
orbit argument below uses inverse branches on a disk and Cauchy's estimate.
-/

open Filter Topology Bornology Metric Function Set
open OMA.S_wp_fatou_conjecture

namespace FatouComparison

variable {c z : ℂ} {p : ℕ}

theorem quad_diff (c : ℂ) : Differentiable ℂ (quadMap c) := by
  unfold quadMap
  fun_prop

theorem attracting_disk {F : ℂ → ℂ} (hd : DifferentiableAt ℂ F z) (hz : F z = z)
    (ha : ‖deriv F z‖ < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball z r, Tendsto (fun n : ℕ => F^[n] x) atTop (𝓝 z) := by
  obtain ⟨q, hq, h1⟩ := exists_between ha
  have h0 := lt_of_le_of_lt (norm_nonneg _) hq
  have hb : ∀ᶠ x in 𝓝 z, dist (F x) z ≤ q * dist x z := by
    have hu := hd.hasDerivAt.tendsto_slope.norm.eventually (gt_mem_nhds hq)
    rw [eventually_nhdsWithin_iff] at hu
    filter_upwards [hu] with x hx
    by_cases h : x = z
    · simp [h, hz]
    have hlt : ‖slope F z x‖ < q := hx h
    rw [slope_def_module, norm_smul, norm_inv, hz, ← dist_eq_norm_sub, ← dist_eq_norm_sub,
      ← div_eq_inv_mul] at hlt
    exact ((div_lt_iff₀ (dist_pos.mpr h)).mp hlt).le
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hb
  refine ⟨r, hr, fun x hx => ?_⟩
  have step (n : ℕ) : dist (F^[n] x) z ≤ q ^ n * dist x z ∧ dist (F^[n] x) z < r := by
    induction n with
    | zero => simpa using mem_ball.mp hx
    | succ n ih =>
      rw [iterate_succ_apply', pow_succ']
      have h := hball ih.2
      exact ⟨h.trans (by rw [mul_assoc]; gcongr; exact ih.1),
        lt_of_le_of_lt h ((mul_le_of_le_one_left dist_nonneg h1.le).trans_lt ih.2)⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).mul_const (dist x z)
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (step n).1) (by simpa using hlim)

/-- Lift an entire disk backwards, through a prescribed preimage of its center.
Avoiding every iterate of zero rules out the critical value at every stage. -/
theorem inverse {r : ℝ} (hr : 0 < r)
    (avoid : ∀ i : ℕ, (quadMap c)^[i] 0 ∉ ball z r)
    (m : ℕ) (w : ℂ) (hw : (quadMap c)^[m] w = z) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball z r) ∧ g z = w ∧
      ∀ x : ℂ, (quadMap c)^[m] (g x) = x := by
  induction m generalizing w with
  | zero => exact ⟨id, differentiableOn_id, hw.symm, fun x => rfl⟩
  | succ m ih =>
    rw [iterate_succ_apply] at hw
    obtain ⟨g, hg, hz, hright⟩ := ih (quadMap c w) hw
    have hnv : 0 ∉ (fun x => g x - c) '' (ball z r) := by
      rintro ⟨x, hx, he⟩
      have hh := sub_eq_zero.mp he
      apply avoid (m + 1)
      rw [iterate_succ_apply, show quadMap c 0 = g x by simp [quadMap, hh], hright]
      exact hx
    have hsc : IsSimplyConnected (ball z r) := by
      let : ContractibleSpace (ball z r) := Metric.contractibleSpace_ball hr
      exact inferInstanceAs (SimplyConnectedSpace (ball z r))
    obtain ⟨s, hs, hs2⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_ball
      (hg.continuousOn.sub continuousOn_const) hnv (show 2 ≠ (0 : ℕ) by decide)
    change ∀ x, s x ^ 2 = g x - c at hs2
    have hsd : DifferentiableOn ℂ s (ball z r) := by
      intro x hx
      have hs0 : s x ≠ 0 := by
        intro he
        refine hnv ⟨x, hx, ?_⟩
        change g x - c = 0
        rw [← hs2 x, he, zero_pow (by decide : 2 ≠ (0 : ℕ))]
      have hder : HasDerivAt (fun y : ℂ => y ^ 2) (2 * s x) (s x) := by
        simpa using (hasDerivAt_id' (s x)).fun_pow 2
      have hh := ((hg.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt.sub_const c)
      exact (HasDerivAt.of_comp_left (hs.continuousAt (isOpen_ball.mem_nhds hx)) hder hh
        (mul_ne_zero (by norm_num) hs0) (Eventually.of_forall hs2)).differentiableAt.differentiableWithinAt
    have hsz : s z ^ 2 = w ^ 2 := by rw [hs2, hz]; simp [quadMap]
    have hstep (u : ℂ → ℂ) (hu : ∀ x, u x ^ 2 = g x - c) (x : ℂ) :
        (quadMap c)^[m+1] (u x) = x := by
      rw [iterate_succ_apply, show quadMap c (u x) = g x by simp [quadMap, hu], hright]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsz with h | h
    · exact ⟨s, hsd, h, hstep s hs2⟩
    · exact ⟨fun x => -s x, hsd.neg, by simp [h], hstep _ (by simp [hs2])⟩

/-- Every preimage of a bounded disk has a common bound, independent of the depth. -/
theorem preimage_bound (c w : ℂ) (k : ℕ) :
    ‖w‖ ≤ max (‖c‖ + 2) ‖(quadMap c)^[k] w‖ := by
  induction k generalizing w with
  | zero => exact le_max_right _ _
  | succ k ih =>
    rw [iterate_succ_apply]
    by_cases h : ‖w‖ ≤ ‖c‖ + 2
    · exact h.trans (le_max_left _ _)
    apply le_trans _ (ih _)
    have h2 := norm_le_norm_add_norm_sub (quadMap c w) (w ^ 2)
    rw [show quadMap c w - w ^ 2 = c by simp [quadMap], norm_pow] at h2
    nlinarith [norm_nonneg c, sq_nonneg (‖w‖ - 1)]

/-- A finite attracting cycle of a quadratic attracts its critical point. -/
theorem captures (ha : IsAttractingCycle (quadMap c) p z) :
    ∃ j : ℕ, Tendsto (fun k : ℕ => (quadMap c)^[j + p * k] 0) atTop (𝓝 z) := by
  obtain ⟨_, hz, hd, hlt⟩ := ha
  obtain ⟨r, hr, hlim⟩ := attracting_disk hd hz hlt
  by_contra hn
  have avoid : ∀ i : ℕ, (quadMap c)^[i] 0 ∉ ball z r := by
    intro i hi
    apply hn
    refine ⟨i, ?_⟩
    convert hlim _ hi using 1
    ext k
    rw [add_comm, iterate_add_apply, iterate_mul]
  let R := r / 2
  have hR : 0 < R := half_pos hr
  let C := max (‖c‖ + 2) (‖z‖ + r)
  have hc : closedBall z R ⊆ ball z r :=
    closedBall_subset_ball (half_lt_self hr)
  let mult := deriv ((quadMap c)^[p]) z
  have hnlim : Tendsto (fun k : ℕ => ‖mult‖ ^ k * (C / R)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt).mul_const (C / R)
  obtain ⟨k, hk⟩ := (hnlim.eventually (gt_mem_nhds zero_lt_one)).exists
  have hfix : (quadMap c)^[p * k] z = z := by
    rw [iterate_mul]
    exact IsFixedPt.iterate hz k
  obtain ⟨g, hg, hg0, gg⟩ := inverse hr avoid (p * k) z hfix
  have hbound : ‖deriv g z‖ ≤ C / R := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR (hg.diffContOnCl_ball hc)
    intro w hw
    have h1 := preimage_bound c (g w) (p * k)
    rw [gg] at h1
    have h2 : dist w z < r := mem_ball.mp (hc (sphere_subset_closedBall hw))
    rw [dist_eq_norm_sub] at h2
    exact h1.trans (max_le_max le_rfl (by linarith [norm_le_norm_add_norm_sub z w, norm_sub_rev z w]))
  have hder : HasDerivAt ((quadMap c)^[p*k]) (mult ^ k) (g z) := by
    rw [hg0, iterate_mul]
    exact HasDerivAt.iterate z hd.hasDerivAt hz k
  have hcomp := hder.comp z (hg.differentiableAt (ball_mem_nhds z hr)).hasDerivAt
  have he : (quadMap c)^[p*k] ∘ g = id := funext gg
  rw [he] at hcomp
  have ht := congrArg norm (hcomp.unique (hasDerivAt_id z))
  rw [norm_mul, norm_pow, norm_one] at ht
  have heq := mul_le_mul_of_nonneg_left hbound (pow_nonneg (norm_nonneg mult) k)
  rw [ht] at heq
  exact (not_lt_of_ge heq) hk

open Mandelbrot (mandelbrotSet)

/-- The Fatou listing counts escape in addition to finite attracting cycles. -/
theorem characterize (c : ℂ) : IsHyperbolicParam c ↔
    c ∉ mandelbrotSet ∨ ∃ p z, Mandelbrot.IsAttractingCycle (quadMap c) p z := by
  constructor
  · rintro (he | ⟨p, z, h, _⟩)
    · exact Or.inl (fun h => h he)
    · exact Or.inr ⟨p, z, h⟩
  · rintro (he | ⟨p, z, h⟩)
    · exact Or.inl (not_not.mp he)
    · exact Or.inr ⟨p, z, h, captures h⟩

/-- Only use the interior conclusion, not the boundary area statement. -/
theorem sufficient
    (hint : ∀ c ∈ interior mandelbrotSet, ∃ p z,
      Mandelbrot.IsAttractingCycle (quadMap c) p z) :
    type_of% @OMA.S_wp_fatou_conjecture.main := by
  refine ⟨OMA.solution, fun c => _root_.mem_closure_iff.mpr ?_⟩
  intro U hopen hc
  by_cases h : U ⊆ mandelbrotSet
  · exact ⟨c, hc, (characterize c).mpr (Or.inr (hint c (interior_maximal h hopen hc)))⟩
  · obtain ⟨d, hd, he⟩ := Set.not_subset.mp h
    exact ⟨d, hd, (characterize d).mpr (Or.inl he)⟩


theorem minus_one : IsHyperbolicParam (-1) := by
  apply (characterize _).mpr
  right
  refine ⟨2, 0, ?_⟩
  have he : quadMap (-1) = fun z : ℂ => z ^ 2 - 1 := by ext; simp [quadMap, sub_eq_add_neg]
  rw [he]
  exact Mandelbrot.isAttractingCycle_z_squared_minus_one

theorem three : IsHyperbolicParam 3 := by
  apply (characterize _).mpr
  left
  rw [Mandelbrot.mandelbrotSet_eq]
  intro h
  have hb : ‖(fun z : ℂ => z ^ 2 + 3)^[1] 0‖ ≤ 2 := h 1
  norm_num at hb

/-- At -2 the critical point lands on the repelling fixed point 2. -/
theorem minus_two : ¬ IsHyperbolicParam (-2) := by
  let F := quadMap (-2)
  have hz : F 2 = 2 := by norm_num [F, quadMap]
  have hbase : F^[2] 0 = 2 := by norm_num [F, quadMap, iterate_succ_apply']
  have h2 (n : ℕ) (hn : 2 ≤ n) : F^[n] 0 = 2 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
    rw [hm, add_comm, iterate_add_apply, hbase]
    exact IsFixedPt.iterate hz m
  have hcrit : ∀ᶠ n in atTop, F^[n] 0 = 2 := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn using h2 n hn
  rintro (he | ⟨p, z, ⟨hp, _, _, hnorm⟩, j, hconv⟩)
  · have ht : ∀ᶠ n in atTop, F^[n] 0 ∈ ({(2 : ℂ)} : Set ℂ)ᶜ :=
      he (show ({(2 : ℂ)} : Set ℂ)ᶜ ∈ cobounded ℂ from isBounded_singleton)
    obtain ⟨n, hn, heq⟩ := (ht.and hcrit).exists
    exact hn heq
  · have hlim : Tendsto (fun n => F^[j + p * n] 0) atTop (𝓝 (2 : ℂ)) := by
      apply (tendsto_const_nhds (x := (2 : ℂ))).congr'
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
      exact (h2 _ (hn.trans ((Nat.le_mul_of_pos_left n hp).trans (Nat.le_add_left _ _)))).symm
    have he : z = 2 := tendsto_nhds_unique hconv hlim
    have hder : HasDerivAt F 4 2 := by
      unfold F quadMap
      have hb := (hasDerivAt_id' (2 : ℂ)).fun_pow 2
      norm_num at hb
      exact hb.add_const (-2)
    change ‖deriv F^[p] z‖ < 1 at hnorm
    rw [he, (HasDerivAt.iterate 2 hder hz p).deriv, norm_pow] at hnorm
    exact (not_lt_of_ge (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ ‖(4 : ℂ)‖))) hnorm

#print axioms minus_one
#print axioms three
#print axioms minus_two
#print axioms OMA.solution
#print axioms attracting_disk
#print axioms inverse
#print axioms preimage_bound
#print axioms captures
#print axioms characterize
#print axioms sufficient

end FatouComparison
