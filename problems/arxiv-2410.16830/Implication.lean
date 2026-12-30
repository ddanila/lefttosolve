import OMAStatements.S_arxiv_2410_16830
open Filter MeasureTheory
open scoped Topology ENNReal
open private OMA.S_arxiv_2410_16830.diameterExponent OMA.S_arxiv_2410_16830.abovePower
  OMA.S_arxiv_2410_16830.belowPower OMA.S_arxiv_2410_16830.averagedProbability
  from OMAStatements.S_arxiv_2410_16830

/-!
Ancillary checks for the December 29 manuscript by @PythonProgrammer77 on
Conjecture 1.3 of Makowiec, Salvi and Sun. The analytic estimates remain
premises. The placeholder in the imported file is used only for its type.
-/
namespace DiameterComparison

/-- Weight of a broken chain summed over the absent edge, versus a full chain.
The ratio of full to broken is the reciprocal of the sum of resistances. -/
theorem oneGap {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℝ)
    (hc : ∀ i ∈ s, 0 < c i) :
    (∑ i ∈ s, ∏ j ∈ s.erase i, c j) = (∏ j ∈ s, c j) * ∑ i ∈ s, (c i)⁻¹ := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← s.prod_erase_mul c hi, mul_assoc, mul_inv_cancel₀ (hc i hi).ne', mul_one]

/-- §4.3. An anomalously small surviving boundary forces many affected components. -/
theorem manySplits {b b' d d₁ k : ℕ} (h : b ≤ (1+d)*b' + d₁*k)
    (hbad : (2+2*d)*b' < b) : b < 2*d₁*k := by
  nlinarith

/-- The factor from restoring ordinary chain lengths in the middle window. -/
theorem scaleExponent (n : ℝ) (hn : 0 < n) (γ : ℝ) :
    Real.sqrt (n * (n ^ (-γ)) ^ 3) / n ^ (-γ) = n ^ ((1-γ)/2) := by
  have E : n * (n ^ (-γ)) ^ 3 = n ^ (1 + (-γ)*(↑(3:ℕ) : ℝ)) := by
    rw [Real.rpow_add hn, Real.rpow_one, Real.rpow_mul_natCast hn.le]
  rw [E, Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le, ← Real.rpow_sub hn]
  congr 1
  push_cast
  ring

/-- Use the extended half-line, so zero inverse temperature gives infinity for n ≥ 2. -/
noncomputable def scale (β : ℕ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((n : ℝ) * Real.log n) / ENNReal.ofReal (β n)

noncomputable def probability (β : ℕ → ℝ) (a ε : ℝ) (n : ℕ) : ℝ :=
  OMA.S_arxiv_2410_16830.averagedProbability n (β n) (fun T =>
    (n : ℝ) ^ (a - ε) ≤ (T.diam : ℝ) ∧ (T.diam : ℝ) ≤ (n : ℝ) ^ (a + ε))

def Along (β : ℕ → ℝ) (x : ℝ≥0∞) : Prop :=
  ∀ u : ℕ → ℕ, Tendsto u atTop atTop → Tendsto (scale β ∘ u) atTop (𝓝 x) →
    ∀ ε : ℝ, 0 < ε → Tendsto (probability β (1/2) ε ∘ u) atTop (𝓝 1)

/-- The three alternatives in §§6 and 7.2–7.3 suffice even for oscillating scale. -/
theorem low {β : ℕ → ℝ} (hz : Along β 0) (ht : Along β ⊤)
    (hf : ∀ x : ℝ≥0∞, 0 < x → x < ⊤ → Along β x) :
    OMA.S_arxiv_2410_16830.diameterExponent β (1/2) := by
  intro ε hε
  change Tendsto (probability β (1/2) ε) atTop (𝓝 1)
  apply Filter.tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨x, _, v, hv, hl⟩ := isCompact_univ.tendsto_subseq
    (x := scale β ∘ u) (fun _ => Set.mem_univ _)
  have h : Along β x := by
    rcases eq_or_ne x 0 with rfl | hx
    · exact hz
    rcases eq_or_ne x ⊤ with rfl | htop
    · exact ht
    exact hf x (pos_iff_ne_zero.mpr hx) (lt_top_iff_ne_top.mpr htop)
  exact ⟨v, h (u ∘ v) (hu.comp hv.tendsto_atTop) hl ε hε⟩

/-- The precise exponents in (1), with the manuscript's probabilistic estimates
left explicit. Every event below uses the imported average over the unit cube. -/
theorem compare
    (estimates : ∀ β : ℕ → ℝ, (∀ n, 0 ≤ β n) →
      (OMA.S_arxiv_2410_16830.belowPower β 1 →
        Along β 0 ∧ Along β ⊤ ∧ (∀ x : ℝ≥0∞, 0 < x → x < ⊤ → Along β x)) ∧
      (∀ γ : ℝ, 0 < γ → γ < 1 / 3 →
        OMA.S_arxiv_2410_16830.abovePower β (1 + γ) →
        OMA.S_arxiv_2410_16830.belowPower β (1 + γ) →
        ∀ ε : ℝ, 0 < ε → Tendsto (probability β ((1-γ)/2) ε) atTop (𝓝 1)) ∧
      (OMA.S_arxiv_2410_16830.abovePower β (4/3) →
        ∀ ε : ℝ, 0 < ε → Tendsto (probability β (1/3) ε) atTop (𝓝 1))) :
    type_of% @OMA.S_arxiv_2410_16830.main := by
  intro β hn
  obtain ⟨ha,hb,hc⟩ := estimates β hn
  refine ⟨fun h => low (ha h).1 (ha h).2.1 (ha h).2.2, ?_, hc⟩
  intro γ hg hl hlower hupper
  rw [show (1:ℝ)/2 - γ/2 = (1-γ)/2 by ring]
  exact hb γ hg hl hlower hupper

#print axioms oneGap
#print axioms manySplits
#print axioms scaleExponent
#print axioms low
#print axioms compare
end DiameterComparison
