import Mathlib

namespace OMA.S_arxiv_2308_16794

open Filter MeasureTheory
open scoped ENNReal Topology

/-- The squared homogeneous Sobolev seminorm in the Gagliardo representation,
up to a positive factor depending only on s. -/
noncomputable def energy (s : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ z : ℝ × ℝ,
    ENNReal.ofReal ((f z.1 - f z.2)^2 / Real.rpow |z.1 - z.2| (1 + 2 * s))

noncomputable def criticalExponent (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 / (1 - 2 * s))

noncomputable def bubble (s a b c : ℝ) (x : ℝ) : ℝ :=
  c * Real.rpow (a + (x - b)^2) (-(1 - 2 * s) / 2)

/-- The Sobolev constant for this normalization, evaluated on an optimizer. -/
noncomputable def sobolevConstant (s : ℝ) : ℝ :=
  (energy s (bubble s 1 0 1)).toReal /
    (eLpNorm (bubble s 1 0 1) (criticalExponent s) volume).toReal ^ 2

noncomputable def distanceSquared (s : ℝ) (f : ℝ → ℝ) : ℝ :=
  sInf {D : ℝ | ∃ a b c : ℝ, 0 < a ∧ c ≠ 0 ∧
    D = (energy s (fun x => f x - bubble s a b c x)).toReal}

def Admissible (s : ℝ) (f : ℝ → ℝ) : Prop :=
  MemLp f (criticalExponent s) volume ∧ energy s f < ⊤ ∧ 0 < distanceSquared s f

noncomputable def quotient (s : ℝ) (f : ℝ → ℝ) : ℝ :=
  ((energy s f).toReal -
    sobolevConstant s * (eLpNorm f (criticalExponent s) volume).toReal ^ 2) /
    distanceSquared s f

end OMA.S_arxiv_2308_16794

-- Credit: @dynamicwebpaige

namespace OMA.R_arxiv_2308_16794_R1

def H1 : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 / 2 →
    sInf {q : ℝ | ∃ f : ℝ → ℝ,
      OMA.S_arxiv_2308_16794.Admissible s f ∧ q = OMA.S_arxiv_2308_16794.quotient s f} ≤
    4 * s / (3 + 2 * s)

def H2 : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 / 2 →
    let localGap := 4 * s / (3 + 2 * s)
    localGap ≤ sInf {q : ℝ | ∃ f : ℝ → ℝ,
      OMA.S_arxiv_2308_16794.Admissible s f ∧ q = OMA.S_arxiv_2308_16794.quotient s f} ∧
    ∀ f : ℕ → ℝ → ℝ,
      (∀ n, OMA.S_arxiv_2308_16794.Admissible s (f n) ∧
        OMA.S_arxiv_2308_16794.energy s (f n) = 1) →
      Filter.Tendsto (fun n => OMA.S_arxiv_2308_16794.quotient s (f n))
        Filter.atTop (nhds localGap) →
      Filter.Tendsto (fun n => OMA.S_arxiv_2308_16794.distanceSquared s (f n))
        Filter.atTop (nhds 0)

end OMA.R_arxiv_2308_16794_R1

/-!
Normalize the one-dimensional fractional Sobolev quotient from Fang,
arXiv 2612.20528v1, Theorem 1. The source definitions above are retained.
The analytic identification and the published theorem are hypotheses.
-/

namespace StabilityComparison

open OMA.S_arxiv_2308_16794 OMA.R_arxiv_2308_16794_R1
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- λ is Fang's positive dilation parameter. -/
def cone (V : ℝ → ℝ → E) : Set E :=
  {u | ∃ r b c : ℝ, 0 < r ∧ u = c • V r b}

def punctured (V : ℝ → ℝ → E) : Set E :=
  {u | ∃ r b c : ℝ, 0 < r ∧ c ≠ 0 ∧ u = c • V r b}

lemma hasPoint (V : ℝ → ℝ → E) : (punctured V).Nonempty :=
  ⟨(1 : ℝ) • V 1 0, 1, 0, 1, one_pos, one_ne_zero, rfl⟩

theorem sameDistance (V : ℝ → ℝ → E) (x : E) :
    infDist x (cone V) = infDist x (punctured V) := by
  have hsub : punctured V ⊆ cone V := by
    rintro u ⟨a, b, c, ha, _, rfl⟩
    exact ⟨a, b, c, ha, rfl⟩
  have hc : cone V ⊆ closure (punctured V) := by
    rintro u ⟨a, b, c, ha, rfl⟩
    by_cases h : c = 0
    · subst c
      have ht : Tendsto (fun r : ℝ => r • V a b) (𝓝[>] 0) (𝓝 ((0 : ℝ) • V a b)) :=
        (continuous_id.smul continuous_const).continuousWithinAt
      apply mem_closure_of_tendsto ht
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact ⟨a, b, r, ha, ne_of_gt hr, rfl⟩
    · exact subset_closure ⟨a, b, c, ha, h, rfl⟩
  apply le_antisymm (infDist_le_infDist_of_subset hsub (hasPoint V))
  rw [← infDist_closure (x := x) (s := punctured V)]
  exact infDist_le_infDist_of_subset hc ((hasPoint V).mono hsub)

omit [NormedSpace ℝ E] in
/-- The squared distance to a nonempty family, with an arbitrary positive
conversion factor, is an infimum of scaled squared distances. -/
theorem closest (x : E) (S : Set E) (hs : S.Nonempty) (A : ℝ) (ha : 0 < A) :
    sInf ((fun y => A * dist x y ^ 2) '' S) = A * infDist x S ^ 2 := by
  let T := (fun y => A * dist x y ^ 2) '' S
  have h0 : A * infDist x S ^ 2 ∈ lowerBounds T := by
    rintro _ ⟨y, hy, rfl⟩
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ infDist_nonneg (infDist_le_dist_of_mem hy) 2) ha.le
  refine le_antisymm ?_ (le_csInf (hs.image _) h0)
  rw [mul_comm A, ← div_le_iff₀ ha]
  suffices hh : Real.sqrt (sInf T / A) ≤ infDist x S from
    (Real.sqrt_le_iff.mp hh).2
  refine (le_infDist hs).2 ?_
  intro y hy
  refine Real.sqrt_le_iff.mpr ⟨dist_nonneg, (div_le_iff₀ ha).2 ?_⟩
  rw [mul_comm]
  exact csInf_le ⟨_, h0⟩ ⟨y, hy, rfl⟩

def finiteEnergy (s : ℝ) (f : ℝ → ℝ) : Prop :=
  MemLp f (criticalExponent s) volume ∧ energy s f < ⊤

/-- External identification of Gagliardo energy with a multiple of the
squared Fourier norm. Calibration uses the standard optimizer at scale one. -/
structure Model (s : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  X : (ℝ → ℝ) → E
  V : ℝ → ℝ → E
  A : ℝ
  ha : 0 < A
  S : ℝ
  energy_eq : ∀ f, finiteEnergy s f → (energy s f).toReal = A * ‖X f‖ ^ 2
  difference : ∀ f, finiteEnergy s f → ∀ r b c : ℝ, 0 < r →
    (energy s (fun x => f x - bubble s (r ^ 2) b c x)).toReal =
      A * dist (X f) (c • V r b) ^ 2
  optimizer : finiteEnergy s (bubble s 1 0 1)
  sharp : S = ‖X (bubble s 1 0 1)‖ ^ 2 /
    (eLpNorm (bubble s 1 0 1) (criticalExponent s) volume).toReal ^ 2

variable {s : ℝ} (M : Model s E)

theorem normalizedDistance {f : ℝ → ℝ} (hf : finiteEnergy s f) :
    distanceSquared s f = M.A * infDist (M.X f) (cone M.V) ^ 2 := by
  rw [sameDistance, ← closest _ _ (hasPoint M.V) _ M.ha]
  unfold distanceSquared
  congr 1
  ext d
  constructor
  · rintro ⟨a, b, c, ha, hc, rfl⟩
    refine ⟨c • M.V (Real.sqrt a) b, ⟨_, b, c, Real.sqrt_pos.2 ha, hc, rfl⟩, ?_⟩
    simpa only [Real.sq_sqrt ha.le] using
      (M.difference f hf (Real.sqrt a) b c (Real.sqrt_pos.2 ha)).symm
  · rintro ⟨u, ⟨a, b, c, ha, hc, rfl⟩, rfl⟩
    exact ⟨a ^ 2, b, c, by positivity, hc, (M.difference f hf a b c ha).symm⟩

noncomputable def paperQ (f : ℝ → ℝ) : ℝ :=
  (‖M.X f‖ ^ 2 - M.S * (eLpNorm f (criticalExponent s) volume).toReal ^ 2) /
    infDist (M.X f) (cone M.V) ^ 2

theorem sharp_eq : sobolevConstant s = M.A * M.S := by
  rw [sobolevConstant, M.energy_eq _ M.optimizer, M.sharp, mul_div_assoc]

theorem normalizedQuotient {f : ℝ → ℝ} (hf : finiteEnergy s f) :
    quotient s f = paperQ M f := by
  unfold quotient paperQ
  rw [normalizedDistance M hf, M.energy_eq f hf, sharp_eq M, mul_assoc, ← mul_sub]
  exact mul_div_mul_left _ _ M.ha.ne'

def outside (f : ℝ → ℝ) : Prop := finiteEnergy s f ∧ M.X f ∉ cone M.V

/-- The strict inequality and (1) in Fang, Theorem 1, after inserting
the stated value of the infimum. -/
def fang : Prop :=
  let γ := 4 * s / (3 + 2 * s)
  (sInf {q : ℝ | ∃ f, outside M f ∧ q = paperQ M f} = γ) ∧
  (∀ f, outside M f → γ < paperQ M f) ∧
  (∀ f : ℕ → ℝ → ℝ, (∀ n, outside M (f n)) →
    Tendsto (fun n => paperQ M (f n)) atTop (𝓝 γ) →
    Tendsto (fun n => infDist (M.X (f n)) (cone M.V) / ‖M.X (f n)‖) atTop (𝓝 0))

theorem compare {f : ℝ → ℝ} (hf : Admissible s f) :
    outside M f ∧ quotient s f = paperQ M f := by
  have he : finiteEnergy s f := ⟨hf.1, hf.2.1⟩
  refine ⟨⟨he, ?_⟩, normalizedQuotient M he⟩
  intro hi
  have hd := hf.2.2
  rw [normalizedDistance M he, infDist_zero_of_mem hi] at hd
  simp at hd

/-- Under strict stability a function outside the cone has positive distance.
This proof does not need a separate closedness assumption on the cone. -/
theorem admissible {f : ℝ → ℝ} (h : fang M) (hγ : 0 < 4 * s / (3 + 2 * s))
    (hf : outside M f) : Admissible s f := by
  refine ⟨hf.1.1, hf.1.2, ?_⟩
  have hd : infDist (M.X f) (cone M.V) ≠ 0 := by
    intro hz
    have hu := hγ.trans (h.2.1 f hf)
    simp [paperQ, hz] at hu
  rw [normalizedDistance M hf.1]
  exact mul_pos M.ha (sq_pos_of_ne_zero hd)

theorem normalizedLimit (f : ℝ → ℝ) (hf : Admissible s f) (h : energy s f = 1) :
    (infDist (M.X f) (cone M.V) / ‖M.X f‖)^2 = distanceSquared s f := by
  have he : finiteEnergy s f := ⟨hf.1, hf.2.1⟩
  have hnorm := M.energy_eq f he
  rw [h, ENNReal.toReal_one] at hnorm
  have hn : ‖M.X f‖ ^ 2 ≠ 0 := by
    intro hn
    simp [hn] at hnorm
  rw [normalizedDistance M he, div_pow, div_eq_iff hn, mul_right_comm, ← hnorm, one_mul]

theorem lowerBound (h : fang M) (hs : 0 < s) :
    4 * s / (3 + 2 * s) ≤ sInf {q : ℝ | ∃ f, Admissible s f ∧ q = quotient s f} := by
  have hγ : 0 < 4 * s / (3 + 2 * s) := by positivity
  have hne : {q : ℝ | ∃ f, outside M f ∧ q = paperQ M f}.Nonempty := by
    by_contra hn
    have hval := h.1
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sInf_empty] at hval
    exact hγ.ne hval
  obtain ⟨_, f, hf, _⟩ := hne
  refine le_csInf ⟨quotient s f, f, admissible M h hγ hf, rfl⟩ ?_
  rintro _ ⟨g, hg, rfl⟩
  rw [(compare M hg).2]
  exact (h.2.1 g (compare M hg).1).le

theorem step (paper : ∀ s : ℝ, 0 < s → s < 1 / 2 →
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (M : Model s E),
      fang M) : H2 := by
  intro s hs hs'
  obtain ⟨X, inst, scalar, D, hD⟩ := paper s hs hs'
  refine ⟨lowerBound D hD hs, ?_⟩
  intro f ha ht
  have hQ : Tendsto (fun n => paperQ D (f n)) atTop (𝓝 (4 * s / (3 + 2 * s))) := by
    exact ht.congr (fun n => (compare D (ha n).1).2)
  have hd := (hD.2.2 f (fun n => (compare D (ha n).1).1) hQ).pow 2
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at hd
  exact hd.congr (fun n => normalizedLimit D (f n) (ha n).1 (ha n).2)

end StabilityComparison

#print axioms StabilityComparison.sameDistance
#print axioms StabilityComparison.closest
#print axioms StabilityComparison.normalizedDistance
#print axioms StabilityComparison.sharp_eq
#print axioms StabilityComparison.normalizedQuotient
#print axioms StabilityComparison.compare
#print axioms StabilityComparison.admissible
#print axioms StabilityComparison.normalizedLimit
#print axioms StabilityComparison.lowerBound
#print axioms StabilityComparison.step
