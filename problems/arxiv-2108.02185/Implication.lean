import OMAStatements.S_arxiv_2108_02185
import Mathlib

/-!
Comparison with the first assertion of Theorem A in @PythonProgrammer77,
The redundant graph at the rigidity transition and the maximum likelihood threshold.
The singleton computation adapts @dzako's normalization argument in
proofs/arxiv-2108.02185.R1.H1.lean, also used in the author's R2.
Theorem A itself is an explicit hypothesis.
-/
namespace ThresholdComparison
open Filter MeasureTheory OMA.S_arxiv_2108_02185
open scoped Topology

def equalEvent (n : ℕ) : Set (Graph n) := {G | mlt G = gcr G}

theorem weight (n : ℕ) (p : unitInterval) (G : Graph n) :
    graphWeight (p : ℝ) G = (SimpleGraph.binomialRandom (Fin n) p).real {G} := by
  classical
  unfold graphWeight edgeCount
  rw [measureReal_def, SimpleGraph.binomialRandom_singleton, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.coe_toReal, ENNReal.coe_toReal,
    unitInterval.coe_toNNReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
    Nat.card_eq_fintype_card, Fintype.card_fin, SimpleGraph.edgeFinset_card,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- The probability in the statement is exactly the binomial random graph
measure of the set of graphs with equal thresholds. -/
theorem event (n : ℕ) (p : unitInterval) :
    equalityProbability n p =
      (SimpleGraph.binomialRandom (Fin n) p).real (equalEvent n) := by
  classical
  have : MeasurableSingletonClass (SimpleGraph (Fin n)) := by
    constructor
    intro G
    have e : {G} = SimpleGraph.edgeSet ⁻¹' {G.edgeSet} := by
      ext H
      simp
    rw [e]
    exact SimpleGraph.measurable_edgeSet (measurableSet_singleton _)
  let s := (Finset.univ : Finset (Graph n)).filter (fun G => mlt G = gcr G)
  have he : (↑s : Set (Graph n)) = equalEvent n := by
    ext G
    simp [s, equalEvent]
  rw [← he, ← sum_measureReal_singleton]
  simp only [s, Finset.sum_filter, equalityProbability, weight]

/-- The paper specifies edge probability c/n for all sufficiently large n.
No convention at small orders is needed here. -/
def TheoremA : Prop :=
  ∀ c : ℝ, 0 < c → ∃ p : ℕ → unitInterval,
    (∀ᶠ n : ℕ in atTop, (p n : ℝ) = c / (n : ℝ)) ∧
    Tendsto (fun n => (SimpleGraph.binomialRandom (Fin n) (p n)).real (equalEvent n))
      atTop (𝓝 1)

theorem to_statement (ha : TheoremA) : type_of% @OMA.S_arxiv_2108_02185.main := by
  intro c hc
  obtain ⟨p, hp, h⟩ := ha c hc
  refine h.congr' ?_
  filter_upwards [hp] with n hn
  rw [← hn, min_eq_right (p n).property.2, event]

/-- The factor left in the forward difference of the trapezoid error. -/
lemma factor (w : ℝ) (hw : 0 ≤ w) (k : ℕ) :
    0 ≤ 1 - ((k : ℝ) + 1) * w^k + (k : ℝ) * w^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [pow_succ w (k+1)]
    rw [pow_succ w k] at ih ⊢
    have h := mul_nonneg (mul_nonneg (show 0 ≤ (k : ℝ) + 1 by positivity)
      (pow_nonneg hw k)) (sq_nonneg (1-w))
    linarith only [ih, h]

/-- Algebraic version of the strict inequality following (10). -/
lemma trapezoid (w : ℝ) (hw : 0 ≤ w) (h1 : w < 1) (d : ℕ) (hd : 2 ≤ d) :
    2 * (1 - w^(d+1)) < ((d : ℝ)+1) * (1-w) * (1 + w^d) := by
  induction d, hd using Nat.le_induction with
  | base =>
    norm_num
    linarith only [pow_pos (sub_pos.mpr h1) 3]
  | succ d _ ih =>
    have h := mul_nonneg (sub_nonneg.mpr h1.le) (factor w hw d)
    push_cast
    rw [pow_succ w (d+1)]
    rw [pow_succ w d] at ih h ⊢
    linarith only [h, ih]

/-- The two sides of the claimed limiting forest identity cannot agree
at a nontrivial extinction probability. This holds for every d ≥ 2. -/
theorem forest (d : ℕ) (hd : 2 ≤ d) (w q : ℝ) (h0 : 0 ≤ w) (h1 : w < 1)
    (hq : q * (1 - w^d) = 1 - w) :
    1 - ((d : ℝ) + 1) * q / 2 <
      w^d * w - ((d : ℝ) + 1) * q * (w^d)^2 / 2 := by
  have h := trapezoid w h0 h1 d hd
  rw [← hq, pow_succ] at h
  linarith only [h]

end ThresholdComparison

#print axioms ThresholdComparison.weight
#print axioms ThresholdComparison.event
#print axioms ThresholdComparison.to_statement
#print axioms ThresholdComparison.forest
