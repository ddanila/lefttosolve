import OMAReductions.R_oeis_a048820_R1_H3_R1_H1_R1
import Mathlib

/-!
# Decreasing displacements of the Minkowski question-mark function
-- Credit: @minimumnz, desk notes 2503801–2503804 (the first pair and the refinement idea).
-- Source: https://lefttosolve.com/api/desk/board?problem=oeis-a048820.R1.H3.R1.H1
-- Credit: @ddanila (contraction on a complete space and the infinite family).

We use the contraction theorem to construct a continuous solution of the two equations.
For n ≥ 8 the points (5n+3)/(12n+7) decrease toward 5/12. Their displacement
increases in the index, contradicting the direction demanded in both H1 statements.
This does not disprove uniqueness of a zero.
-/

open Set OMA.S_oeis_a048820
open scoped NNReal
noncomputable section
namespace Displacement

private abbrev Maps := BoundedContinuousFunction ℝ ℝ

private def ends : Set Maps := {f | f 0 = 0} ∩ {f | f 1 = 1}

private instance : IsClosed ends :=
  (isClosed_eq (continuous_eval_const _) continuous_const).inter
    (isClosed_eq (continuous_eval_const _) continuous_const)

private instance : Nonempty ends := by
  let g : Maps := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ => max 0 (min 1 x)) (by fun_prop) 1 (by
      intro x
      simp only [Real.norm_eq_abs, abs_of_nonneg (le_max_left (0:ℝ) (min 1 x))]
      exact max_le zero_le_one (min_le_left _ _))
  exact ⟨g, by change max (0:ℝ) (min 1 0) = 0 ∧ max (0:ℝ) (min 1 1) = 1
               norm_num⟩

private def splitMap (g : ends) (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then g.val (x / (1 - x)) / 2 else 1 - g.val ((1 - x) / x) / 2

private lemma cont (g : ends) : Continuous (splitMap g) := by
  unfold splitMap
  apply continuous_if_le continuous_id' continuous_const
  · apply ContinuousOn.div_const
    apply g.val.continuous.comp_continuousOn
    exact (continuousOn_id' _).div (continuousOn_const.sub (continuousOn_id' _))
      (by intro x h; change x ≤ 1 / 2 at h; linarith)
  · apply ContinuousOn.sub continuousOn_const
    apply ContinuousOn.div_const
    apply g.val.continuous.comp_continuousOn
    exact (continuousOn_const.sub (continuousOn_id' _)).div (continuousOn_id' _)
      (by intro x h; change 1 / 2 ≤ x at h; linarith)
  · intro x h
    change x = 1 / 2 at h
    have e : g.val 1 = 1 := g.property.2
    subst x
    norm_num [e]

private def refineMap (g : ends) : ends := by
  let h : Maps := BoundedContinuousFunction.ofNormedAddCommGroup
    (splitMap g) (cont g) (1 + ‖g.val‖) (by
      intro x
      have ha := g.val.norm_coe_le_norm (x / (1 - x))
      have hb := g.val.norm_coe_le_norm ((1 - x) / x)
      rw [Real.norm_eq_abs, abs_le] at ha hb
      rw [Real.norm_eq_abs, abs_le]
      unfold splitMap
      split <;> constructor <;> linarith)
  refine ⟨h, ?_⟩
  have e : g.val 0 = 0 := g.property.1
  change splitMap g 0 = 0 ∧ splitMap g 1 = 1
  norm_num [splitMap, e]

private lemma contraction : ContractingWith (1 / 2 : ℝ≥0) refineMap := by
  refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro g h
  change dist (refineMap g).val (refineMap h).val ≤ _ * dist g.val h.val
  rw [BoundedContinuousFunction.dist_le_iff_of_nonempty]
  intro x
  have ht (z : ℝ) := BoundedContinuousFunction.dist_coe_le_dist (f := g.val) (g := h.val) z
  simp only [Real.dist_eq, abs_le] at ht
  change dist (splitMap g x) (splitMap h x) ≤ _ * dist g.val h.val
  rw [Real.dist_eq, abs_le]
  norm_num [splitMap]
  split <;> constructor <;> linarith [ht (x / (1 - x)), ht ((1 - x) / x)]

theorem existence : ∃ f, IsMinkowskiQuestionMark f := by
  let g := ContractingWith.fixedPoint refineMap contraction
  have hg : refineMap g = g := contraction.fixedPoint_isFixedPt
  let f : ℝ → ℝ := g.val
  have fix (x : ℝ) : f x =
      if x ≤ 1 / 2 then f (x / (1 - x)) / 2 else 1 - f ((1 - x) / x) / 2 :=
    congrArg (fun h : ends => h.val x) hg.symm
  have f1 : f 1 = 1 := g.property.2
  refine ⟨f, g.val.continuous.continuousOn, g.property.1, f1, ?_, ?_⟩
  · intro x _
    rw [fix (1 - x), fix x, sub_sub_cancel]
    rcases lt_trichotomy x (1/2) with a|a|a
    · rw [if_neg (by linarith), if_pos a.le]
    · subst x
      norm_num [f1]
    · rw [if_pos (by linarith), if_neg (by linarith), sub_sub_cancel]
  · rintro x ⟨p,q⟩
    have d : 0 < 1 + x := by linarith
    have b : x / (1+x) ≤ 1/2 := (div_le_iff₀ d).mpr (by linarith)
    rw [fix, if_pos b]
    have e : 1 - x/(1+x) ≠ 0 := by linarith
    rw [show (x/(1+x))/(1-x/(1+x)) = x from (div_eq_iff e).2 (by field_simp; ring)]

-- Credit: @julianibarz (the following branch calculation).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db2e70470df053af0c2dc708604f2d3a528fccce/reductions/oeis-a048820.R1.lean#L34-L97
private lemma reflect_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 - t ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩

private lemma left_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t / (1 + t) ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity [ht.1], (div_le_one (by linarith [ht.1])).mpr (by linarith)⟩

private lemma right_branch {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 / (2 - t) ∈ Icc (0 : ℝ) 1 ∧ f (1 / (2 - t)) = (1 + f t) / 2 := by
  have hr : 1 - (1 - t) / (1 + (1 - t)) = 1 / (2 - t) := by
    have hden : 2 - t ≠ 0 := by linarith [ht.2]
    rw [show 1 + (1 - t) = 2 - t by ring]
    apply (eq_div_iff hden).mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hden]
    ring
  have ht' := reflect_mem ht
  have hm := left_mem ht'
  rw [← hr]
  refine ⟨reflect_mem hm, ?_⟩
  rw [hf.2.2.2.1 _ hm, hf.2.2.2.2 _ ht', hf.2.2.2.1 _ ht]
  ring

private lemma left_div (a b : ℝ) (hb : b ≠ 0) :
    (a / b) / (1 + a / b) = a / (b + a) := by
  rw [show 1 + a / b = (b + a) / b by rw [add_div, div_self hb],
    div_div_div_cancel_right₀ hb]

private lemma right_div (a b : ℝ) (hb : b ≠ 0) :
    1 / (2 - a / b) = b / (2 * b - a) := by
  rw [show 2 - a / b = (2 * b - a) / b by rw [sub_div, mul_div_cancel_right₀ _ hb],
    one_div_div]

/-- Apply the left and right Stern–Brocot branches, in the order right, left,
right, right, left. The corresponding binary prefix is 01101. -/
private lemma branch_value {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    f ((5 - 2 * t) / (12 - 5 * t)) = (13 + f t) / 32 := by
  have ht₂ : 0 < 2 - t := by linarith [ht.2]
  have ht₃ : 0 < 3 - t := by linarith [ht.2]
  have ht₅ : 0 < 5 - 2 * t := by linarith [ht.2]
  have ht₇ : 0 < 7 - 3 * t := by linarith [ht.2]
  obtain ⟨ha, fa⟩ := right_branch hf ht
  have hb := left_mem ha
  have fb := hf.2.2.2.2 _ ha
  have e₁ : (1 / (2 - t)) / (1 + 1 / (2 - t)) = 1 / (3 - t) := by
    rw [left_div _ _ ht₂.ne', show 2 - t + 1 = 3 - t by ring]
  rw [e₁] at hb fb
  obtain ⟨hc, fc⟩ := right_branch hf hb
  have e₂ : 1 / (2 - 1 / (3 - t)) = (3 - t) / (5 - 2 * t) := by
    rw [right_div _ _ ht₃.ne', show 2 * (3 - t) - 1 = 5 - 2 * t by ring]
  rw [e₂] at hc fc
  obtain ⟨hd, fd⟩ := right_branch hf hc
  have e₃ : 1 / (2 - (3 - t) / (5 - 2 * t)) = (5 - 2 * t) / (7 - 3 * t) := by
    rw [right_div _ _ ht₅.ne', show 2 * (5 - 2 * t) - (3 - t) = 7 - 3 * t by ring]
  rw [e₃] at hd fd
  have fe := hf.2.2.2.2 _ hd
  have e₄ : ((5 - 2 * t) / (7 - 3 * t)) / (1 + (5 - 2 * t) / (7 - 3 * t)) =
      (5 - 2 * t) / (12 - 5 * t) := by
    rw [left_div _ _ ht₇.ne', show 7 - 3 * t + (5 - 2 * t) = 12 - 5 * t by ring]
  rw [e₄] at fe
  rw [fe, fd, fc, fb, fa]
  ring

def point (n : ℕ) : ℝ := (5 * n + 3) / (12 * n + 7)

lemma point_in (n : ℕ) (hn : 8 ≤ n) : point n ∈ Ioo (5 / 12 : ℝ) (3 / 7) := by
  have hn' : 8 ≤ (n : ℝ) := by exact_mod_cast hn
  unfold point
  have h : (0 : ℝ) < 12 * n + 7 := by positivity
  exact ⟨(lt_div_iff₀ h).mpr (by linarith), (div_lt_iff₀ h).mpr (by linarith)⟩

lemma reciprocal {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (n : ℕ) :
    f (1 / ((n:ℝ) + 1)) = 1 / 2^n := by
  induction n with
  | zero => simpa using hf.2.2.1
  | succ n ih =>
    have h : 0 < (n : ℝ) + 1 := by positivity
    have e := hf.2.2.2.2 (1 / (n+1:ℝ)) ⟨by positivity, (div_le_one h).mpr (by simp)⟩
    rw [left_div _ _ h.ne', ih] at e
    rw [Nat.cast_succ, e, pow_succ]
    ring

lemma value {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (n : ℕ) :
    f (point n) = (13 + 1 / 2^n) / 32 := by
  have h : 0 < (n : ℝ) + 1 := by positivity
  have eq := branch_value hf (t := 1 / (n+1:ℝ))
    ⟨by positivity, (div_le_one h).mpr (by simp)⟩
  have aux : point n = (5 - 2 * (1 / ((n:ℝ)+1))) / (12 - 5 * (1 / ((n:ℝ)+1))) := by
    unfold point
    have p : 0 < 12 - 5 * (1 / ((n:ℝ)+1)) := by
      have u : 1 / ((n:ℝ)+1) ≤ 1 := (div_le_one h).mpr (by simp)
      linarith
    apply (div_eq_div_iff (by positivity) p.ne').mpr
    field_simp
    ring
  rw [aux, eq, reciprocal hf]

lemma separation (n : ℕ) (hn : 8 ≤ n) :
    (12 * (n:ℝ) + 7) * (12 * n + 19) < 2 ^ (n + 6) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : 8 ≤ (n:ℝ) := by exact_mod_cast hn
    rw [Nat.cast_succ, show n+1+6 = n+6+1 by omega, pow_succ]
    nlinarith [sq_nonneg ((n:ℝ) - 8)]


lemma difference (n : ℕ) :
    point n - point (n+1) = 1 / ((12 * (n:ℝ) + 7) * (12 * n + 19)) := by
  unfold point
  rw [Nat.cast_succ, show 12 * ((n:ℝ) + 1) + 7 = 12 * n + 19 by ring]
  have p : 0 < 12 * (n:ℝ) + 7 := by positivity
  have q : 0 < 12 * (n:ℝ) + 19 := by positivity
  field_simp
  ring

/-- All indices from 8 onward give decreasing displacement pairs inside the interval. -/
theorem counterexamples {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (n : ℕ) (hn : 8 ≤ n) :
    point (n+1) ∈ Ioo (5 / 12 : ℝ) (3 / 7) ∧ point n ∈ Ioo (5 / 12 : ℝ) (3 / 7) ∧
    point (n+1) < point n ∧
    f (point n) - point n < f (point (n+1)) - point (n+1) := by
  have pos : 0 < (12 * (n:ℝ) + 7) * (12 * n + 19) := by positivity
  have e : f (point n) - f (point (n+1)) = 1 / (2 : ℝ) ^ (n + 6) := by
    rw [value hf, value hf, pow_succ, pow_add]
    ring
  have small := one_div_lt_one_div_of_lt pos (separation n hn)
  rw [← difference, ← e] at small
  have hp : 0 < point n - point (n+1) := by rw [difference]; positivity
  exact ⟨point_in _ (by omega), point_in _ hn, sub_pos.mp hp, by linarith⟩

end Displacement
open Displacement

theorem OMA.disproof : ¬ (OMA.R_oeis_a048820_R1_H3_R1.H1) := by
  intro mono
  obtain ⟨f, hf⟩ := existence
  obtain ⟨hx, hy, hxy, rev⟩ := counterexamples hf 8 le_rfl
  exact (not_lt_of_ge rev.le) (mono f hf _ hx _ hy hxy)

theorem Displacement.child : ¬ OMA.R_oeis_a048820_R1_H3_R1_H1_R1.H1 := by
  intro mono
  exact OMA.disproof (fun f hf => mono f hf.2.2.1.le hf)

theorem Displacement.vacuous : OMA.R_oeis_a048820_R1_H3_R1_H1_R1.H2 := by
  intro f h hf
  exact (h.ne hf.2.2.1.symm).elim

end
