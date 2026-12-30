import Proofs.R1_H1
import Proofs.R1_H2_R1_H1
import Proofs.R1_H2_R1_H2_R1_H1
import Proofs.R1_H2_R2_H1
import OMAReductions.R_Erdos322_erdos_322_R1_H2_R3
import Proofs.R2_H1
import Proofs.R2_H2_R1_H1
import Proofs.R3_H1_R1_H2
import Proofs.R3_H2

/-!
Comparison with the published bounds on ordered power-sum representations.
The two inputs are explicit premises. No proof of a new conjecture is claimed.
The replay script pins nine reductions and eight supporting proofs.
-/

namespace PowerSumCheck

open Erdos322 OMA

def claim : Prop := ∀ k : ℕ, 3 ≤ k → ∃ c > (0 : ℝ),
  {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Infinite

def noPeaks (k : ℕ) : Prop := ∀ c > (0 : ℝ),
  {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Finite

/-- Kuosa, corollary on page 1. -/
def kuosa : Prop := ∀ k : ℕ, 4 ≤ k → (k + 1).Prime → noPeaks k

theorem quartic (h : noPeaks 4) : ¬ claim := by
  intro hc
  obtain ⟨c, hc, hi⟩ := hc 4 (by decide)
  exact hi (h c hc)

/-- Direct comparison for the power moments, without any merged reduction.
There are only finitely many indices where the d-th power exceeds n. Bound
their d-th powers, so every term in every sufficiently long sum is ≤ X. -/
theorem momentBound {k : ℕ} (h : noPeaks k) (d : ℕ) (hd : 0 < d) :
    ∃ B : ℕ, ∀ X : ℕ, B < X →
      (∑ n ∈ Finset.range X, representationCount k n ^ d) ≤ X ^ 2 := by
  let f : ℕ → ℕ := fun n => representationCount k n ^ d
  have hf : {n : ℕ | n < f n}.Finite := by
    refine (h (d : ℝ)⁻¹ (by positivity)).subset ?_
    intro n hn
    change n < representationCount k n ^ d at hn
    change (n : ℝ) ^ ((d : ℝ)⁻¹) < (representationCount k n : ℝ)
    have hcast : (n : ℝ) < (representationCount k n : ℝ) ^ d := by exact_mod_cast hn
    have hg := Real.rpow_lt_rpow (by positivity) hcast (show (0 : ℝ) < (d : ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast (by positivity) hd.ne'] at hg
  obtain ⟨B, hB⟩ := (hf.image f).bddAbove
  refine ⟨B, ?_⟩
  intro X hx
  calc
    _ ≤ ∑ _n ∈ Finset.range X, X := by
      refine Finset.sum_le_sum ?_
      intro n hn
      change f n ≤ X
      by_cases hh : n < f n
      · exact le_trans (hB (Set.mem_image_of_mem f hh)) hx.le
      · exact (le_of_not_gt hh).trans (Finset.mem_range.mp hn).le
    _ = X ^ 2 := by simp [sq]

theorem moments (h : noPeaks 4) : ¬ R_Erdos322_erdos_322_R2_H2_R1.H2 := by
  intro hm
  obtain ⟨d, hd, hx⟩ := hm 4 (by decide)
  obtain ⟨B, hB⟩ := momentBound h d hd
  obtain ⟨X, hX, hbig⟩ := hx B
  exact hbig.not_ge (hB X hX)

/-- Eight hypotheses each imply the original universal statement via
the eight merged siblings. Use the approved negation as the sole input. -/
theorem eight (neg : ¬ claim) :
    (¬ R_Erdos322_erdos_322_R1.H2) ∧
    (¬ R_Erdos322_erdos_322_R1_H2_R1.H2) ∧
    (¬ R_Erdos322_erdos_322_R1_H2_R1_H2_R1.H2) ∧
    (¬ R_Erdos322_erdos_322_R1_H2_R2.H2) ∧
    (¬ R_Erdos322_erdos_322_R2.H2) ∧
    (¬ R_Erdos322_erdos_322_R2_H2_R1.H2) ∧
    (¬ R_Erdos322_erdos_322_R3.H1) ∧
    (¬ R_Erdos322_erdos_322_R3_H1_R1.H1) := by
  have a : ¬ R_Erdos322_erdos_322_R1.H2 :=
    fun h => neg (R_Erdos322_erdos_322_R1.main Bridge.R1_H1 h)
  have b : ¬ R_Erdos322_erdos_322_R1_H2_R1.H2 :=
    fun h => a (R_Erdos322_erdos_322_R1_H2_R1.main Bridge.R1_H2_R1_H1 h)
  have c : ¬ R_Erdos322_erdos_322_R2.H2 :=
    fun h => neg (R_Erdos322_erdos_322_R2.main Bridge.R2_H1 h)
  have e : ¬ R_Erdos322_erdos_322_R3.H1 :=
    fun h => neg (R_Erdos322_erdos_322_R3.main h Bridge.R3_H2)
  exact ⟨a, b,
    fun h => b (R_Erdos322_erdos_322_R1_H2_R1_H2_R1.main Bridge.R1_H2_R1_H2_R1_H1 h),
    fun h => a (R_Erdos322_erdos_322_R1_H2_R2.main Bridge.R1_H2_R2_H1 h),
    c, fun h => c (R_Erdos322_erdos_322_R2_H2_R1.main Bridge.R2_H2_R1_H1 h),
    e, fun h => e (R_Erdos322_erdos_322_R3_H1_R1.main h Bridge.R3_H1_R1_H2)⟩

/-- The extra three-way split needs separate witnesses. The negation of
the universal statement by itself would be insufficient. -/
theorem restricted (bounds : kuosa) :
    (¬ R_Erdos322_erdos_322_R1_H2_R3.H1) ∧
    (¬ R_Erdos322_erdos_322_R1_H2_R3.H2) ∧
    (¬ R_Erdos322_erdos_322_R1_H2_R3.H3) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨c, hc, hi⟩
    exact hi ((bounds 4 (by decide) (by decide) c hc).subset (fun _ hx => hx.2))
  · rintro ⟨c, hc, hi⟩
    exact hi ((bounds 6 (by decide) (by decide) c hc).subset (fun _ hx => hx.2))
  · intro h
    obtain ⟨c, hc, hi⟩ := h 10 (by decide) (by decide) (by decide)
    exact hi (bounds 10 (by decide) (by decide) c hc)

end PowerSumCheck

#print axioms PowerSumCheck.quartic
#print axioms PowerSumCheck.momentBound
#print axioms PowerSumCheck.moments
#print axioms PowerSumCheck.eight
#print axioms PowerSumCheck.restricted
