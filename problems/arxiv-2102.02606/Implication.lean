import Part1
import Part2
import Part3

/-!
Comparison to Lacoin and Yang (42). The published December 29 manuscript by
@PythonProgrammer77 supplies the proposed deterministic argument in §9.
R1 and its H1, H2 are by @dzako. H3 is by @bigdegenenergy.
The three local module names prevent three declarations named OMA.solution.
-/

open Filter MeasureTheory OMA.S_arxiv_2102_02606
open scoped ENNReal Topology

namespace MixingComparison

/-- Extending the product of bond weights gives the detailed balance identity for
a right jump and the matching left jump. Site numbers here are zero based. -/
theorem oneBond {N : ℕ} (p : Fin N → ℝ) (i : ℕ) (h : i+1 < N)
    (hu : ∀ j, p j < 1) :
    (∏ t ∈ Finset.range (i+1), siteRate p t / (1 - siteRate p (t+1))) *
        (1 - p ⟨i+1, h⟩) =
      (∏ t ∈ Finset.range i, siteRate p t / (1 - siteRate p (t+1))) *
        p ⟨i, by omega⟩ := by
  rw [Finset.prod_range_succ, mul_assoc]
  have hi : i < N := by omega
  have hn : 1 - p ⟨i+1,h⟩ ≠ 0 := (sub_pos.mpr (hu _)).ne'
  simp only [siteRate, dif_pos h, dif_pos hi, div_mul_cancel₀ _ hn]

/-- §3, Lemma 1. During an exchange run the two energy differences do not
each cost the height of the trap. The preceding hole costs at most K. -/
theorem descent {p u q z a b d K h : ℝ} (hp : p ≤ u + K)
    (hq : q ≤ a+d+K) (hab : a ≤ b) (hz : b-h-d ≤ z) :
    (p-u) + (q-z) ≤ h+2*d+2*K := by linarith

/-- Both graphical moves are order preserving, with possibly different offsets. -/
theorem arrows {left right left' right' : ℤ} (hl : left ≤ left') (hr : right ≤ right') :
    min left (right+1) ≤ min left' (right'+1) ∧
    max (left-1) right ≤ max (left'-1) right' :=
  ⟨min_le_min hl (by omega), max_le_max (by omega) hr⟩

/-- Both edges of the prerequisite grid increase the rank k+N−x−2m.
Natural subtraction is avoided since an automatic request may be negative. -/
theorem rankSteps (k N x m u v l s B L : ℤ) (hu : u ≤ B) (hv : v ≤ B)
    (hl : L ≤ l) (hs : L ≤ s) :
    k+N-x-2*m+(L-2*B) ≤ k+N-(x-l)-2*(m+u) ∧
    k+N-x-2*m+(L-2*B) ≤ k+N-(x+s)-2*(m-s+v) := by
  constructor <;> omega

/-- §6, Lemma 4. With L = 8B the cost of the path is at most twice
the sum of first-visit weights and the product kA. Here p is the number
of right-going prerequisite moves and X bounds the expensive indices. -/
theorem pathCost {B p k A X S c : ℝ} (hb : 1 ≤ B) (hk : 0 ≤ k) (ha : 0 < A)
    (hs : 0 ≤ S) (hx : X*A ≤ S)
    (hp : (8*B-B)*p ≤ k+B*(X+k/(8*B)+2*p)) (hc : c ≤ S+2*p*A) :
    c ≤ 2*(S+k*A) := by
  have hb' : 0 < B := by linarith
  have hdiv : B * (k / (8*B)) = k/8 := by field_simp
  have h : 5*p ≤ 2*k+X := by
    apply (mul_le_mul_iff_right₀ hb').mp
    nlinarith [mul_le_mul_of_nonneg_right hb hk]
  linarith [mul_le_mul_of_nonneg_right h ha.le, mul_nonneg hk ha.le]

/-- Combine the three independently recompiled proofs with the deterministic
aggregate implication, the sole mathematical premise left here. -/
theorem compare (upper : OMA.R_arxiv_2102_02606_R1.H4) :
    type_of% @OMA.S_arxiv_2102_02606.main :=
  OMA.R_arxiv_2102_02606_R1.main OMA.solutionH1 OMA.solutionH2 OMA.solutionH3 upper

#print axioms oneBond
#print axioms descent
#print axioms arrows
#print axioms rankSteps
#print axioms pathCost
#print axioms compare

end MixingComparison
