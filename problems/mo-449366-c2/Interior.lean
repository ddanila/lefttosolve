import Scaling
import Cells
open MeasureTheory Set Real Filter
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace Mixed
open Tilt Plane ExactMidpoint OMA.S_mo_449366_c2

/-!
Counterexamples away from the boundary of the interpolation parameters.
The same input handles arbitrary finite collections of coordinate rules.
The coordinates need not be continuous, measurable or injective.
-/

variable {m : ℕ} {x : ℝ}

def Failure (f : E → ℝ) (m : ℕ) (A : Finset (ℝ → ℝ)) (q p r : ℝ) : Prop :=
  ∀ j, 0 < j → j < m → Strong f j m q p r ∧ ∀ a ∈ A, ¬ Fits f j m q p r a

/-- An uncountable set of exponents defeating every listed profile at
every intermediate order. It works for all ordered triples from the set. -/
theorem uncountable (hx : 1 ≤ x) (hm : 1 < m) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    ∀ A : Finset (ℝ → ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ S ⊆ Ioo x (x+ε), ¬ S.Countable ∧
        ∀ q ∈ S, ∀ p ∈ S, ∀ r ∈ S, q < p → r < p → Failure f m A q p r := by
  classical
  obtain ⟨f,δ,hf,hs,hd,h⟩ := neighborhood hx hm
  refine ⟨f,hf,hs,?_⟩
  intro A ε he
  let I := Ioo x (x + min ε δ)
  let inv : ℝ → ℝ := fun u => 1/u
  have hi : ¬ I.Countable := large_interval (lt_add_of_pos_right _ (lt_min he hd))
  obtain ⟨S,hS,hs',close⟩ := thin (insert inv A) hd hi
  have hh (t) (ht : t ∈ S) : 0 < t ∧ |t-x| < δ := by
    obtain ⟨h1,h2⟩ := hS ht
    rw [abs_of_pos (sub_pos.mpr h1)]
    exact ⟨by linarith, by linarith [min_le_right ε δ]⟩
  refine ⟨S,hS.trans (Ioo_subset_Ioo_right (by gcongr; exact min_le_left _ _)),hs',?_⟩
  intro q hq p hp r hr hqp hrp j hj hjm
  have G (a : ℝ → ℝ) (ha : a ∈ insert inv A) :=
    h q p r _ _ (hh q hq).2 (hh p hp).2 (hh r hr).2
      (close a ha q hq p hp) (close a ha p hp r hr) j hj hjm
  exact ⟨mixed hf hs hj hjm (hh q hq).1 (hh r hr).1 hqp hrp (G inv (Finset.mem_insert_self _ _)),
    fun a ha => reject a (G a (Finset.mem_insert_of_mem ha))⟩

/-- No equal exponents or endpoint parameters are needed. The input
depends only on x and m, and the exponents may be arbitrarily close to x. -/
theorem interior (hx : 1 ≤ x) (hm : 1 < m) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    ∀ A : Finset (ℝ → ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ q p r, x < q ∧ q < r ∧ r < p ∧ p < x+ε ∧ Failure f m A q p r := by
  obtain ⟨f,hf,hs,h⟩ := uncountable hx hm
  refine ⟨f,hf,hs,?_⟩
  intro A ε he
  obtain ⟨S,hi,hu,hh⟩ := h A ε he
  obtain ⟨q,hq,r,hr,p,hp,hqr,hrp⟩ := triple hu
  exact ⟨q,p,r,(hi hq).1,hqr,hrp,(hi hp).2,
    hh q hq p hp r hr (hqr.trans hrp) hrp⟩

end Mixed
