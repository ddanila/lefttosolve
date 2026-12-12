import BoundaryCurrent
import ContactCrossing

namespace Erdos99Local

open Crossing Relation

/-- Nonpositive transfer between two different directed boundary edges.
The cyclic order of the four terminals is x,y,s,d. The edges x→y
and s→d may also touch at either end. -/
theorem planar_current_sign {V : Type*} [Fintype V] (p : V → ℂ) (w : V → V → ℝ)
    (sep : ∀ a b, a ≠ b → 1 ≤ dist (p a) (p b))
    (unit : ∀ a b, 0 < w a b → dist (p a) (p b) = 1)
    (hw : ∀ i j, 0 ≤ w i j)
    (conn : ∀ i j, ReflTransGen (fun a b => 0 < w a b) i j)
    (h : V → ℝ) (s d x y : V)
    (source : ∀ i, i ≠ s → ∑ j, w i j * (h i - h j) ≤ 0)
    (sink : ∀ i, i ≠ d → 0 ≤ ∑ j, w i j * (h i - h j))
    (terminal : ∀ z ∈ ({x,y,s,d} : Set V), ∃ t, ∀ i, dist (p i) (p t) ≤ dist (p z) (p t))
    (order : x ≠ d → y ≠ s →
      leftOf (p x) (p y) (p d) ∧ leftOf (p y) (p s) (p x) ∧
      leftOf (p s) (p d) (p y) ∧ leftOf (p d) (p x) (p s)) :
    h x - h y ≤ 0 := by
  apply boundary_current_sign w hw conn h s d x y source sink
  intro U W first second
  by_cases touch : x = d
  · exact fun dis => Set.disjoint_left.mp dis first.1 (touch.symm ▸ second.last)
  by_cases other : y = s
  · exact fun dis => Set.disjoint_left.mp dis first.last (other ▸ second.1)
  obtain ⟨ox,oy,os,od⟩ := order touch other
  refine intersect p w sep unit ?_ ox oy os od U W first second
  intro z hz
  obtain ⟨t,ht⟩ := terminal z hz
  exact diameter_exposed p sep z t ht

#print axioms planar_current_sign
end Erdos99Local
