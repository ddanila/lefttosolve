import Mathlib

/-!
# Double-critical graph conjecture

Source: https://www.openproblemgarden.org/op/double_critical_graph_conjecture
Credit: @LAPRAI

*Reference:* P. Erdős, Problem 2, in: Theory of Graphs (Proc. Colloq., Tihany, 1966), Academic
Press, 1968, p. 361.

A connected simple graph `G` is *double-critical* if removing any pair of adjacent vertices lowers
the chromatic number by two. Conjecture: `Kₙ` is the only `n`-chromatic double-critical graph.

## Encoding

* Graphs are finite Mathlib `SimpleGraph`s; chromatic numbers are Mathlib's
  `SimpleGraph.chromaticNumber` (in `ℕ∞`, finite here).
* Removing the adjacent vertices `u, v` is the induced subgraph on the complement of `{u, v}`.
* *`Kₙ` is the only `n`-chromatic double-critical graph*: every double-critical graph is complete
  (`G = ⊤`). A complete graph on `n` vertices is `n`-chromatic, so for every `n` the only
  `n`-chromatic double-critical graph is then `Kₙ`, and conversely.
-/

namespace OMA.S_opg_double_critical_graph_conjecture

/-- `G` is double-critical: connected, and deleting the two ends of any edge lowers the chromatic
number by exactly two. -/
def IsDoubleCritical {V : Type} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ u v, G.Adj u v →
    (G.induce ({u, v} : Set V)ᶜ).chromaticNumber + 2 = G.chromaticNumber

end OMA.S_opg_double_critical_graph_conjecture

-- Adapted from Obinna Okechukwu, DoubleCritical/Basic.lean, Apache 2.0.
-- Source: https://github.com/obinnaokechukwu/math-results/blob/25bef282fb194241d77b24c1fa26aa758fcf7e1e/results/double-critical-conjecture/DoubleCritical/Basic.lean#L12-L67
-- Retain the source definitions and finite color conversion, omitting unused material.
namespace DoubleCritical

universe u v
variable {V : Type u} {W : Type v}

/-- Finite natural-valued chromatic number, agreeing with Mathlib's ENat value. -/
noncomputable def chi (G : SimpleGraph V) : ℕ := G.chromaticNumber.toNat

/-- Delete vertices, not merely the edges incident with them. -/
def deleteVertices (G : SimpleGraph V) (X : Set V) : SimpleGraph (Xᶜ : Set V) :=
  G.induce Xᶜ

/-- Chromatic loss on deleting a set. -/
noncomputable def loss (G : SimpleGraph V) (X : Set V) : ℕ :=
  chi G - chi (deleteVertices G X)

/-- A nonempty finite graph is vertex-critical when deleting any vertex saves one color. -/
def VertexCritical (G : SimpleGraph V) : Prop :=
  Nonempty V ∧ ∀ x : V, chi (deleteVertices G {x}) + 1 = chi G

/-- The standard connected double-critical condition: deleting both endpoints
of every edge saves exactly two colors. Connectedness includes nonemptiness. -/
def IsDoubleCritical (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ x y : V, G.Adj x y →
    chi (deleteVertices G {x, y}) + 2 = chi G

/-- The exact explicit threshold from Theorem 1.1. -/
def kStar : ℕ := 10 * 2 ^ 100 * 3 ^ 95 + 1

/-- Counterexample at a prescribed chromatic number. All finite vertex sets
are represented up to relabeling by Fin n. -/
def CounterexampleAt (k : ℕ) : Prop :=
  ∃ n : ℕ, ∃ G : SimpleGraph (Fin n),
    IsDoubleCritical G ∧ G ≠ ⊤ ∧ chi G = k

/-- The exact headline quantifiers, recorded as a target predicate only. -/
def MainCounterexampleClaim : Prop :=
  (∀ k : ℕ, kStar ≤ k → CounterexampleAt k) ∧
  (∃ n : ℕ, ∃ G : SimpleGraph (Fin n),
    IsDoubleCritical G ∧ G ≠ ⊤ ∧ chi G = kStar ∧
      ∀ x : Fin n, ¬ G.IsUniversal x) ∧
  (∃ n : ℕ, ∃ G : SimpleGraph (Fin n),
    IsDoubleCritical G ∧ G ≠ ⊤ ∧ chi G = kStar + 1 ∧
      ∃! x : Fin n, G.IsUniversal x)

/-- Finite graphs have a proper coloring at their chromatic number. -/
theorem colorable_chi (G : SimpleGraph V) [Finite V] : G.Colorable (chi G) :=
  G.colorable_chromaticNumber_of_fintype

theorem chromaticNumber_ne_top (G : SimpleGraph V) [Finite V] :
    G.chromaticNumber ≠ ⊤ := by
  exact SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨chi G, colorable_chi G⟩

theorem natCast_chi (G : SimpleGraph V) [Finite V] :
    (chi G : ℕ∞) = G.chromaticNumber :=
  ENat.natCast_toNat (chromaticNumber_ne_top G)


end DoubleCritical

namespace OkechukwuCheck
open OMA.S_opg_double_critical_graph_conjecture

/-- Finite graphs permit both directions of the change of codomain. -/
theorem same {V : Type} [Fintype V] (G : SimpleGraph V) :
    DoubleCritical.IsDoubleCritical G ↔ OMA.S_opg_double_critical_graph_conjecture.IsDoubleCritical G := by
  unfold DoubleCritical.IsDoubleCritical OMA.S_opg_double_critical_graph_conjecture.IsDoubleCritical
  apply and_congr_right
  intro _
  apply forall_congr'
  intro u
  apply forall_congr'
  intro v
  apply forall_congr'
  intro _
  rw [← DoubleCritical.natCast_chi G, ← DoubleCritical.natCast_chi (G.induce _)]
  unfold DoubleCritical.deleteVertices
  norm_cast

def Claim : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsDoubleCritical G → G = ⊤

theorem fromStatement (h : DoubleCritical.MainCounterexampleClaim) : ¬ Claim := by
  intro complete
  obtain ⟨n,G,hg,ne,_⟩ := h.1 DoubleCritical.kStar le_rfl
  exact ne (complete (Fin n) G ((same G).mp hg))

-- R2, H2 of the site reduction by @bigdegenenergy.
def FourOrMore : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsDoubleCritical G → 4 ≤ G.chromaticNumber → G = ⊤

theorem refutesFourOrMore (h : DoubleCritical.MainCounterexampleClaim) : ¬ FourOrMore := by
  intro complete
  obtain ⟨n, G, hg, ne, hk⟩ := h.1 DoubleCritical.kStar le_rfl
  apply ne
  apply complete (Fin n) G ((same G).mp hg)
  rw [← DoubleCritical.natCast_chi G, hk]
  norm_cast

end OkechukwuCheck
#print axioms OkechukwuCheck.same
#print axioms OkechukwuCheck.fromStatement
#print axioms OkechukwuCheck.refutesFourOrMore
