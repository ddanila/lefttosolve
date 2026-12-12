import OuterSupport

namespace Erdos99Local

open SimpleGraph
open scoped InnerProductSpace

/-- A failure of the strict bound produces a single exterior cycle
of supporting edges. Each such edge begins a nonempty strip of
quadrilaterals terminating at an oppositely directed exterior edge. -/
theorem tracks_of_mixed_equality {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (diameter : SimpleGraph V) [DecidableRel diameter.Adj]
    (p : V → ℂ) (conn : G.Connected) (size : 4 ≤ Fintype.card V)
    (free : ¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (unit : ∀ ⦃v w⦄, G.Adj v w ↔ dist (p v) (p w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (p v) (p w))
    (matching : ∀ ⦃x y z⦄, diameter.Adj x y → diameter.Adj x z → y = z)
    (maximal : ∀ ⦃v w⦄, diameter.Adj v w → ∀ u, dist (p u) (p w) ≤ dist (p v) (p w))
    (bad : 2 * Fintype.card V ≤ G.edgeFinset.card + diameter.edgeFinset.card + 2) :
    ∃ (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) (outer : G.Dart → Prop),
      let f := faceSuccessor rotation
      let T := trackStep rotation
      (∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y) ∧
      (∀ d, outer (f d) ↔ outer d) ∧
      (∀ d e, outer d → outer e → f.SameCycle d e) ∧
      (∀ d e, outer d → outer e → d.fst = e.fst → d = e) ∧
      (∀ d : diameter.Dart, ∃ e, outer e ∧ e.fst = d.fst) ∧
      (∀ d, outer d → ∃ w, diameter.Adj d.fst w) ∧
      (∀ w : ℂ → ℝ, (∀ z, w (-z) = -w z) →
        ∃ P : V → ℝ, ∀ d : G.Dart, P d.fst - P d.snd = w (dartVector p d)) ∧
      (∀ d, ¬outer d → f (f (f (f d))) = d ∧
        dartVector p (f (f d)) = -dartVector p d ∧
        |⟪dartVector p d, dartVector p (f d)⟫_ℝ| < 1 / 2) ∧
      ∀ d, outer d →
        let N := Complex.I * dartVector p d
        ((∀ v, 0 ≤ ⟪p v - p d.fst, N⟫_ℝ) ∨ (∀ v, ⟪p v - p d.fst, N⟫_ℝ ≤ 0)) ∧
        (∀ w, ⟪p w - p d.fst, N⟫_ℝ = 0 → w = d.fst ∨ w = d.snd) ∧
        ∃ n : ℕ, 0 < n ∧ outer (T^[n] d).symm ∧
          (∀ i < n, ¬outer (T^[i] d).symm) ∧
          (∀ i ≤ n, dartVector p (T^[i] d) = dartVector p d) ∧
          dartVector p (T^[n] d).symm = -dartVector p d := by
  have length : ∀ ⦃v w⦄, G.Adj v w → dist (p v) (p w) = 1 := fun _ _ h => unit.mp h
  obtain ⟨le, sharp⟩ := contact_diameter_bound G diameter p conn size free length separated
    matching maximal
  obtain ⟨rotation, region, outside, orbit, _, _, _, _, top, covers, same, step, _, ends,
    unique, integrate, quad⟩ := sharp (le_antisymm le bad)
  let outer (d : G.Dart) := region d = outside
  let f := faceSuccessor rotation
  have stable (d : G.Dart) : outer (f d) ↔ outer d := by unfold outer; rw [step]
  have cycle (d e : G.Dart) (hd : outer d) (he : outer e) : f.SameCycle d e :=
    (same d e).mp (hd.trans he.symm)
  have expose (d : G.Dart) (hd : outer d) : ∃ u : ℂ, ∀ w, w ≠ d.fst →
      ⟪p w - p d.fst, u⟫_ℝ < 0 := by
    obtain ⟨v,hv⟩ := ends d hd
    refine ⟨p d.fst - p v, fun w hw => diameter_exposes ?_ (maximal hv w)⟩
    intro eq
    have h := separated hw
    norm_num [eq] at h
  have directions (d : G.Dart) (hd : ¬outer d) :=
    quad_directions p unit separated free rotation d (quad d hd).1 (quad d hd).2
  refine ⟨rotation, outer, orbit, stable, cycle, unique, covers, ends, ?_,
    fun d hd => ⟨(quad d hd).1, directions d hd⟩, ?_⟩
  · intro w odd
    apply integrate (fun d => w (dartVector p d))
    · intro d
      rw [show dartVector p d.symm = -dartVector p d from (neg_sub _ _).symm, odd]
    · intro d hd
      rw [(directions d hd).1, odd]
  intro d hd
  have side := exterior_support p length separated rotation outer stable cycle unique expose d hd
  refine ⟨exterior_support_all p outer top d (length d.adj) side, ?_, ?_⟩
  · intro w hw
    apply exposed_chord_vertex p length separated d _ w
    · rw [transverse_eq_inner _ _ _ (length d.adj)]
      exact hw
    · intro a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · exact expose d hd
      · exact expose (f d) ((stable d).mpr hd)
  · obtain ⟨n, exit, first, along, neg⟩ := opposite_exterior_dart p rotation outer stable
      (fun e he => (directions e he).1) d hd
    refine ⟨n, ?_, exit, first, along, neg⟩
    by_contra! h
    obtain rfl : n = 0 := by omega
    change outer d.symm at exit
    have h₁ : f d = d.symm := unique _ _ ((stable d).mpr hd) exit rfl
    have h₂ : f d.symm = d := unique _ _ ((stable d.symm).mpr exit) hd rfl
    have inj := faceSuccessor_four_distinct_vertices conn size rotation orbit
      d d.symm d d.symm h₁ h₂ h₁ h₂
    exact (by decide : (0 : Fin 4) ≠ 2) (inj (a₁ := 0) (a₂ := 2) rfl)

#print axioms tracks_of_mixed_equality
end Erdos99Local
