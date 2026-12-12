import OuterRhombus

namespace Erdos99Local

open SimpleGraph
open scoped InnerProductSpace

theorem strict_mixed_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (diameter : SimpleGraph V) [DecidableRel diameter.Adj]
    (p : V → ℂ) (conn : G.Connected) (size : 4 ≤ Fintype.card V)
    (free : ¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (unit : ∀ ⦃v w⦄, G.Adj v w ↔ dist (p v) (p w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (p v) (p w))
    (matching : ∀ ⦃x y z⦄, diameter.Adj x y → diameter.Adj x z → y = z)
    (maximal : ∀ ⦃v w⦄, diameter.Adj v w → ∀ u, dist (p u) (p w) ≤ dist (p v) (p w))
    (far : diameter.Dart) (large : 2 ≤ dist (p far.fst) (p far.snd)) :
    G.edgeFinset.card + diameter.edgeFinset.card + 2 < 2 * Fintype.card V := by
  by_contra! bad
  obtain ⟨rotation, outer, orbit, step, cycle, unique, covers, _, integrate, quad, tracks⟩ :=
    tracks_of_mixed_equality G diameter p conn size free unit separated matching maximal bad
  let f := faceSuccessor rotation
  let T := trackStep rotation
  obtain ⟨first,hfirst,fst⟩ := covers far
  obtain ⟨last,hlast,snd⟩ := covers far.symm
  have next (d : G.Dart) (hd : outer d) : outer (f d) := (step d).mpr hd
  have noBack (d : G.Dart) (hd : outer d) : (f d).snd ≠ d.fst := by
    intro back
    have eq : f (f d) = d := unique _ _ (next _ (next _ hd)) hd back
    have inj := faceSuccessor_four_distinct_vertices conn size rotation orbit
      d (f d) d (f d) rfl eq rfl eq
    exact (by decide : (0 : Fin 4) ≠ 2) (inj (a₁ := 0) (a₂ := 2) rfl)
  have length (e : G.Dart) : ‖dartVector p e‖ = 1 := by
    rw [dartVector, ← dist_eq_norm]
    exact unit.mp e.adj.symm
  obtain ⟨s,hs,support⟩ := orient_exterior p f outer (faceSuccessor_fst rotation)
    step cycle noBack (fun d hd => ⟨(tracks d hd).1, (tracks d hd).2.1⟩) first hfirst
  have pair (a d : G.Dart) (ha : outer a) (hd : outer d)
      (nz : turn s (dartVector p a) (dartVector p d) ≠ 0) :
      |⟪dartVector p a,dartVector p d⟫_ℝ| < 1 / 2 := by
    obtain ⟨m,_,hb,_,_,opp⟩ := (tracks a ha).2.2
    obtain ⟨n,_,he,inside,along,rev⟩ := (tracks d hd).2.2
    obtain ⟨P, level⟩ := integrate (directionWeight (dartVector p a))
      (directionWeight_neg _)
    have diff := opposite_levels p f outer (faceSuccessor_fst rotation) step cycle noBack
      s hs support length a (T^[m] a).symm ha hb opp P level d (T^[n] d).symm hd he rev nz
    rw [real_inner_comm]
    exact strip_level_change p rotation outer _ P level (fun e h => (quad e h).2.2)
      d n inside along diff
  have small (d : G.Dart) (hd : outer d) :
      |⟪dartVector p d,dartVector p (f d)⟫_ℝ| < 1 / 2 :=
    pair d (f d) hd (next d hd) (support d hd).2.2.ne'
  have reverse (d : G.Dart) (hd : outer d) : dartVector p (f (f d)) = -dartVector p d :=
    third_direction hs (length d) (length (f d)) (length (f (f d))) (support d hd).2.2
      (support _ (next d hd)).2.2 (small d hd) (small _ (next d hd))
      (pair _ _ hd (next _ (next _ hd)))
  have short := outer_distance_lt_two p f outer (faceSuccessor_fst rotation) step cycle
    length reverse small first last hfirst hlast
  rw [fst, snd] at short
  exact (not_lt_of_ge large) short

#print axioms strict_mixed_bound
end Erdos99Local
