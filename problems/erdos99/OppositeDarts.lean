import MixedBound

namespace Erdos99Local

open SimpleGraph
open scoped InnerProductSpace

variable {V : Type*} {G : SimpleGraph V}

def dartVector (p : V → ℂ) (d : G.Dart) : ℂ := p d.snd - p d.fst

/-- On a simple quadrilateral face the opposite dart is reversed and
the two successive directions make an angle between 60 and 120 degrees. -/
theorem quad_directions (p : V → ℂ)
    (unit : ∀ ⦃v w⦄, G.Adj v w ↔ dist (p v) (p w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (p v) (p w))
    (free : ¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) (d : G.Dart) :
    let f := faceSuccessor rotation
    f (f (f (f d))) = d →
    Function.Injective ![d.fst, (f d).fst, (f (f d)).fst, (f (f (f d))).fst] →
    dartVector p (f (f d)) = -dartVector p d ∧
    |⟪dartVector p d, dartVector p (f d)⟫_ℝ| < 1 / 2 := by
  intro f ret inj
  let a := d.fst
  let b := (f d).fst
  let c := (f (f d)).fst
  let e := (f (f (f d))).fst
  have ab : G.Adj a b := d.adj
  have bc : G.Adj b c := (f d).adj
  have ce : G.Adj c e := (f (f d)).adj
  have ea : G.Adj e a := by
    have h : G.Adj e (f (f (f (f d)))).fst := (f (f (f d))).adj
    rwa [ret] at h
  have ac : 1 < dist (p a) (p c) := by
    refine lt_of_le_of_ne (separated ?_) ?_
    · exact fun h => (by decide : (0 : Fin 4) ≠ 2) (inj (a₁ := 0) (a₂ := 2) h)
    · exact fun h => free ⟨a,b,c,ab,bc,(unit.mpr h.symm).symm⟩
  have be : 1 < dist (p b) (p e) := by
    refine lt_of_le_of_ne (separated ?_) ?_
    · exact fun h => (by decide : (1 : Fin 4) ≠ 3) (inj (a₁ := 1) (a₂ := 3) h)
    · exact fun h => free ⟨b,c,e,bc,ce,(unit.mpr h.symm).symm⟩
  let L := Complex.orthonormalBasisOneI.repr
  have para : p a + p c = p b + p e := by
    apply L.injective
    rw [map_add, map_add]
    apply unit_quadrilateral_parallelogram
    · exact L.injective.ne (dist_pos.mp (by linarith : 0 < dist (p a) (p c)))
    · exact L.injective.ne (dist_pos.mp (by linarith : 0 < dist (p b) (p e)))
    · rw [L.dist_map]; exact unit.mp ab
    · rw [L.dist_map]; exact unit.mp bc
    · rw [L.dist_map]; exact unit.mp ce
    · rw [L.dist_map]; exact unit.mp ea
  change p e - p c = -(p b - p a) ∧ |⟪p b - p a, p c - p b⟫_ℝ| < 1 / 2
  constructor
  · linear_combination (norm := abel) -para
  apply rhombus_direction_bound
  · rw [← dist_eq_norm, _root_.dist_comm]; exact unit.mp ab
  · rw [← dist_eq_norm, _root_.dist_comm]; exact unit.mp bc
  · rw [show p b - p a - (p c - p b) = p b - p e by linear_combination (norm := abel) -para,
      ← dist_eq_norm]
    exact be
  · rw [show p b - p a + (p c - p b) = p c - p a by abel,
      ← dist_eq_norm, _root_.dist_comm]
    exact ac

/-- Reverse across an edge, then advance two darts around the new face.
This is a permutation even before restricting to quadrilateral faces. -/
def trackStep (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) : Equiv.Perm G.Dart :=
  Dart.symm_involutive.toPerm.trans ((faceSuccessor rotation).trans (faceSuccessor rotation))

/-- The first return to the exterior exists by finiteness of the dart
permutation. Until then all crossed darts have the original vector. -/
theorem opposite_exterior_dart [Fintype V] [DecidableRel G.Adj]
    (p : V → ℂ) (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (outer : G.Dart → Prop)
    (step : ∀ d, outer (faceSuccessor rotation d) ↔ outer d)
    (reverse : ∀ d, ¬outer d →
      dartVector p (faceSuccessor rotation (faceSuccessor rotation d)) = -dartVector p d)
    (d : G.Dart) (start : outer d) :
    let T := trackStep rotation
    ∃ n : ℕ, outer (T^[n] d).symm ∧
      (∀ i < n, ¬outer (T^[i] d).symm) ∧
      (∀ i ≤ n, dartVector p (T^[i] d) = dartVector p d) ∧
      dartVector p (T^[n] d).symm = -dartVector p d := by
  classical
  intro T
  have exits : ∃ n : ℕ, outer (T^[n] d).symm := by
    let n := orderOf T - 1
    have len : n + 1 = orderOf T := Nat.sub_add_cancel (orderOf_pos T)
    have back : T (T^[n] d) = d := by
      rw [← Function.iterate_succ_apply' (⇑T) n d, Nat.succ_eq_add_one, len, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
      rfl
    refine ⟨n, (step _).mp ((step _).mp ?_)⟩
    change outer (T (T^[n] d))
    rwa [back]
  let n := Nat.find exits
  have first : ∀ i < n, ¬outer (T^[i] d).symm := fun _ h => Nat.find_min exits h
  have neg (e : G.Dart) : dartVector p e.symm = -dartVector p e := neg_sub _ _ |>.symm
  have along (i : ℕ) (hi : i ≤ n) : dartVector p (T^[i] d) = dartVector p d := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (reverse _ (first i hi)).trans (by rw [neg, neg_neg, ih (by omega)])
  exact ⟨n, Nat.find_spec exits, first, along, by rw [neg, along n le_rfl]⟩

#print axioms quad_directions
#print axioms opposite_exterior_dart
end Erdos99Local
