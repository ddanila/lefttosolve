import EqualityTracks

namespace Erdos99Local

open SimpleGraph
open scoped InnerProductSpace

/-- Count a direction with signs, ignoring all other directions. -/
noncomputable def directionWeight (u z : ℂ) : ℝ := by
  classical
  exact (if z = u then (1 : ℝ) else 0) - (if z = -u then (1 : ℝ) else 0)

theorem directionWeight_neg (u z : ℂ) : directionWeight u (-z) = -directionWeight u z := by
  classical
  simp only [directionWeight, neg_eq_iff_eq_neg, neg_neg, neg_sub]

theorem directionWeight_self {u : ℂ} (hu : u ≠ 0) : directionWeight u u = 1 := by
  have ne : u ≠ -u := fun h => hu (by linear_combination h / 2)
  simp [directionWeight, ne]

variable {V : Type*} {G : SimpleGraph V}

/-- A strip joining distinct levels must cross a tile carrying the
chosen direction. Its two unit directions then satisfy the angle bound. -/
theorem strip_level_change (p : V → ℂ) (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (outer : G.Dart → Prop) (u : ℂ) (P : V → ℝ)
    (level : ∀ e : G.Dart, P e.fst - P e.snd = directionWeight u (dartVector p e))
    (angle : ∀ e, ¬outer e →
      |⟪dartVector p e, dartVector p (faceSuccessor rotation e)⟫_ℝ| < 1 / 2)
    (d : G.Dart) (n : ℕ) :
    let T := trackStep rotation
    (∀ i < n, ¬outer (T^[i] d).symm) →
    (∀ i ≤ n, dartVector p (T^[i] d) = dartVector p d) →
    P d.fst ≠ P (T^[n] d).fst →
    |⟪dartVector p d, u⟫_ℝ| < 1 / 2 := by
  intro T inside along changeLevel
  by_contra! wide
  have constant (i : ℕ) (hi : i ≤ n) : P d.fst = P (T^[i] d).fst := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      apply (ih (by omega)).trans
      let e := T^[i] d
      let a := faceSuccessor rotation e.symm
      have h : |⟪dartVector p e.symm, dartVector p a⟫_ℝ| < 1 / 2 := angle _ (inside i hi)
      have neg : dartVector p e.symm = -dartVector p d :=
        (show dartVector p e.symm = -dartVector p e from (neg_sub _ _).symm).trans
          (congrArg Neg.neg (along i (by omega)))
      rw [neg, inner_neg_left, abs_neg] at h
      have ne : dartVector p a ≠ u := fun eq => (not_lt_of_ge wide) (eq ▸ h)
      have ne' : dartVector p a ≠ -u := by
        intro eq
        rw [eq, inner_neg_right, abs_neg] at h
        exact (not_lt_of_ge wide) h
      have zero := level a
      simp only [directionWeight, if_neg ne, if_neg ne', sub_zero] at zero
      exact sub_eq_zero.mp zero
  exact changeLevel (constant n le_rfl)

#print axioms strip_level_change
end Erdos99Local
