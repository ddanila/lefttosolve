import OuterLevels

namespace Erdos99Local

open SimpleGraph
open scoped InnerProductSpace

/-- Among three successive directions, the last must reverse the first
if every transverse pair satisfies the rhombus bound. -/
theorem third_direction {s : ℝ} (hs : s ≠ 0) {u v w : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (uv : 0 < turn s u v) (vw : 0 < turn s v w)
    (small₁ : |⟪u,v⟫_ℝ| < 1 / 2) (small₂ : |⟪v,w⟫_ℝ| < 1 / 2)
    (small₃ : turn s u w ≠ 0 → |⟪u,w⟫_ℝ| < 1 / 2) : w = -u := by
  let L := Complex.orthonormalBasisOneI.repr
  have large := three_directions (L u) (L v) (L w)
    ((L.norm_map u).trans hu) ((L.norm_map v).trans hv) ((L.norm_map w).trans hw)
  rw [L.inner_map_map, L.inner_map_map, L.inner_map_map] at large
  have zero : turn s u w = 0 := by
    by_contra ne
    exact large.elim (not_le.mpr small₁)
      (fun h => h.elim (not_le.mpr (small₃ ne)) (not_le.mpr small₂))
  apply (turn_zero_unit hs hu hw zero).resolve_left
  intro eq
  rw [eq, turn_skew] at vw
  linarith

variable {V : Type*} {G : SimpleGraph V}

/-- Once the exterior vectors reverse every two steps, the exterior
closes in four steps and every exterior vertex is less than two away. -/
theorem outer_distance_lt_two [Fintype V] [DecidableRel G.Adj]
    (p : V → ℂ) (f : Equiv.Perm G.Dart) (outer : G.Dart → Prop)
    (link : ∀ d, (f d).fst = d.snd)
    (step : ∀ d, outer (f d) ↔ outer d)
    (cycle : ∀ d e, outer d → outer e → f.SameCycle d e)
    (unit : ∀ e : G.Dart, ‖dartVector p e‖ = 1)
    (reverse : ∀ d, outer d → dartVector p (f (f d)) = -dartVector p d)
    (small : ∀ d, outer d → |⟪dartVector p d,dartVector p (f d)⟫_ℝ| < 1 / 2)
    (a b : G.Dart) (ha : outer a) (hb : outer b) : dist (p a.fst) (p b.fst) < 2 := by
  have four (d : G.Dart) (hd : outer d) : p (f (f (f (f d)))).fst = p d.fst := by
    have h := reverse d hd
    have k := reverse (f d) ((step d).mpr hd)
    unfold dartVector at h k
    simp only [link] at h k ⊢
    linear_combination (norm := abel) h + k
  have reach (n : ℕ) : outer (f^[n] a) := by
    induction n with
    | zero => exact ha
    | succ i ih => rw [Function.iterate_succ_apply']; exact (step _).mpr ih
  have all (n : ℕ) : dist (p a.fst) (p (f^[n] a).fst) < 2 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => simp
      | 1 =>
        rw [_root_.dist_comm, dist_eq_norm]
        change ‖p (f a).fst - p a.fst‖ < 2
        rw [link]
        exact (unit a).trans_lt (by norm_num)
      | 2 =>
        rw [_root_.dist_comm, dist_eq_norm]
        change ‖p (f (f a)).fst - p a.fst‖ < 2
        have eq : p (f (f a)).fst - p a.fst = dartVector p a + dartVector p (f a) := by
          unfold dartVector; simp only [link]; abel
        rw [eq]
        have h := norm_add_sq_real (dartVector p a) (dartVector p (f a))
        rw [unit,unit] at h
        nlinarith [(abs_lt.mp (small a ha)).2]
      | 3 =>
        have h := unit (f (f (f a)))
        unfold dartVector at h
        rw [← link (f (f (f a))), four a ha] at h
        rw [dist_eq_norm]
        exact h.trans_lt (by norm_num)
      | k + 4 =>
        rw [Function.iterate_add_apply, show f^[k] (f^[4] a) = f^[4] (f^[k] a) by
          rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]]
        change dist (p a.fst) (p (f (f (f (f (f^[k] a))))).fst) < 2
        rw [four _ (reach k)]
        exact ih k (by omega)
  obtain ⟨n, hn⟩ := (cycle a b ha hb).exists_nat_pow_eq
  rw [← hn, Equiv.Perm.coe_pow]
  exact all n

#print axioms third_direction
#print axioms outer_distance_lt_two
end Erdos99Local
