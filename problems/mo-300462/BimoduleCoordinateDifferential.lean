import EndpointBasisCoordinates

namespace MO300462

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000

private theorem coordinate_step (n : ℕ) (u v a b : Vertex) (q t : ResolutionGrid)
    (guard : Prop) [Decidable guard] (target : guard → Bidegree n)
    (ht : ∀ h, (target h).val = t) :
    endpointCoordinates K n (if h : guard then cornerAt K n (target h) u v else 0) a b q =
      if (guard ∧ q = t) ∧ hasEndpointPaths a b q ∧ (a = u ∧ b = v) then 1 else 0 := by
  by_cases hg : guard
  · rw [dif_pos hg, endpointCoordinates_corner, ht]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨hs, rfl, rfl, rfl⟩
      exact ⟨⟨hg, rfl⟩, hs, rfl, rfl⟩
    · rintro ⟨⟨_, rfl⟩, hs, rfl, rfl⟩
      exact ⟨hs, rfl, rfl, rfl⟩
  · rw [dif_neg hg, endpointCoordinates_zero, if_neg (fun h => hg h.1.1)]

private theorem left_sign_lookup (a b u v : Vertex) (q p : ResolutionGrid) :
    (if Even p.1.val then id else Neg.neg)
      (if (q.2.val < 4 ∧ gridLeftNext q = p) ∧ hasEndpointPaths a b q ∧
        (a = u ∧ b = v) then (1 : K) else 0) =
    (if q.1.val % 2 = 0 then id else Neg.neg)
      (if (q.2.val < 4 ∧ gridLeftNext q = p) ∧ hasEndpointPaths a b q ∧
        (a = u ∧ b = v) then (1 : K) else 0) := by
  by_cases h : (q.2.val < 4 ∧ gridLeftNext q = p) ∧ hasEndpointPaths a b q ∧ (a = u ∧ b = v)
  · have he : q.1 = p.1 :=
      (show (gridLeftNext q).1 = p.1 from congrArg Prod.fst h.1.2)
    simp only [if_pos h, he, Nat.even_iff]
  · by_cases hp : Even p.1.val <;> by_cases hq : q.1.val % 2 = 0 <;> simp [h, hp, hq]

set_option maxHeartbeats 1000000 in
private theorem coordinate_differential_basis (n : ℕ) (p : Bidegree (n + 1))
    (z : cornerPathIndex (n + 1) p) (a b : Vertex) (q : ResolutionGrid) :
    endpointCoordinates K n (totalDifferential K n (totalPathBasis K (n + 1) ⟨p, z⟩)) a b q =
      gridDifferential a b (endpointCoordinates K (n + 1)
        (totalPathBasis K (n + 1) ⟨p, z⟩) a b) q := by
  let r := if h : 0 < p.val.1.val then cornerAt K n (rightTarget n p h) z.val.1 z.val.2 else 0
  let l := if h : 0 < p.val.2.val then cornerAt K n (leftTarget n p h) z.val.1 z.val.2 else 0
  let χ : resolutionTerm K n →ₗ[Enveloping K] resolutionTerm K n := negateByScalar
  rw [totalDifferential_on_path, endpointCoordinates_add, gridDifferential_coordinate_formula]
  change endpointCoordinates K n r a b q +
    endpointCoordinates K n ((if Even p.val.1.val then id else χ.toFun) l) a b q = _
  have hr := coordinate_step K n z.val.1 z.val.2 a b q (gridRightPrevious p.val)
    (0 < p.val.1.val) (rightTarget n p) (rightTarget_val n p)
  have hl := coordinate_step K n z.val.1 z.val.2 a b q (gridLeftPrevious p.val)
    (0 < p.val.2.val) (leftTarget n p) (leftTarget_val n p)
  have hsign : endpointCoordinates K n ((if Even p.val.1.val then id else χ.toFun) l) a b q =
      (if Even p.val.1.val then id else Neg.neg) (endpointCoordinates K n l a b q) := by
    split
    · rfl
    · exact endpointCoordinates_negate K n l a b q
  rw [hsign, hr, hl]
  simp only [right_grid_shift_iff, left_grid_shift_iff]
  rw [left_sign_lookup, endpointCoordinates_basis, endpointCoordinates_basis]
  by_cases hs : hasEndpointPaths a b q <;>
    by_cases hParity : q.1.val % 2 = 0 <;>
    by_cases hr : q.1.val < 4 <;>
    by_cases hl : q.2.val < 4 <;>
    simp [gridMask, hs, hParity, hr, hl]

set_option maxHeartbeats 1000000 in
theorem endpointCoordinates_differential (n : ℕ) (x : resolutionTerm K (n + 1))
    (a b : Vertex) (q : ResolutionGrid) :
    endpointCoordinates K n (totalDifferential K n x) a b q =
      gridDifferential a b (endpointCoordinates K (n + 1) x a b) q := by
  let F := (endpointCoordinateLinear K n a b q).comp (totalDifferentialLinear K n)
  let G := (LinearMap.proj q).comp ((gridDifferentialLinear K a b).comp
    (LinearMap.pi (fun p => endpointCoordinateLinear K (n + 1) a b p)))
  have h : F = G := (totalPathBasis K (n + 1)).ext fun ⟨p, z⟩ => by
    change endpointCoordinateLinear K n a b q (totalDifferential K n
      (totalPathBasis K (n + 1) ⟨p, z⟩)) =
      gridDifferential a b (fun t => endpointCoordinateLinear K (n + 1) a b t
        (totalPathBasis K (n + 1) ⟨p, z⟩)) q
    simp only [endpointCoordinateLinear_apply]
    exact coordinate_differential_basis K n p z a b q
  have he := congrArg (fun f : resolutionTerm K (n + 1) →ₗ[K] K => f x) h
  change endpointCoordinateLinear K n a b q (totalDifferential K n x) =
    gridDifferential a b (fun t => endpointCoordinateLinear K (n + 1) a b t x) q at he
  simpa only [endpointCoordinateLinear_apply] using he

end MO300462
