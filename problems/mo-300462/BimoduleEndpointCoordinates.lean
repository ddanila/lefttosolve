import BimoduleTotalAction
import EndpointContraction

namespace MO300462

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000

/-- Coordinate indexed by its bidegree and its two path endpoints. It vanishes when
the bidegree is in the wrong total degree or one of the paths is forbidden. -/
noncomputable def endpointCoordinates (n : ℕ) (x : resolutionTerm K n)
    (a b : Vertex) (p : ResolutionGrid) : K :=
  if hp : p.1.val + p.2.val = n then
    if h : hasEndpointPaths a b p then
      (totalPathBasis K n).repr x ⟨⟨p, hp⟩, ⟨(a, b), h⟩⟩
    else 0
  else 0

@[simp]
theorem endpointCoordinates_zero (n : ℕ) (a b : Vertex) (p : ResolutionGrid) :
    endpointCoordinates K n 0 a b p = 0 := by
  unfold endpointCoordinates
  split_ifs <;> simp

set_option maxHeartbeats 800000 in
theorem endpointCoordinates_add (n : ℕ) (x y : resolutionTerm K n)
    (a b : Vertex) (p : ResolutionGrid) :
    endpointCoordinates K n (x + y) a b p =
      endpointCoordinates K n x a b p + endpointCoordinates K n y a b p := by
  unfold endpointCoordinates
  split_ifs <;> simp

theorem endpointCoordinates_ext (n : ℕ) (x y : resolutionTerm K n)
    (h : ∀ a b p, endpointCoordinates K n x a b p = endpointCoordinates K n y a b p) :
    x = y := by
  apply (totalPathBasis K n).repr.injective
  ext z
  rcases z with ⟨⟨p, hp⟩, ⟨⟨a, b⟩, hab⟩⟩
  simpa only [endpointCoordinates, dif_pos hp, dif_pos (show hasEndpointPaths a b p from hab)]
    using h a b p

theorem endpointCoordinates_corner (n : ℕ) (p : Bidegree n) (a b c d : Vertex)
    (q : ResolutionGrid) :
    endpointCoordinates K n (cornerAt K n p a b) c d q =
      if hasEndpointPaths a b p.val ∧ (q = p.val ∧ c = a ∧ d = b) then 1 else 0 := by
  classical
  by_cases hm : q = p.val ∧ c = a ∧ d = b
  · obtain ⟨rfl, rfl, rfl⟩ := hm
    by_cases h : hasEndpointPaths c d p.val
    · have h' : Allowed c (leftResolutionVertex p.val.2) ∧
          Allowed (rightResolutionVertex p.val.1) d := h
      rw [cornerAt, dif_pos h', endpointCoordinates, dif_pos p.property, dif_pos h,
        Module.Basis.repr_self_apply, if_pos rfl]
      exact (if_pos ⟨h, rfl, rfl, rfl⟩).symm
    · have h' : ¬ (Allowed c (leftResolutionVertex p.val.2) ∧
          Allowed (rightResolutionVertex p.val.1) d) := h
      rw [cornerAt, dif_neg h', endpointCoordinates_zero]
      exact (if_neg (fun hh => h hh.1)).symm
  · rw [if_neg (fun h => hm h.2)]
    unfold cornerAt
    split
    · unfold endpointCoordinates
      split_ifs
      · rw [Module.Basis.repr_self_apply, if_neg]
        intro he
        exact hm ⟨congrArg (fun z : ResolutionPathIndex n => z.1.val) he.symm,
          congrArg (fun z : ResolutionPathIndex n => z.2.val.1) he.symm,
          congrArg (fun z : ResolutionPathIndex n => z.2.val.2) he.symm⟩
      all_goals rfl
    · exact endpointCoordinates_zero K n c d q

noncomputable def assembleCoordinates (n : ℕ) (c : Vertex → Vertex → ResolutionGrid → K) :
    resolutionTerm K n :=
  (totalPathBasis K n).repr.symm
    (Finsupp.equivFunOnFinite.symm (fun z : ResolutionPathIndex n => c z.2.val.1 z.2.val.2 z.1.val))

theorem endpointCoordinates_assemble (n : ℕ) (c : Vertex → Vertex → ResolutionGrid → K)
    (a b : Vertex) (p : ResolutionGrid) :
    endpointCoordinates K n (assembleCoordinates K n c) a b p =
      if p.1.val + p.2.val = n ∧ hasEndpointPaths a b p then c a b p else 0 := by
  by_cases hp : p.1.val + p.2.val = n
  · by_cases hab : hasEndpointPaths a b p
    · rw [endpointCoordinates, dif_pos hp, dif_pos hab, if_pos ⟨hp, hab⟩,
        assembleCoordinates, LinearEquiv.apply_symm_apply]
      rfl
    · rw [endpointCoordinates, dif_pos hp, dif_neg hab, if_neg (fun h => hab h.2)]
  · rw [endpointCoordinates, dif_neg hp, if_neg (fun h => hp h.1)]

end MO300462
