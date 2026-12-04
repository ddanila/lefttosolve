import BimoduleEndpointCoordinates

namespace MO300462

universe u

variable (K : Type u) [Field K]

private theorem coordinate_zero_off_degree (n : ℕ) (x : resolutionTerm K n)
    (a b : Vertex) (p : ResolutionGrid) (h : p.1.val + p.2.val ≠ n) :
    endpointCoordinates K n x a b p = 0 := by
  rw [endpointCoordinates, dif_neg h]

private theorem contraction_zero_off_degree (n : ℕ) (a b : Vertex)
    (x : ResolutionGrid → K) (hx : ∀ p : ResolutionGrid, p.1.val + p.2.val ≠ n → x p = 0)
    (p : ResolutionGrid) (h : p.1.val + p.2.val ≠ n + 1) :
    gridContraction a b x p = 0 := by
  unfold gridContraction gridMask
  split_ifs with hpaths hright hp hs hl ht
  all_goals try rfl
  · apply hx
    intro he
    have hpos : p.1 ≠ 0 := fun hzero => by
      have hh := congrArg Fin.val hzero
      change p.1.val = 0 at hh
      omega
    change (p.1 - 1).val + p.2.val = n at he
    rw [Fin.val_sub_one_of_ne_zero hpos] at he
    exact h (by omega)
  · apply hx
    intro he
    have hpos : p.2 ≠ 0 := fun hzero => by
      have hh := congrArg Fin.val hzero
      change p.2.val = 0 at hh
      have hh' := hl.2
      omega
    change p.1.val + (p.2 - 1).val = n at he
    rw [Fin.val_sub_one_of_ne_zero hpos] at he
    have hh := hl.2
    exact h (by omega)

noncomputable def totalContraction (n : ℕ) (x : resolutionTerm K n) : resolutionTerm K (n + 1) :=
  assembleCoordinates K (n + 1) fun a b => gridContraction a b (endpointCoordinates K n x a b)

theorem endpointCoordinates_contraction (n : ℕ) (x : resolutionTerm K n)
    (a b : Vertex) (p : ResolutionGrid) :
    endpointCoordinates K (n + 1) (totalContraction K n x) a b p =
      gridContraction a b (endpointCoordinates K n x a b) p := by
  rw [totalContraction, endpointCoordinates_assemble]
  by_cases hp : p.1.val + p.2.val = n + 1
  · by_cases hab : hasEndpointPaths a b p
    · rw [if_pos ⟨hp, hab⟩]
    · rw [if_neg (fun h => hab h.2), gridContraction, gridMask, if_neg hab]
  · rw [if_neg (fun h => hp h.1)]
    exact (contraction_zero_off_degree K n a b _ (fun q => coordinate_zero_off_degree K n x a b q)
      p hp).symm

end MO300462
