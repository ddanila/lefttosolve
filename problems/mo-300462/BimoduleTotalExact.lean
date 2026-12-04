import BimoduleCoordinateDifferential
import BimoduleContractingMap
import BimoduleTotalAugmentation

namespace MO300462

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000

theorem totalDifferential_sq (n : ℕ) (x : resolutionTerm K (n + 2)) :
    totalDifferential K n (totalDifferential K (n + 1) x) = 0 := by
  apply endpointCoordinates_ext K n
  intro a b p
  rw [endpointCoordinates_differential, endpointCoordinates_zero]
  have h : endpointCoordinates K (n + 1) (totalDifferential K (n + 1) x) a b =
      gridDifferential a b (endpointCoordinates K (n + 2) x a b) := by
    funext q
    exact endpointCoordinates_differential K (n + 1) x a b q
  rw [h, gridDifferential_sq_all]
  rfl

private theorem augmented_endpoints_grid {p : ResolutionGrid} (h : hasEndpointPaths 6 0 p) :
    p = (0, 0) := by
  apply Prod.ext
  · apply Fin.ext
    have hr := (right_resolution_endpoint_support p.1 0).mp h.2
    exact hr
  · apply Fin.ext
    have hl := (left_resolution_endpoint_support p.2 6).mp h.1
    exact hl

set_option maxHeartbeats 800000 in
private theorem totalAugmentation_coordinate (x : resolutionTerm K 0) :
    (show K from totalAugmentation K x) = endpointCoordinates K 0 x 6 0 (0, 0) := by
  let : Module K (simpleBimodule K) := inferInstanceAs (Module K K)
  let : IsScalarTower K (Enveloping K) (simpleBimodule K) :=
    IsScalarTower.of_algebraMap_smul (A := Enveloping K) (M := simpleBimodule K) fun c y => by
      change simpleBimoduleCharacter K (algebraMap K (Enveloping K) c) * (show K from y) =
        c * (show K from y)
      have h := (simpleBimoduleCharacter K).commutes c
      exact congrArg (fun z : K => z * (show K from y)) h
  let f : resolutionTerm K 0 →ₗ[K] K := (totalAugmentation K).restrictScalars K
  let g := endpointCoordinateLinear K 0 6 0 (0, 0)
  have he : f = g := (totalPathBasis K 0).ext fun ⟨p, z⟩ => by
    cases eq_zeroBidegree p
    rw [endpointCoordinateLinear_apply, endpointCoordinates_basis]
    change (show K from totalAugmentation K (totalPathBasis K 0 ⟨zeroBidegree, z⟩)) = _
    rw [totalPathBasis_apply]
    have hlof := congrArg (fun y : simpleBimodule K => (show K from y))
      (totalAugmentation_apply_lof K (bimodulePathVector K _ _ z))
    exact hlof.trans ((simpleBimoduleAugmentation_path K z.val.1 z.val.2
      z.property.1.1 z.property.2.1).trans (if_congr (by simp [zeroBidegree, eq_comm]) rfl rfl))

  exact (congrArg (fun l : resolutionTerm K 0 →ₗ[K] K => l x) he).trans
    (endpointCoordinateLinear_apply K 0 6 0 (0, 0) x)

private theorem coordinates_at_augmented_endpoints (n : ℕ) (x : resolutionTerm K n)
    (h : ∀ p : ResolutionGrid, p = (0, 0) → p.1.val + p.2.val = n →
      endpointCoordinates K n x 6 0 p = 0) :
    endpointCoordinates K n x 6 0 = 0 := by
  funext p
  by_cases hp : p.1.val + p.2.val = n
  · by_cases hab : hasEndpointPaths 6 0 p
    · exact h p (augmented_endpoints_grid hab) hp
    · rw [endpointCoordinates, dif_pos hp, dif_neg hab]
      rfl
  · rw [endpointCoordinates, dif_neg hp]
    rfl

theorem totalAugmentation_annihilates (x : resolutionTerm K 1) :
    totalAugmentation K (totalDifferential K 0 x) = 0 := by
  change (show K from totalAugmentation K (totalDifferential K 0 x)) = (0 : K)
  rw [totalAugmentation_coordinate, endpointCoordinates_differential]
  have h := coordinates_at_augmented_endpoints K 1 x (by
    intro p hp hdeg
    rw [hp] at hdeg
    change 0 = 1 at hdeg
    omega)
  rw [h]
  exact congrFun (map_zero (gridDifferentialHom (G := K) 6 0)) (0, 0)

private theorem totalContraction_solves (n : ℕ) (x : resolutionTerm K n)
    (hcycle : ∀ a b, gridDifferential a b (endpointCoordinates K n x a b) = 0)
    (haug : endpointCoordinates K n x 6 0 = 0) :
    totalDifferential K n (totalContraction K n x) = x := by
  apply endpointCoordinates_ext K n
  intro a b p
  rw [endpointCoordinates_differential]
  have hc : endpointCoordinates K (n + 1) (totalContraction K n x) a b =
      gridContraction a b (endpointCoordinates K n x a b) := by
    funext q
    exact endpointCoordinates_contraction K n x a b q
  rw [hc]
  have h := gridContraction_identity_all a b (endpointCoordinates K n x a b)
  rw [hcycle a b] at h
  change gridDifferential a b (gridContraction a b (endpointCoordinates K n x a b)) +
    gridContractionHom a b 0 = _ at h
  rw [map_zero, add_zero] at h
  have hp := congrFun h p
  by_cases hab : a.val = 6 ∧ b.val = 0
  · have ha : a = 6 := Fin.ext hab.1
    have hb : b = 0 := Fin.ext hab.2
    subst a
    subst b
    rw [haug] at hp ⊢
    exact hp
  · rw [if_neg hab] at hp
    exact hp.trans (gridMask_endpointCoordinates K n x a b p)

theorem totalDifferential_exact (n : ℕ) :
    Function.Exact (totalDifferential K (n + 1)) (totalDifferential K n) := by
  intro x
  constructor
  · intro hx
    refine ⟨totalContraction K (n + 1) x, totalContraction_solves K (n + 1) x ?_ ?_⟩
    · intro a b
      funext p
      rw [← endpointCoordinates_differential, hx, endpointCoordinates_zero]
      rfl
    · apply coordinates_at_augmented_endpoints K
      intro p hp hdeg
      rw [hp] at hdeg
      change 0 = n + 1 at hdeg
      omega
  · rintro ⟨y, rfl⟩
    exact totalDifferential_sq K n y

theorem totalAugmentation_exact :
    Function.Exact (totalDifferential K 0) (totalAugmentation K) := by
  intro x
  constructor
  · intro hx
    refine ⟨totalContraction K 0 x, totalContraction_solves K 0 x ?_ ?_⟩
    · intro a b
      -- There are no output coordinates one degree below degree zero.
      funext p
      have hr (h : p.1.val < 4) : endpointCoordinates K 0 x a b (gridRightNext p) = 0 := by
        have hdeg := rightNext_degree p h
        rw [endpointCoordinates, dif_neg (by omega)]
      have hl (h : p.2.val < 4) : endpointCoordinates K 0 x a b (gridLeftNext p) = 0 := by
        have hdeg := leftNext_degree p h
        rw [endpointCoordinates, dif_neg (by omega)]
      by_cases h₁ : p.1.val < 4 <;> by_cases h₂ : p.2.val < 4 <;>
        simp [gridDifferential, gridMask, h₁, h₂, hr, hl]

    · apply coordinates_at_augmented_endpoints K
      rintro p rfl _
      exact (totalAugmentation_coordinate K x).symm.trans hx
  · rintro ⟨y, rfl⟩
    exact totalAugmentation_annihilates K y

end MO300462
