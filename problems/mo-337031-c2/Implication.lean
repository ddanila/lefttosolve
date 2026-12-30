/-
H2 from @bigdegenenergy, open-math-agents mo-337031-c2.R1
(Apache 2.0). See the adjacent README for the pin and references.

This file checks the implication from the published characterization.
It does not formalize Toruńczyk's theorem.
-/
import Mathlib

open Set Metric Topology

namespace OMA.R_mo_337031_c2_R1

def H2 : Prop :=
  ∀ (X : Type) [MetricSpace X] [Nonempty X] [CompleteSpace X]
    [SecondCountableTopology X],
    (∀ (Y : Type) [MetricSpace Y] (e : X → Y), Topology.IsClosedEmbedding e →
      ∃ r : Y → X, Continuous r ∧ Function.LeftInverse r e) →
    (∀ (K : ℕ → Type) [∀ k, TopologicalSpace (K k)] [∀ k, CompactSpace (K k)]
      (f : ∀ k, K k → X), (∀ k, Continuous (f k)) →
      ∀ ε : X → ℝ, Continuous ε → (∀ x, 0 < ε x) →
        ∃ g : ∀ k, K k → X, (∀ k, Continuous (g k)) ∧
          (∀ k z, dist (g k z) (f k z) < ε (f k z)) ∧
          ∀ x : X, ∃ δ : ℝ, 0 < δ ∧ ∀ i j, ∀ u : K i, ∀ v : K j,
            dist (g i u) x < δ → dist (g j v) x < δ → i = j) →
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : MetricSpace E)
      (_ : IsUniformAddGroup E) (_ : CompleteSpace E) (_ : ContinuousSMul ℝ E)
      (_ : LocallyConvexSpace ℝ E),
      Nonempty (X ≃ₜ E)

end OMA.R_mo_337031_c2_R1

namespace TorunczykCheck

open OMA.R_mo_337031_c2_R1

variable {X : Type} [MetricSpace X]

/-- Every open cover admits a continuous positive radius that works at
both ends of a sufficiently small move from x. -/
theorem coverRadius (𝒰 : Set (Set X)) (op : ∀ U ∈ 𝒰, IsOpen U)
    (cov : ∀ x : X, ∃ U ∈ 𝒰, x ∈ U) :
    ∃ ε : X → ℝ, Continuous ε ∧ (∀ x, 0 < ε x) ∧
      ∀ x y, dist y x < ε x → ∃ U ∈ 𝒰, x ∈ U ∧ y ∈ U := by
  let R (x : X) := {r : ℝ | r ≤ 1 ∧ ∃ U ∈ 𝒰, ball x r ⊆ U}
  have bd (x : X) : BddAbove (R x) := ⟨1, fun _ h => h.1⟩
  have pos (x : X) : ∃ r ∈ R x, 0 < r := by
    obtain ⟨U, hU, hx⟩ := cov x
    obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp (op U hU) x hx
    exact ⟨min r 1, ⟨min_le_right _ _, U, hU,
      (ball_subset_ball (min_le_left r 1)).trans sub⟩, lt_min hr one_pos⟩
  have ne (x : X) : (R x).Nonempty := by
    obtain ⟨r, hr, _⟩ := pos x
    exact ⟨r, hr⟩
  let ε (x : X) := sSup (R x)
  have shift (x y : X) : ε x ≤ ε y + dist x y := by
    apply csSup_le (ne x)
    rintro r ⟨hr, U, hU, hu⟩
    rw [← sub_le_iff_le_add]
    refine le_csSup (bd y) ⟨(sub_le_self r dist_nonneg).trans hr, U, hU, ?_⟩
    intro z hz
    apply hu
    rw [mem_ball, lt_sub_iff_add_lt, dist_comm x y] at hz
    exact (dist_triangle z y x).trans_lt hz
  have lip : LipschitzWith 1 ε := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
    constructor
    · have h := shift y x
      rw [dist_comm y x] at h
      linarith
    · linarith [shift x y]
  refine ⟨ε, lip.continuous, ?_, ?_⟩
  · intro x
    obtain ⟨r, hr, hp⟩ := pos x
    exact hp.trans_le (le_csSup (bd x) hr)
  · intro x y h
    obtain ⟨r, ⟨_, U, hU, hu⟩, hd⟩ := exists_lt_of_lt_csSup (ne x) h
    exact ⟨U, hU, hu (mem_ball_self (dist_nonneg.trans_lt hd)), hu (mem_ball.mpr hd)⟩

abbrev Cube := ℕ → Set.Icc (0 : ℝ) 1
abbrev Hilbert := lp (fun _ : ℕ => ℝ) 2

/-- The sufficient direction of Toruńczyk's condition (i), p. 248,
with the correction in §C. See also Ishiki, Theorem 13.3. -/
def characterization : Prop :=
  ∀ (T : Type) [MetricSpace T] [Nonempty T] [CompleteSpace T]
    [TopologicalSpace.SeparableSpace T],
    (∀ (Y : Type) [MetricSpace Y] (e : T → Y), Topology.IsClosedEmbedding e →
      ∃ r : Y → T, Continuous r ∧ Function.LeftInverse r e) →
    (∀ f : ℕ × Cube → T, Continuous f →
      ∀ 𝒰 : Set (Set T), (∀ U ∈ 𝒰, IsOpen U) → (∀ t, ∃ U ∈ 𝒰, t ∈ U) →
      ∃ g : ℕ × Cube → T, Continuous g ∧
        (∀ z, ∃ U ∈ 𝒰, f z ∈ U ∧ g z ∈ U) ∧
        ∀ x : T, ∃ V : Set T, IsOpen V ∧ x ∈ V ∧
          ∀ i j : ℕ, (∃ u, g (i, u) ∈ V) → (∃ v, g (j, v) ∈ V) → i = j) →
    Nonempty (T ≃ₜ Hilbert)

theorem comparison (published : characterization) : H2 := by
  intro T _ _ _ _ ar approx
  suffices Nonempty (T ≃ₜ Hilbert) from
    ⟨Hilbert, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, this⟩
  apply published T ar
  intro f hf 𝒰 op cov
  obtain ⟨ε, hc, hp, small⟩ := coverRadius 𝒰 op cov
  obtain ⟨g, hg, close, disc⟩ :=
    approx (fun _ => Cube) (fun i u => f (i, u))
      (continuous_prod_of_discrete_left.mp hf) ε hc hp
  refine ⟨fun z => g z.1 z.2, continuous_prod_of_discrete_left.mpr hg, ?_, ?_⟩
  · rintro ⟨i, u⟩
    exact small _ _ (close i u)
  · intro x
    obtain ⟨δ, hd, hx⟩ := disc x
    refine ⟨ball x δ, isOpen_ball, mem_ball_self hd, ?_⟩
    rintro i j ⟨u, hu⟩ ⟨v, hv⟩
    exact hx i j u v hu hv

end TorunczykCheck

#print axioms TorunczykCheck.coverRadius
#print axioms TorunczykCheck.comparison
