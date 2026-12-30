import FormalConjectures.Wikipedia.Mandelbrot
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
Measure step in Theorem 1.2 of Manvir Jaswal's December 21 version.
The finite-level exceptional set bound and the holes for infinite levels
are the external dynamical inputs. The radius ratio can depend on the point.
-/

open Filter MeasureTheory Metric Set Mandelbrot
open scoped Topology

namespace BoundaryArea

/-- At infinitely many scales a disk of fixed relative radius is contained
in the interior of M. No uniformity in x is required. -/
def Disks (M : Set ℂ) (x : ℂ) : Prop :=
  ∃ (κ : ℝ) (r : ℕ → ℝ) (w : ℕ → ℂ), 0 < κ ∧ (∀ n, 0 < r n) ∧
    Tendsto r atTop (𝓝 0) ∧ ∀ n,
      ball (w n) (κ * r n) ⊆ ball x (r n) ∩ interior M

theorem almost_no_disks (M : Set ℂ) :
    ∀ᵐ x ∂(volume.restrict (frontier M)), ¬ Disks M x := by
  have dens : ∀ᵐ x ∂(volume.restrict (frontier M)), ∀ k : ℕ,
      ∀ (w : ℕ → ℂ) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝[>] 0) →
      (∀ᶠ i in atTop, x ∈ closedBall (w i) ((k : ℝ) * δ i)) →
      Tendsto (fun i => volume (frontier M ∩ closedBall (w i) (δ i)) /
        volume (closedBall (w i) (δ i))) atTop (𝓝 1) := by
    refine ae_all_iff.mpr fun k => ?_
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div.{0, 0}
      volume (frontier M) (k : ℝ)] with x hx using fun w δ => hx w δ
  filter_upwards [dens] with x hx
  rintro ⟨κ, r, w, hk, hr, ht, hsub⟩
  let δ : ℕ → ℝ := fun i => κ / 2 * r i
  have hδ : Tendsto δ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun i => ?_⟩
    · simpa only [mul_zero] using ht.const_mul (κ / 2)
    · exact mul_pos (half_pos hk) (hr i)
  obtain ⟨k, hk'⟩ := exists_nat_gt (2 / κ)
  have hc : ∀ᶠ i in atTop, x ∈ closedBall (w i) ((k : ℝ) * δ i) := by
    apply Eventually.of_forall
    intro i
    have hw := (hsub i (mem_ball_self (mul_pos hk (hr i)))).1
    rw [mem_ball, dist_comm] at hw
    rw [mem_closedBall]
    refine hw.le.trans ?_
    calc
      r i = 1 * r i := (one_mul _).symm
      _ ≤ ((k : ℝ) * (κ / 2)) * r i := by
        apply mul_le_mul_of_nonneg_right _ (hr i).le
        linarith [(div_lt_iff₀ hk).mp hk']
      _ = _ := mul_assoc _ _ _
  have hempty (i : ℕ) : frontier M ∩ closedBall (w i) (δ i) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    exact hy.1.2 (hsub i (closedBall_subset_ball
      (mul_lt_mul_of_pos_right (half_lt_self hk) (hr i)) hy.2)).2
  have lim := hx k w δ hδ hc
  simp only [hempty, measure_empty, ENNReal.zero_div] at lim
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds lim)

theorem area {M E : Set ℂ} (he : volume E = 0)
    (h : ∀ x ∈ frontier M, x ∉ E → Disks M x) : volume (frontier M) = 0 := by
  have h1 := (ae_restrict_iff' (isClosed_frontier (s := M)).measurableSet).mp
    (almost_no_disks M)
  have h2 : ∀ᵐ x : ℂ, x ∉ E := by
    rw [ae_iff]
    simpa using he
  have h3 : ∀ᵐ x : ℂ, x ∉ frontier M := by
    filter_upwards [h1, h2] with x hx he' using fun hmem => hx hmem (h x hmem he')
  simpa using (ae_iff.mp h3)

theorem transfer {E : Set ℂ} (he : volume E = 0)
    (h : ∀ x ∈ frontier mandelbrotSet, x ∉ E → Disks mandelbrotSet x) :
    type_of% @Mandelbrot.volume_frontier_mandelbrotSet_eq_zero := area he h

#print axioms almost_no_disks
#print axioms area
#print axioms transfer

end BoundaryArea
