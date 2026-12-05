import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Topology.Homeomorph.Lemmas

namespace OMA.MO346482

/-- A commutator certificate for every square kills any additive map into a real module. -/
theorem eq_zero_of_square_commutators {X V : Type*} [TopologicalSpace X]
    [AddCommGroup V] [Module ℝ V] (f : (X ≃ₜ X) → V)
    (hf : ∀ a b, f (a.trans b) = f a + f b)
    (hs : ∀ h : X ≃ₜ X, ∃ a b : X ≃ₜ X,
      a.trans ((h.trans h).trans b) = b.trans a)
    (h : X ≃ₜ X) : f h = 0 := by
  obtain ⟨a, b, hab⟩ := hs h
  have he := congrArg f hab
  simp only [hf] at he
  have ht : f h + f h = 0 := by
    apply add_left_cancel (a := f a)
    apply add_right_cancel (b := f b)
    simpa only [add_assoc, add_zero, add_comm (f b) (f a)] using he
  have hz : (2 : ℝ) • f h = 0 := by rwa [two_smul]
  calc
    f h = (1 : ℝ) • f h := (one_smul ℝ _).symm
    _ = ((2 : ℝ)⁻¹ * 2) • f h := by rw [inv_mul_cancel₀ two_ne_zero]
    _ = (2 : ℝ)⁻¹ • ((2 : ℝ) • f h) := mul_smul _ _ _
    _ = 0 := by rw [hz, smul_zero]

theorem not_surjective_of_square_commutators {X V : Type*} [TopologicalSpace X]
    [AddCommGroup V] [Module ℝ V] [Nontrivial V] (f : (X ≃ₜ X) → V)
    (hf : ∀ a b, f (a.trans b) = f a + f b)
    (hs : ∀ h : X ≃ₜ X, ∃ a b : X ≃ₜ X,
      a.trans ((h.trans h).trans b) = b.trans a) :
    ¬ Function.Surjective f := by
  intro hsurj
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨h, rfl⟩ := hsurj v
  exact hv (eq_zero_of_square_commutators f hf hs h)

end OMA.MO346482
