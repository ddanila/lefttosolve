import Mathlib

namespace Erdos99Local

open Set Equiv

/-- Sorting distinct real angles and rotating their indices gives
one cyclic orbit. Consecutive indices bound a gap, and the wrap
goes directly from the largest to the smallest angle. -/
theorem angle_order_rotation {D : Type*} [Fintype D]
    (angle : D → ℝ) (distinct : Function.Injective angle) :
    ∃ rotation : Perm D,
      (∀ x y, ∃ n : ℕ, rotation^[n] x = y) ∧
      ∀ x, (angle x < angle (rotation x) ∧
        ∀ y, angle y ∉ Ioo (angle x) (angle (rotation x))) ∨
        (∀ y, angle (rotation x) ≤ angle y ∧ angle y ≤ angle x) := by
  classical
  cases hcard : Fintype.card D with
  | zero =>
    have he := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨1, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  | succ n =>
    let angles := Finset.univ.image angle
    have hc : angles.card = n + 1 := by
      rw [show angles.card = Fintype.card D from
        (Finset.card_image_of_injective _ distinct).trans Finset.card_univ, hcard]
    let sorted := angles.orderIsoOfFin hc
    let atAngle : D ≃ angles := Equiv.ofBijective
      (fun x => ⟨angle x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun _ _ h => distinct (congrArg Subtype.val h), by
        intro z
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp z.property
        exact ⟨x, Subtype.ext hx⟩⟩
    let index := atAngle.trans sorted.symm.toEquiv
    let rot := (index.trans (finRotate (n + 1))).trans index.symm
    have next (x : D) : index (rot x) = finRotate (n + 1) (index x) :=
      index.apply_symm_apply _
    have angleAt (i : Fin (n + 1)) : angle (index.symm i) = (sorted i).val :=
      congrArg Subtype.val (atAngle.apply_symm_apply (sorted i))
    have monotone : StrictMono (fun i => angle (index.symm i)) := by
      intro i j h
      change angle (index.symm i) < angle (index.symm j)
      rw [angleAt, angleAt]
      exact sorted.strictMono h
    refine ⟨rot, ?_, ?_⟩
    · intro x y
      let k := index y - index x
      refine ⟨k.val, index.injective ?_⟩
      have iterate (m : ℕ) : index (rot^[m] x) = (finRotate (n + 1))^[m] (index x) := by
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', next, ih]
      rw [iterate, ← finCycle_eq_finRotate_iterate (k := k), finCycle_apply]
      change index x + (index y - index x) = index y
      exact (add_comm (index x) (index y - index x)).trans (sub_add_cancel _ _)
    · intro x
      by_cases last : index x = Fin.last n
      · right
        have hzero : index (rot x) = 0 := by
          apply Fin.ext
          rw [next, coe_finRotate, if_pos last]
          rfl
        intro y
        have hlo := monotone.monotone (show index (rot x) ≤ index y by rw [hzero]; exact Fin.zero_le _)
        have hhi := monotone.monotone (show index y ≤ index x by rw [last]; exact Fin.le_last _)
        simpa only [Equiv.symm_apply_apply] using And.intro hlo hhi
      · left
        have hidx : (index (rot x)).val = (index x).val + 1 := by
          rw [next, coe_finRotate_of_ne_last last]
        have hlt : index x < index (rot x) := by
          rw [Fin.lt_def, hidx]
          omega
        refine ⟨by simpa only [Equiv.symm_apply_apply] using monotone hlt, ?_⟩
        intro y hy
        have h₁ : index x < index y := by
          apply monotone.lt_iff_lt.mp
          simpa only [Equiv.symm_apply_apply] using hy.1
        have h₂ : index y < index (rot x) := by
          apply monotone.lt_iff_lt.mp
          simpa only [Equiv.symm_apply_apply] using hy.2
        rw [Fin.lt_def] at h₁ h₂
        omega

/-- The principal arguments of distinct unit directions are distinct.
They may therefore be used as the input to the cyclic angle ordering. -/
theorem unit_directions_arg_injective {D : Type*} (direction : D → ℂ)
    (distinct : Function.Injective direction) (unit : ∀ x, ‖direction x‖ = 1) :
    Function.Injective (fun x => (direction x).arg) := by
  intro x y h
  have hx := Complex.norm_mul_exp_arg_mul_I (direction x)
  have hy := Complex.norm_mul_exp_arg_mul_I (direction y)
  rw [unit x, Complex.ofReal_one, one_mul] at hx
  rw [unit y, Complex.ofReal_one, one_mul] at hy
  exact distinct (hx.symm.trans ((congrArg (fun θ : ℝ => Complex.exp (θ * Complex.I)) h).trans hy))

#print axioms angle_order_rotation
#print axioms unit_directions_arg_injective

end Erdos99Local
