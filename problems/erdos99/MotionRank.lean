import Mathlib

namespace Erdos99Local.Detect
open Module LinearMap

variable {W Y Z : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]

/-- If the row values and the pinned velocities together have fewer
coordinates than the whole velocity field, some pinned motion has a
speed vector in the row image. Only the zero motion can have both
zero speed and zero pinned velocities on a connected support. -/
theorem rank_motion (R speed : W →ₗ[ℝ] Y) (pin : W →ₗ[ℝ] Z)
    (bound : finrank ℝ Y + finrank ℝ Z < finrank ℝ W)
    (rigid : ∀ u, R u = 0 → pin u = 0 → speed u = 0 → u = 0) :
    ∃ u h, R u = 0 ∧ pin u = 0 ∧ speed u = R h ∧ speed u ≠ 0 := by
  let L : (ker R × range R) →ₗ[ℝ] Y × Z :=
    { toFun := fun x => (speed x.1.val - x.2.val, pin x.1.val)
      map_add' := by
        intro x y
        ext <;> simp [add_sub_add_comm]
      map_smul' := by
        intro t x
        ext <;> simp [smul_sub] }
  by_contra! no
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,v⟩ eq
    have hu := mem_ker.mp u.property
    have hp : pin u.val = 0 := congrArg Prod.snd eq
    have e : speed u.val = v.val := sub_eq_zero.mp (congrArg Prod.fst eq)
    obtain ⟨h,hh⟩ := v.property
    have zero := no u.val h hu hp (e.trans hh.symm)
    exact Prod.ext (Subtype.ext (rigid _ hu hp zero)) (Subtype.ext (e.symm.trans zero))
  have card := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod,Module.finrank_prod] at card
  have := R.finrank_range_add_finrank_ker
  omega

#print axioms rank_motion
end Erdos99Local.Detect
