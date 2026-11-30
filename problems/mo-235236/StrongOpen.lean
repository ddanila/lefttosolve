import Mathlib

namespace LeftToSolve.MO235236

theorem strongOpenBasisTest {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ι ℂ H) (J : Set ι) :
    @IsOpen (H →L[ℂ] H)
      (TopologicalSpace.induced (fun T : H →L[ℂ] H => fun x : H => T x) inferInstance)
      {T | ∃ j ∈ J, ‖T (e j)‖ < 1} := by
  let _ : TopologicalSpace (H →L[ℂ] H) :=
    TopologicalSpace.induced (fun T : H →L[ℂ] H => fun x : H => T x) inferInstance
  have heval : Continuous (fun T : H →L[ℂ] H => fun x : H => T x) :=
    continuous_induced_dom
  change IsOpen {T : H →L[ℂ] H | ∃ j ∈ J, ‖T (e j)‖ < 1}
  have hset : {T : H →L[ℂ] H | ∃ j ∈ J, ‖T (e j)‖ < 1} =
      ⋃ j : J, {T : H →L[ℂ] H | ‖T (e j)‖ < 1} := by
    ext T
    simp
  rw [hset]
  exact isOpen_iUnion fun j =>
    isOpen_lt ((continuous_apply (e j)).comp heval).norm continuous_const

end LeftToSolve.MO235236
