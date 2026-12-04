import BimoduleProjective

namespace MO300462

open OMA.S_mo_300462

universe u

variable (K : Type u) [Field K]

private theorem triangular_corner (i j : Vertex) (A : Tri K) :
    unitMatrix K i i le_rfl * A * unitMatrix K j j le_rfl =
      A.val i j • unitOrZero K i j := by
  apply Subtype.ext
  change Matrix.single i i (1 : K) * A.val * Matrix.single j j 1 =
    A.val i j • (unitOrZero K i j).val
  rw [Matrix.single_mul_mul_single, one_mul, mul_one]
  by_cases h : i ≤ j
  · rw [unitOrZero, dif_pos h]
    change Matrix.single i j (A.val i j) = A.val i j • Matrix.single i j 1
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  · have hz := A.property i j (lt_of_not_ge h)
    simp [hz]

theorem corner_normal_form (i j : Vertex) (a : CounterexampleAlgebra K) :
    ∃ c : K, vertexUnit K i * a * vertexUnit K j = c • pathOrZero K i j := by
  obtain ⟨A, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (vanishing K).asIdeal a
  refine ⟨A.val i j, ?_⟩
  change toQuotient K _ * toQuotient K A * toQuotient K _ = _
  rw [← map_mul, ← map_mul, triangular_corner, map_smul, quotient_unitOrZero]

theorem regular_corner_path (i j : Vertex) (h : i ≤ j) :
    vertexUnit K i * imageUnit K i j h * vertexUnit K j = imageUnit K i j h := by
  rw [imageUnit_mul K i i j le_rfl h, imageUnit_mul K i j j h le_rfl]

theorem bimoduleHom_path_form (i j : Vertex)
    (f : BimoduleProjective K i j →ₗ[Enveloping K] regularBimodule K (CounterexampleAlgebra K)) :
    ∃ c : K, f (bimoduleGenerator K i j) = (c • pathOrZero K i j : CounterexampleAlgebra K) := by
  have hf := bimoduleHom_generator K i j f
  rw [regular_diagonal_action] at hf
  obtain ⟨c, hc⟩ := corner_normal_form K i j (f (bimoduleGenerator K i j))
  exact ⟨c, hf.symm.trans hc⟩

set_option maxHeartbeats 800000 in
theorem bimoduleHom_zero_of_forbidden (i j : Vertex) (h : ¬ Allowed i j)
    (f : BimoduleProjective K i j →ₗ[Enveloping K] regularBimodule K (CounterexampleAlgebra K)) :
    f = 0 := by
  obtain ⟨c, hc⟩ := bimoduleHom_path_form K i j f
  have hz : f (bimoduleGenerator K i j) = 0 := by
    rw [hc, pathOrZero, dif_neg h, smul_zero]
    rfl
  calc
    f = bimoduleEvaluation K i j (f (bimoduleGenerator K i j)) :=
      (bimoduleEvaluation_recovers K i j f).symm
    _ = bimoduleEvaluation K i j 0 := congrArg (bimoduleEvaluation K i j) hz
    _ = 0 := LinearMap.ext fun a => smul_zero a.val

theorem path_bimoduleEvaluation_nonzero (i j : Vertex) (h : Allowed i j) :
    bimoduleEvaluation K i j (M := regularBimodule K (CounterexampleAlgebra K))
      (imageUnit K i j h.1) ≠ 0 := by
  intro hz
  let x : regularBimodule K (CounterexampleAlgebra K) := imageUnit K i j h.1
  have hx : diagonalVertex K i j • x = x :=
    (regular_diagonal_action K i j x).trans (regular_corner_path K i j h.1)
  have he := bimoduleEvaluation_generator K i j x hx
  have hzero : (0 : regularBimodule K (CounterexampleAlgebra K)) = x :=
    (congrArg (fun f : BimoduleProjective K i j →ₗ[Enveloping K]
      regularBimodule K (CounterexampleAlgebra K) => f (bimoduleGenerator K i j)) hz).symm.trans he
  exact (imageUnit_eq_zero_iff K i j h.1).mp hzero.symm h

end MO300462
