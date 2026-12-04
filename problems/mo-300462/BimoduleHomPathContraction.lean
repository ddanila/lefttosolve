import BimodulePaths

namespace MO300462

open OMA.S_mo_300462

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 800000 in
theorem bimoduleHom_path_coefficient (i j s t : Vertex)
    (hs : s ≤ i) (hij : i ≤ j) (ht : j ≤ t)
    (g : BimoduleProjective K i j →ₗ[Enveloping K] regularBimodule K (CounterexampleAlgebra K))
    (c : K) (hc : (show CounterexampleAlgebra K from g (bimoduleGenerator K i j)) =
      c • imageUnit K i j hij) :
    (show CounterexampleAlgebra K from g (bimodulePath K i j s t hs ht)) =
      c • imageUnit K s t (hs.trans (hij.trans ht)) := by
  let y := bimodulePath K i j s t hs ht
  have he := congrArg (fun f : BimoduleProjective K i j →ₗ[Enveloping K]
    regularBimodule K (CounterexampleAlgebra K) => (show CounterexampleAlgebra K from f y))
    (bimoduleEvaluation_recovers K i j g)
  calc
    _ = _ := he.symm
    _ = imageUnit K s i hs * (show CounterexampleAlgebra K from g (bimoduleGenerator K i j)) *
        imageUnit K j t ht := bimoduleEvaluation_path K i j s t hs ht _
    _ = _ := by
      rw [hc, mul_smul_comm, smul_mul_assoc, imageUnit_mul K s i j hs hij,
        imageUnit_mul K s j t (hs.trans hij) ht]

end MO300462
