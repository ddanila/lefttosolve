import SymbolicAssemblyCore
import SymbolicDagAll

namespace OMA.S_oeis_a383586

theorem depthSixFamilyObstruction0 : depthSixFamilyValid depthSixFamily0 := by
  intro S lower upper covered
  apply depthSixFirstFamilyPacked S lower upper
  have target : packedDagTarget = depthSixFamily0.assigned := by rfl
  rw [target]
  simp only [affineFamilyDomain, BitVec.getLsbD_and, Bool.and_eq_true] at covered
  exact covered.1

end OMA.S_oeis_a383586
