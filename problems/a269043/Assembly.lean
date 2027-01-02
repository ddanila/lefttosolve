import Comparison
import Small
import Middle

namespace ReflectedComparison

/-- Only the two printed inequalities remain external. -/
theorem conditional (lo : prop67) (hi : prop66) : OMA.S_oeis_a269043.main :=
  assemble OMA.small OMA.middle lo hi

#print axioms ReflectedComparison.conditional

end ReflectedComparison
