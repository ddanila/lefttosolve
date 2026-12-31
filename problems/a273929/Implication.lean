import OMAStatements.S_oeis_a273929
import OMAStatements.S_oeis_a274043
import Comparisons.Target

/-!
Mingze Gao's A1Expected gives positive rational sides directly.
A273929 additionally asks for positivity of the area as a natural number.
The second comparison uses neither the external result nor a site proof.
-/

namespace SquarefreeResidues

theorem gao (h : A1Expected) : (type_of% @OMA.S_oeis_a273929.main) := by
  rintro n ⟨hs, hr⟩
  obtain ⟨a, b, c, ha, hb, hc, hp, e⟩ := h hr
  exact ⟨hs, Nat.pos_of_ne_zero hs.ne_zero, a, b, c, ha, hb, hc, hp, by rw [e]; ring⟩

theorem equivalent :
    (type_of% @OMA.S_oeis_a273929.main) ↔ (type_of% @OMA.S_oeis_a274043.main) := by
  constructor
  · intro h n hs hr
    exact ⟨hs, (h n ⟨hs, hr⟩).2.2⟩
  · rintro h n ⟨hs, hr⟩
    exact ⟨hs, Nat.pos_of_ne_zero hs.ne_zero, (h n hs hr).2⟩

#print axioms gao
#print axioms equivalent
end SquarefreeResidues
