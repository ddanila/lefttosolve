import Mathlib

/-! Transfer fixed paths between two residue actions.
The existence of compatible reductions and lifts is a separate arithmetic input. -/
namespace PathAction263

theorem transfer {G T V : Type} (act : G → T → T)
    (detect : ∀ g, ∃ (U : Type) (r : T → U) (f : U → U),
      Function.Injective r ∧ (∀ t, r (act g t) = f (r t)) ∧ ∃ t, f (r t) = r t)
    (reduce : T → V) (frob : V → V)
    (lift : ∃ g, ∀ t, reduce (act g t) = frob (reduce t)) :
    ∃ t, frob (reduce t) = reduce t := by
  obtain ⟨g,h⟩ := lift
  obtain ⟨U,r,f,inj,eq,t,fix⟩ := detect g
  have e := inj ((eq t).trans fix)
  exact ⟨t,(h t).symm.trans (congrArg reduce e)⟩

#print axioms transfer
end PathAction263
