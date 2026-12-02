import Mathlib

namespace GreedyRecurrence

variable {Context : Type}

def Recurrent (contexts : ℕ → Context) (source : Context) : Prop :=
  { i | contexts i = source }.Infinite

def Greedy (terms : ℕ → ℕ) (contexts : ℕ → Context) (admits : Context → ℕ → Prop) : Prop :=
  ∀ i candidate, (∀ j < i, terms j ≠ candidate) → admits (contexts i) candidate →
    terms i ≤ candidate

/-- A recurrent context cannot keep passing over any fixed eligible value. -/
theorem occurs_of_recurrent (terms : ℕ → ℕ) (contexts : ℕ → Context)
    (admits : Context → ℕ → Prop) (injective : Function.Injective terms)
    (greedy : Greedy terms contexts admits) (source : Context)
    (recurrent : Recurrent contexts source) (candidate : ℕ)
    (eligible : admits source candidate) : candidate ∈ Set.range terms := by
  by_contra absent
  have infinitelyMany :
      (terms '' { i | contexts i = source }).Infinite :=
    (Set.infinite_image_iff injective.injOn).mpr recurrent
  apply infinitelyMany
  apply (Set.finite_lt_nat candidate).subset
  rintro _ ⟨i, atSource, rfl⟩
  have different (j : ℕ) : terms j ≠ candidate :=
    fun equal => absent ⟨j, equal⟩
  have eligibleNow : admits (contexts i) candidate := by
    change contexts i = source at atSource
    simpa [atSource] using eligible
  exact lt_of_le_of_ne (greedy i candidate (fun j _ => different j) eligibleNow) (different i)

/-- Infinitely many eligible values with a fixed destination force that destination to recur. -/
theorem recurrent_of_destinations (terms : ℕ → ℕ) (contexts : ℕ → Context)
    (admits : Context → ℕ → Prop) (injective : Function.Injective terms)
    (greedy : Greedy terms contexts admits) (source destination : Context)
    (recurrent : Recurrent contexts source)
    (candidates : Set ℕ) (infinitelyMany : candidates.Infinite)
    (eligible : ∀ candidate ∈ candidates, admits source candidate)
    (endsAt : ∀ candidate ∈ candidates, ∀ i, terms i = candidate →
      contexts (i + 1) = destination) :
    Recurrent contexts destination := by
  intro finite
  apply infinitelyMany
  apply (finite.image (fun i => terms (i - 1))).subset
  intro candidate member
  obtain ⟨i, occurs⟩ :=
    occurs_of_recurrent terms contexts admits injective greedy source recurrent candidate
      (eligible candidate member)
  refine ⟨i + 1, endsAt candidate member i occurs, ?_⟩
  simpa using occurs

theorem exists_recurrent [Finite Context] (contexts : ℕ → Context) :
    ∃ source, Recurrent contexts source := by
  by_contra! none
  have finiteFibers (source : Context) : { i | contexts i = source }.Finite := by
    simpa [Recurrent] using none source
  have finiteUnion := Set.finite_iUnion finiteFibers
  have total : (⋃ source, { i | contexts i = source }) = Set.univ := by
    ext i
    simp
  rw [total] at finiteUnion
  exact Set.infinite_univ finiteUnion

/-- The witness set supplies arbitrarily long terms ending at a chosen context. -/
def ManyTerms (terms : ℕ → ℕ) (contexts : ℕ → Context)
    (admits : Context → ℕ → Prop) (source destination : Context) : Prop :=
  { candidate | admits source candidate ∧
    ∀ i, terms i = candidate → contexts (i + 1) = destination }.Infinite

/-- Coverage follows once recurrent contexts can send many terms to a reset
and the reset can send many terms to a context that admits each target. -/
theorem coverage_of_reset [Finite Context] (terms : ℕ → ℕ)
    (contexts : ℕ → Context) (admits : Context → ℕ → Prop)
    (injective : Function.Injective terms) (greedy : Greedy terms contexts admits)
    (reset : Context) (possible : ℕ → Prop)
    (canReset : ∀ source, Recurrent contexts source → ManyTerms terms contexts admits source reset)
    (access : ∀ candidate, possible candidate →
      ∃ destination, admits destination candidate ∧
        ManyTerms terms contexts admits reset destination) :
    ∀ candidate, possible candidate → candidate ∈ Set.range terms := by
  have transfer (source destination : Context)
      (recurrent : Recurrent contexts source)
      (many : ManyTerms terms contexts admits source destination) :
      Recurrent contexts destination :=
    recurrent_of_destinations terms contexts admits injective greedy source destination
      recurrent _ many (fun _ member => member.1) (fun _ member => member.2)
  obtain ⟨source, recurrent⟩ := exists_recurrent contexts
  have resetRecurs := transfer source reset recurrent (canReset source recurrent)
  intro candidate candidatePossible
  obtain ⟨destination, eligible, many⟩ := access candidate candidatePossible
  exact occurs_of_recurrent terms contexts admits injective greedy destination
    (transfer reset destination resetRecurs many) candidate eligible

end GreedyRecurrence
