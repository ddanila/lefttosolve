import TailChain

namespace MO300462

open CategoryTheory

universe u

theorem lengths_endpoint (i : Vertex) : i.val + lengths i ≤ 7 :=
  (show ∀ x : Vertex, x.val + lengths x ≤ 7 by decide) i

def tailStart (i : Vertex) (last : ℕ) (h : last + 1 < lengths i) : Vertex :=
  ⟨i.val + last + 1, by have := lengths_endpoint i; omega⟩

theorem tailStart_allowed (i : Vertex) (last : ℕ) (h : last + 1 < lengths i) :
    Allowed i (tailStart i last h) := by
  constructor
  · change i.val ≤ i.val + last + 1
    omega
  · change i.val + last + 1 < i.val + lengths i
    omega

def intervalSteps : ℕ → Vertex → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, i, last =>
    if h : last + 1 < lengths i then
      intervalSteps fuel (tailStart i last h) (lengths i - (last + 2)) + 1
    else 0

variable (K : Type u) [Field K]

set_option maxHeartbeats 800000 in
theorem interval_hasProjectiveDimensionLE (fuel : ℕ) :
    ∀ (i : Vertex) (last : ℕ) (M : Type u) [AddCommGroup M] [Module K M]
      [Module (OppositeAlgebra K) M] [IsScalarTower K (OppositeAlgebra K) M],
      7 ≤ i.val + fuel →
      ∀ v : M, vertexEnd K i v = v →
      (arrowEnd K ^ last : Module.End K M) v ≠ 0 →
      (arrowEnd K : Module.End K M) ^ (last + 1) = 0 →
      Submodule.span K {x | ∃ n ≤ last, (arrowEnd K ^ n : Module.End K M) v = x} = ⊤ →
      HasProjectiveDimensionLE (ModuleCat.of (OppositeAlgebra K) M) (intervalSteps fuel i last) := by
  induction fuel with
  | zero =>
    intro i last M _ _ _ _ h
    have := i.isLt
    omega
  | succ fuel ih =>
    intro i last M _ _ _ _ hfuel v hv htop hnil hspan
    let e := vertexEvaluation K i v
    have hsurj := vertexEvaluation_surjective K i v last hv hspan
    unfold intervalSteps
    by_cases h : last + 1 < lengths i
    · rw [dif_pos h]
      let j : PathIndex i := ⟨tailStart i last h, tailStart_allowed i last h⟩
      obtain ⟨w, hw, hwtop, hwnil, hwspan⟩ := tail_is_chain K i v hv last htop hnil j rfl
      have hfuel' : 7 ≤ j.val.val + fuel := by
        change 7 ≤ i.val + last + 1 + fuel
        omega
      have hker := ih j.val (lengths i - (last+2)) (↥e.ker) hfuel' w hw hwtop hwnil hwspan
      have hshort := LinearMap.shortExact_shortComplexKer hsurj
      exact (hshort.hasProjectiveDimensionLT_X₃_iff _ (vertexProjective_projective K i)).2 hker
    · rw [dif_neg h, ← projective_iff_hasProjectiveDimensionLE_zero]
      have hker := vertexEvaluation_kernel_eq_bot K i v hv last htop hnil (by omega)
      have hinj := LinearMap.ker_eq_bot.mp hker
      let iso := (LinearEquiv.ofBijective e ⟨hinj, hsurj⟩).toModuleIso
      exact Projective.of_iso iso (vertexProjective_projective K i)

theorem intervalSteps_le_four (i : Vertex) (last : Fin 3) :
    intervalSteps 7 i last.val ≤ 4 :=
  (show ∀ (i : Vertex) (last : Fin 3), intervalSteps 7 i last.val ≤ 4 by decide) i last

def reflectedStart (i : Vertex) (last : ℕ) : Vertex :=
  ⟨6 - (i.val + last), by omega⟩

theorem intervalSteps_pair_le_four (i : Vertex) (last : Fin 3)
    (h : last.val < lengths i) :
    intervalSteps 7 i last.val + intervalSteps 7 (reflectedStart i last.val) last.val ≤ 4 :=
  (show ∀ (i : Vertex) (last : Fin 3), last.val < lengths i →
    intervalSteps 7 i last.val + intervalSteps 7 (reflectedStart i last.val) last.val ≤ 4 by decide)
    i last h

end MO300462
