import FaceSeries
import FiniteBellman

namespace A299898

open OMA.S_oeis_a299898 PowerSeries Finset

def shellVertices : ℕ → Finset Vertex
  | 0 => ball 0
  | n+1 => ball (n+1) \ ball n

theorem a_eq_shell_card (n : ℕ) : a n = (shellVertices n).card := by cases n <;> rfl

abbrev FiniteBellman := ∀ v, ArchivedVertex v → ConeSmall v →
  BellmanAt (candidateDistance baseDistance) v

theorem mem_shellVertices (pairs : PairsChecked) (finite : FiniteBellman)
    (n : ℕ) (v : Vertex) :
    v ∈ shellVertices n ↔ ArchivedVertex v ∧ candidateDistance baseDistance v = n := by
  cases n with
  | zero => simpa [shellVertices] using ball_iff_candidate baseDistance pairs finite 0 v
  | succ n => exact shell_iff_candidate baseDistance pairs finite n v

noncomputable def faceContribution (u : ℕ) (f : Finset Ray) : Series :=
  match chartFor f with
  | none => 0
  | some chart => chartContribution u chart.1 chart.2

theorem coeff_faceContribution (pairs : PairsChecked) (u n : ℕ) (f : Finset Ray)
    (member : f ∈ openFaces) :
    coeff n (faceContribution u f) = (Nat.card (FaceSphere u n f) : ℚ) := by
  obtain ⟨chart, h⟩ := chartFor_exists member
  obtain ⟨hc, _, exactFace⟩ := chartFor_sound h
  rw [faceContribution, h, coeff_chartContribution pairs u n chart.1 hc chart.2]
  rw [show coneFace chart.1 chart.2 = f from exactFace]

noncomputable def shellFaceFiber (u n : ℕ) (f : Finset Ray) : Finset Vertex :=
  (shellVertices n).filter fun v => (v.1, faceAt (cell v)) = (u, f)

theorem card_shellFaceFiber (pairs : PairsChecked) (finite : FiniteBellman)
    (u n : ℕ) (f : Finset Ray) (valid : 1 ≤ u ∧ u ≤ 72) :
    (shellFaceFiber u n f).card = Nat.card (FaceSphere u n f) := by
  let classify (v : ↥(shellFaceFiber u n f)) :=
    Finset.mem_filter.mp v.2
  let sameIndex (v : ↥(shellFaceFiber u n f)) : v.1.1 = u :=
    congrArg Prod.fst (classify v).2
  have sameVertex (v : ↥(shellFaceFiber u n f)) : atCell u (cell v.1) = v.1 :=
    (congrArg (fun i => atCell i (cell v.1)) (sameIndex v).symm).trans (atCell_cell v.1)
  let e : ↥(shellFaceFiber u n f) ≃ FaceSphere u n f := {
    toFun := fun v =>
      ⟨⟨cell v.1, congrArg Prod.snd (classify v).2⟩, by
        change candidateDistance baseDistance (atCell u (cell v.1)) = n
        rw [sameVertex v]
        exact ((mem_shellVertices pairs finite n v.1).mp (classify v).1).2⟩
    invFun := fun z =>
      ⟨atCell u z.1.1, Finset.mem_filter.mpr
        ⟨(mem_shellVertices pairs finite n _).mpr ⟨valid, z.2⟩, by
          change (u, faceAt (cell (atCell u z.1.1))) = (u, f)
          rw [cell_atCell, z.1.2]⟩⟩
    left_inv := fun v => Subtype.ext (sameVertex v)
    right_inv := fun z => Subtype.ext (Subtype.ext (cell_atCell u z.1.1))
  }
  have counts := Nat.card_congr e
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at counts
  exact counts

def quotientIndices : Finset ℕ := Finset.Icc 1 72

noncomputable def faceSum : Series :=
  ∑ u ∈ quotientIndices, ∑ f ∈ openFaces, faceContribution u f

theorem generatingFunction_eq_faceSum (pairs : PairsChecked) (finite : FiniteBellman) :
    generatingFunction = faceSum := by
  ext n
  rw [generatingFunction, coeff_mk, faceSum, map_sum]
  simp only [map_sum]
  rw [a_eq_shell_card]
  have partition :
      (shellVertices n).card =
        ∑ p ∈ quotientIndices ×ˢ openFaces, (shellFaceFiber p.1 n p.2).card := by
    apply card_eq_sum_card_fiberwise (f := fun v : Vertex => (v.1, faceAt (cell v)))
    intro v hv
    have valid := ((mem_shellVertices pairs finite n v).mp hv).1
    have vertexIndex : v.1 ∈ quotientIndices := mem_Icc.mpr valid
    change (v.1, faceAt (cell v)) ∈ quotientIndices ×ˢ openFaces
    rw [Finset.mem_product]
    exact ⟨vertexIndex, faceAt_listed (cell v)⟩
  rw [partition, Nat.cast_sum, sum_product]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro f hf
  rw [coeff_faceContribution pairs u n f hf,
    card_shellFaceFiber pairs finite u n f (mem_Icc.mp hu)]

#print axioms generatingFunction_eq_faceSum

end A299898
