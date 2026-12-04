import BimoduleFiveCocycle
import BimoduleDifferentialGenerators
import BimoduleHomPathContraction
import VertexCharacter

namespace MO300462

open TensorProduct DirectSum OMA.S_mo_300462

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000

private abbrev centerFour : Bidegree 4 := ⟨(2, 2), rfl⟩
private abbrev rightOfSelected : Bidegree 4 := ⟨(1, 3), rfl⟩
private abbrev leftOfOther : Bidegree 4 := ⟨(3, 1), rfl⟩

private abbrev Regular (K : Type u) [Field K] := regularBimodule K (CounterexampleAlgebra K)

set_option maxHeartbeats 800000 in
private theorem evaluate_forbidden (p : Bidegree 4)
    (h : ¬ Allowed (leftResolutionVertex p.val.2) (rightResolutionVertex p.val.1))
    (g : resolutionTerm K 4 →ₗ[Enveloping K] Regular K) (x : resolutionCorner K 4 p) :
    g (DirectSum.lof (Enveloping K) _ (resolutionCorner K 4) p x) = 0 := by
  let f := g.comp (DirectSum.lof (Enveloping K) _ (resolutionCorner K 4) p)
  exact congrArg (fun l : resolutionCorner K 4 p →ₗ[Enveloping K] Regular K => l x)
    (bimoduleHom_zero_of_forbidden K _ _ h f)

set_option maxHeartbeats 800000 in
private theorem selected_differential_coefficient
    (g : resolutionTerm K 4 →ₗ[Enveloping K] Regular K)
    (c : K) (hc : (show CounterexampleAlgebra K from
      g (DirectSum.lof (Enveloping K) _ (resolutionCorner K 4) centerFour
        (bimoduleGenerator K 3 3))) = c • vertexUnit K 3) :
    (show CounterexampleAlgebra K from g (totalDifferential K 4
      (DirectSum.lof (Enveloping K) _ (resolutionCorner K 5) selectedDegreeFive
        (bimoduleGenerator K 2 3)))) = c • imageUnit K 2 3 (by decide) := by
  let x : resolutionCorner K 5 selectedDegreeFive := bimoduleGenerator K 2 3
  have hd := totalDifferential_apply_lof K 4 selectedDegreeFive x
  have hr := rightBranch_generator K 4 selectedDegreeFive (by decide)
  have hl := leftBranch_generator K 4 selectedDegreeFive (by decide)
  let f := g.comp (DirectSum.lof (Enveloping K) _ (resolutionCorner K 4) centerFour)
  have hz : g (rightBranch K 4 selectedDegreeFive x) = 0 :=
    (congrArg g hr).trans (evaluate_forbidden K rightOfSelected (by decide) g _)
  have hs : (show CounterexampleAlgebra K from g (leftBranch K 4 selectedDegreeFive x)) =
      c • imageUnit K 2 3 (by decide) :=
    (congrArg (fun a : resolutionTerm K 4 => (show CounterexampleAlgebra K from g a)) hl).trans
      (bimoduleHom_path_coefficient K 3 3 2 3 (by decide) le_rfl le_rfl f c hc)
  have even : Even selectedDegreeFive.val.1.val := by decide
  have hadd : cornerDifferential K 4 selectedDegreeFive x =
      rightBranch K 4 selectedDegreeFive x + leftBranch K 4 selectedDegreeFive x := by
    rw [cornerDifferential, if_pos even]
    rfl
  calc
    _ = _ := congrArg (fun a : resolutionTerm K 4 => (show CounterexampleAlgebra K from g a)) hd
    _ = _ := congrArg (fun a : resolutionTerm K 4 => (show CounterexampleAlgebra K from g a)) hadd
    _ = _ := by
      have he := (g.map_add (rightBranch K 4 selectedDegreeFive x)
        (leftBranch K 4 selectedDegreeFive x)).trans (by rw [hz, zero_add])
      exact (congrArg (fun a : Regular K => (show CounterexampleAlgebra K from a)) he).trans hs

set_option maxHeartbeats 800000 in
private theorem other_differential_coefficient
    (g : resolutionTerm K 4 →ₗ[Enveloping K] Regular K)
    (c : K) (hc : (show CounterexampleAlgebra K from
      g (DirectSum.lof (Enveloping K) _ (resolutionCorner K 4) centerFour
        (bimoduleGenerator K 3 3))) = c • vertexUnit K 3) :
    (show CounterexampleAlgebra K from g (totalDifferential K 4
      (DirectSum.lof (Enveloping K) _ (resolutionCorner K 5) otherDegreeFive
        (bimoduleGenerator K 3 4)))) = c • imageUnit K 3 4 (by decide) := by
  let x : resolutionCorner K 5 otherDegreeFive := bimoduleGenerator K 3 4
  let y : resolutionCorner K 5 otherDegreeFive :=
    (negateByScalar (R := Enveloping K) : resolutionCorner K 5 otherDegreeFive →ₗ[_] _) x
  have hd := totalDifferential_apply_lof K 4 otherDegreeFive x
  have hr := rightBranch_generator K 4 otherDegreeFive (by decide)
  let f := g.comp (DirectSum.lof (Enveloping K) _ (resolutionCorner K 4) centerFour)
  have hr' : (show CounterexampleAlgebra K from g (rightBranch K 4 otherDegreeFive x)) =
      c • imageUnit K 3 4 (by decide) :=
    (congrArg (fun a : resolutionTerm K 4 => (show CounterexampleAlgebra K from g a)) hr).trans
      (bimoduleHom_path_coefficient K 3 3 3 4 le_rfl le_rfl (by decide) f c hc)
  have hz : g (leftBranch K 4 otherDegreeFive y) = 0 := by
    have h : 0 < otherDegreeFive.val.2.val := by decide
    rw [leftBranch, dif_pos h]
    exact evaluate_forbidden K leftOfOther (by decide) g (leftCornerMap K 4 otherDegreeFive h y)
  have odd : ¬ Even otherDegreeFive.val.1.val := by decide
  have hadd : cornerDifferential K 4 otherDegreeFive x =
      rightBranch K 4 otherDegreeFive x + leftBranch K 4 otherDegreeFive y := by
    rw [cornerDifferential, if_neg odd]
    rfl
  calc
    _ = _ := congrArg (fun a : resolutionTerm K 4 => (show CounterexampleAlgebra K from g a)) hd
    _ = _ := congrArg (fun a : resolutionTerm K 4 => (show CounterexampleAlgebra K from g a)) hadd
    _ = _ := by
      have he := (g.map_add (rightBranch K 4 otherDegreeFive x)
        (leftBranch K 4 otherDegreeFive y)).trans (by rw [hz, add_zero])
      exact (congrArg (fun a : Regular K => (show CounterexampleAlgebra K from a)) he).trans hr'

set_option maxHeartbeats 800000 in
theorem fiveCocycle_not_boundary
    (g : resolutionTerm K 4 →ₗ[Enveloping K] Regular K) :
    g.comp (totalDifferential K 4) ≠ fiveCocycle K := by
  intro he
  let f := g.comp (DirectSum.lof (Enveloping K) _ (resolutionCorner K 4) centerFour)
  obtain ⟨c, hc⟩ := bimoduleHom_path_form K 3 3 f
  have hc' : (show CounterexampleAlgebra K from
      g (DirectSum.lof (Enveloping K) _ (resolutionCorner K 4) centerFour
        (bimoduleGenerator K 3 3))) = c • vertexUnit K 3 := by
    change (show CounterexampleAlgebra K from f (bimoduleGenerator K 3 3)) = _
    exact hc.trans (congrArg (fun a : CounterexampleAlgebra K => c • a)
      (dif_pos (allowed_self 3)))
  let x := DirectSum.lof (Enveloping K) _ (resolutionCorner K 5) selectedDegreeFive
    (bimoduleGenerator K 2 3)
  let y := DirectSum.lof (Enveloping K) _ (resolutionCorner K 5) otherDegreeFive
    (bimoduleGenerator K 3 4)
  have hx := congrArg (fun l : resolutionTerm K 5 →ₗ[Enveloping K] Regular K =>
    (show CounterexampleAlgebra K from l x)) he
  have hy := congrArg (fun l : resolutionTerm K 5 →ₗ[Enveloping K] Regular K =>
    (show CounterexampleAlgebra K from l y)) he
  have h₁ := (selected_differential_coefficient K g c hc').symm.trans
    (hx.trans (fiveCocycle_selected K))
  have h₂ := (other_differential_coefficient K g c hc').symm.trans
    (hy.trans (fiveCocycle_other K))
  have hc₁ := congrArg (pathCoordinate K 2 3 (by decide)) h₁
  have hc₂ := congrArg (pathCoordinate K 3 4 (by decide)) h₂
  simp only [map_smul, map_zero, pathCoordinate_imageUnit, and_self, if_true,
    smul_eq_mul, mul_one] at hc₁ hc₂
  exact one_ne_zero (hc₁.symm.trans hc₂)

end MO300462
