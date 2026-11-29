import FaceCoordinates
import RaySeries
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.SetTheory.Cardinal.Finite

namespace A299898

open OMA.S_oeis_a299898 PowerSeries

def supportOrder (mask : Fin 3 → ℤ) : List (Fin 3) :=
  (List.finRange 3).filter fun i => 0 < mask i

@[simp] theorem mem_supportOrder (mask : Fin 3 → ℤ) (i : Fin 3) :
    i ∈ supportOrder mask ↔ i ∈ positiveIndices mask := by
  simp [supportOrder]

noncomputable def supportEquiv (mask : Fin 3 → ℤ) : Fin (supportOrder mask).length ≃
    ↥(positiveIndices mask) :=
  Equiv.ofBijective (fun i => ⟨(supportOrder mask).get i,
    (mem_supportOrder _ _).mp (List.get_mem _ _)⟩) (by
    constructor
    · intro i j eq
      have nodup : (supportOrder mask).Nodup := (List.nodup_finRange 3).filter _
      apply nodup.injective_get
      exact congrArg Subtype.val eq
    · intro i
      have member := (mem_supportOrder mask i.1).mpr i.2
      obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp member
      exact ⟨⟨j, hj⟩, Subtype.ext eq⟩)

def chartPeriods (c : Cone) (mask : Fin 3 → ℤ) : List ℕ :=
  (supportOrder mask).map fun i => (c.ray i).length

theorem chartPeriods_ofFn (c : Cone) (mask : Fin 3 → ℤ) :
    chartPeriods c mask = List.ofFn (fun i => (c.ray (supportEquiv mask i)).length) := by
  exact (List.ofFn_getElem_eq_map (supportOrder mask) (fun i => (c.ray i).length)).symm

theorem chartPeriods_positive (c : Cone) (hc : c ∈ cones) (mask : Fin 3 → ℤ) :
    ∀ p ∈ chartPeriods c mask, 0 < p := by
  intro p hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  exact cone_ray_positive hc i

theorem zipWeight_ofFn {m : ℕ} (a b : Fin m → ℕ) :
    weighted (List.ofFn a) (List.ofFn b) = ∑ i, a i * b i := by
  have zipped : List.zipWith (· * ·) (List.ofFn a) (List.ofFn b) =
      List.ofFn (fun i => a i * b i) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
      simp only [List.zipWith_cons_cons, List.cons.injEq, true_and]
      exact ih _ _
  rw [weighted, zipped, List.sum_ofFn]

noncomputable def encodeCounts (mask : Fin 3 → ℤ) (counts : FaceMultiplicity mask) : List ℕ :=
  List.ofFn (fun i => counts (supportEquiv mask i))

theorem encodeCounts_weight (c : Cone) (mask : Fin 3 → ℤ) (counts : FaceMultiplicity mask) :
    weighted (chartPeriods c mask) (encodeCounts mask counts) =
      multiplicityWeight c mask counts := by
  rw [chartPeriods_ofFn, encodeCounts, zipWeight_ofFn, multiplicityWeight]
  exact (supportEquiv mask).sum_comp (fun k => (c.ray k).length * counts k)

noncomputable def decodeCounts (mask : Fin 3 → ℤ) (xs : List ℕ)
    (size : xs.length = (supportOrder mask).length) : FaceMultiplicity mask :=
  fun j => xs.get (Fin.cast size.symm ((supportEquiv mask).symm j))

theorem decode_encode (mask : Fin 3 → ℤ) (counts : FaceMultiplicity mask)
    (size : (encodeCounts mask counts).length = (supportOrder mask).length) :
    decodeCounts mask (encodeCounts mask counts) size = counts := by
  funext j
  simp [decodeCounts, encodeCounts, Fin.cast]

theorem encode_decode (mask : Fin 3 → ℤ) (xs : List ℕ)
    (size : xs.length = (supportOrder mask).length) :
    encodeCounts mask (decodeCounts mask xs size) = xs := by
  apply List.ext_getElem
  · simpa only [encodeCounts, List.length_ofFn] using size.symm
  · intro i h₁ h₂
    simp [encodeCounts, decodeCounts]

noncomputable def assignmentEquiv (c : Cone) (hc : c ∈ cones) (mask : Fin 3 → ℤ) (n : ℕ) :
    { counts : FaceMultiplicity mask // multiplicityWeight c mask counts = n } ≃
      ↥(rayAssignments (chartPeriods c mask) n) where
  toFun counts := ⟨encodeCounts mask counts.1,
    (mem_rayAssignments _ (chartPeriods_positive c hc mask) _ _).mpr
      ⟨by simp [encodeCounts, chartPeriods], (encodeCounts_weight c mask counts.1).trans counts.2⟩⟩
  invFun xs := by
    have properties := (mem_rayAssignments _ (chartPeriods_positive c hc mask) _ _).mp xs.2
    have size : xs.1.length = (supportOrder mask).length := by
      simpa [chartPeriods] using properties.1
    refine ⟨decodeCounts mask xs.1 size, ?_⟩
    rw [← encodeCounts_weight, encode_decode]
    exact properties.2
  left_inv counts := by
    apply Subtype.ext
    exact decode_encode mask counts.1 (by simp [encodeCounts])
  right_inv xs := by
    apply Subtype.ext
    dsimp only
    apply encode_decode

abbrev FaceSphere (u n : ℕ) (f : Finset Ray) :=
  { z : FacePoints f // candidateDistance baseDistance (u, z.1.x, z.1.y, z.1.z) = n }

noncomputable def chartContribution (u : ℕ) (c : Cone) (mask : Fin 3 → ℤ) : Series :=
  (X : Series)^(baseDistance u (c.point (supportCoordinate mask))) *
    rayProduct (chartPeriods c mask)

theorem coeff_chartContribution (pairs : PairsChecked) (u n : ℕ)
    (c : Cone) (hc : c ∈ cones) (mask : Fin 3 → ℤ) :
    coeff n (chartContribution u c mask) = (Nat.card (FaceSphere u n (coneFace c mask)) : ℚ) := by
  let start := baseDistance u (c.point (supportCoordinate mask))
  change coeff n ((X : Series)^start * rayProduct (chartPeriods c mask)) = _
  rw [coeff_shifted_rayProduct]
  by_cases enough : start ≤ n
  · rw [if_pos enough]
    have same : ∀ counts : FaceMultiplicity mask,
        start + multiplicityWeight c mask counts = n ↔
          multiplicityWeight c mask counts = n-start := by
      intro counts
      omega
    let convert := (faceShellEquiv pairs u n c hc mask).symm.trans
      ((Equiv.subtypeEquivRight same).trans (assignmentEquiv c hc mask (n-start)))
    have cardinality := Nat.card_congr convert
    rw [cardinality, Nat.card_eq_fintype_card, Fintype.card_coe]
  · rw [if_neg enough]
    have empty : IsEmpty (FaceSphere u n (coneFace c mask)) := ⟨fun z => by
      have counted := ((faceShellEquiv pairs u n c hc mask).symm z).property
      change start + _ = n at counted
      omega⟩
    have cardinality : Nat.card (FaceSphere u n (coneFace c mask)) = 0 :=
      Nat.card_eq_zero.mpr (Or.inl empty)
    rw [cardinality]
    rfl

#print axioms coeff_chartContribution
#print axioms assignmentEquiv

end A299898
