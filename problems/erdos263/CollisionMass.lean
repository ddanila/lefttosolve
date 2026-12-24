import OriginCancellation

/-! Multiplicity in a joint equal-size, shifted subset-sum fibre. -/
namespace CollisionMass263
open Finset

def Same (X : ℕ → ℕ) (d : ℕ) (s t : Finset ℕ) : Prop :=
  s.card = t.card ∧ ∀ k < d, ∑ i ∈ s, X (i+k) = ∑ i ∈ t, X (i+k)

theorem mass {X : ℕ → ℕ} {d B : ℕ} {t : Finset ℕ}
    (bound : ∀ i ∈ t, ∀ k < d, X (i+k) ≤ B) :
    ∃ F : Finset (Finset ℕ), (∀ u ∈ F, u ⊆ t) ∧
      (∀ u ∈ F, ∀ v ∈ F, Same X d u v) ∧
      2^t.card ≤ F.card*((t.card+1)*(t.card*B+1)^d) := by
  classical
  let code (u : Finset ℕ) : ℕ × (Fin d → ℕ) :=
    (u.card, fun k => ∑ j ∈ u, X (j+k.val))
  let boxes := (range (t.card+1)) ×ˢ
    Fintype.piFinset (fun _ : Fin d => range (t.card*B+1))
  have maps (u : Finset ℕ) (mem : u ∈ t.powerset) : code u ∈ boxes := by
    have sub := mem_powerset.mp mem
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_card sub)),?_⟩
    apply Fintype.mem_piFinset.mpr
    intro k
    apply mem_range.mpr
    exact Nat.lt_succ_of_le ((sum_le_card_nsmul _ _ B
      (fun i l => bound i (sub l) _ k.isLt)).trans
        (by simpa using Nat.mul_le_mul_right B (card_le_card sub)))
  let fibre (x : ℕ × (Fin d → ℕ)) := t.powerset.filter fun u => code u = x
  obtain ⟨x,_,big⟩ := exists_max_image boxes (fun y => (fibre y).card)
    ⟨_,maps ∅ (mem_powerset.mpr (empty_subset _))⟩
  refine ⟨fibre x,fun _ l => mem_powerset.mp (mem_filter.mp l).1,?_,?_⟩
  · intro u hu v hv
    have eq := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    exact ⟨congrArg Prod.fst eq,fun k h => congrArg (fun z => z.2 ⟨k,h⟩) eq⟩
  · have total := sum_card_fiberwise_eq_card_filter t.powerset boxes code
    rw [filter_true_of_mem maps,card_powerset] at total
    have e : boxes.card = (t.card+1)*(t.card*B+1)^d := by
      simp [boxes,Fintype.card_piFinset]
    rw [← total,← e,mul_comm]
    exact sum_le_card_nsmul boxes (fun y => (fibre y).card) _ big

#print axioms mass
end CollisionMass263
