import Join
import Prefix

namespace Delacorte
open Compatible

variable {ι : Type} [Fintype ι]

/-- A relaxation of possible completions. Ignore conflicts between future
groups and any penalties that have not yet been assessed. -/
def extendible (budget low : ℕ) (partialState : ℕ → ℕ → Prop)
    (future : ι → ℕ → ℕ → Prop) (key loss : ℕ) : Prop :=
  partialState key loss ∧ ∃ mask cost : ι → ℕ,
    (∀ i, future i (mask i) (cost i)) ∧
    (∀ i, (key &&& low) &&& (mask i &&& low) = 0) ∧
    loss + ∑ i, cost i ≤ budget

def prune (budget low bytes extra : ℕ) (groups : ι → Table) (rows : Table) : Table :=
  let idx := fun i => prefixIndex extra (budget+1) (prepare budget low (groups i))
  rows.filter fun r => decide (r.2 + (∑ i, price bytes (r.1 &&& low) (idx i)) ≤ budget)

theorem prune_sound {budget low bytes extra : ℕ} {groups : ι → Table} {rows : Table}
    {partialState : ℕ → ℕ → Prop} {future : ι → ℕ → ℕ → Prop}
    (width : low < 256^bytes)
    (current : Delacorte.Covers budget partialState rows)
    (next : ∀ i, Delacorte.Covers budget (future i) (groups i)) :
    Delacorte.Covers budget (extendible budget low partialState future)
      (prune budget low bytes extra groups rows) := by
  rintro key loss ⟨state,mask,cost,h,free,small⟩ within
  obtain ⟨v,hv,le⟩ := current key loss state within
  have bound (i : ι) : cost i ≤ budget := by
    have := Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  choose w mem cheap using fun i => next i (mask i) (cost i) (h i) (bound i)
  refine ⟨v,List.mem_filter.mpr ⟨hv,decide_eq_true ?_⟩,le⟩
  have fit : key &&& low < 256^bytes := lt_of_le_of_lt Nat.and_le_right width
  exact table_survives groups (fun i => (mask i,w i)) extra low bytes (key &&& low)
    v loss 0 budget fit mem free le (by
      rw [Nat.add_zero]
      exact (Nat.add_le_add_left (Finset.sum_le_sum (fun i _ => cheap i)) loss).trans small)

/-- Move the next group out of the remaining family. Clearing settled
fields must leave the occupied seats intact. -/
theorem step_sound {budget low bytes extra : ℕ} {groups : ι → Table} {xs ys out : Table}
    {left right : ℕ → ℕ → Prop} {future : ι → ℕ → ℕ → Prop}
    {clear penalty : ℕ → ℕ}
    (width : low < 256^bytes) (keep : ∀ k, clear k &&& low = k &&& low)
    (prev : Delacorte.Covers budget
      (extendible budget low left (fun i : Option ι => i.elim right future)) xs)
    (curr : Delacorte.Covers budget right ys)
    (next : ∀ i, Delacorte.Covers budget (future i) (groups i))
    (ok : checkJoin budget clear penalty xs ys out = true) :
    Delacorte.Covers budget (extendible budget low (combine clear penalty left right) future)
      (prune budget low bytes extra groups out) := by
  rintro _ _ ⟨⟨x,u,y,v,hx,hy,disjoint,rfl,rfl⟩,mask,cost,h,free,small⟩ within
  have prior : extendible budget low left (fun i : Option ι => i.elim right future) x u := by
    refine ⟨hx,fun i => i.elim y mask,fun i => i.elim v cost,?_,?_,?_⟩
    · rintro (_|i)
      · exact hy
      · exact h i
    · rintro (_|i)
      · change (x &&& low) &&& (y &&& low) = 0
        rw [← Nat.and_assoc, Nat.and_right_comm x low y, disjoint]
        simp
      · have e := free i
        rw [keep, Nat.and_or_distrib_right, Nat.and_or_distrib_right, Nat.or_eq_zero_iff] at e
        exact e.1
    · rw [Fintype.sum_option]
      change u + (v + ∑ i, cost i) ≤ budget
      omega
  have joined := join_sound prev curr ok
  exact prune_sound width joined next _ _
    ⟨⟨x,u,y,v,prior,hy,disjoint,rfl,rfl⟩,mask,cost,h,free,small⟩ within

#print axioms step_sound
end Delacorte
