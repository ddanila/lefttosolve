import Prune
import Suffix

namespace Delacorte
open Suffix

def fillable (budget low : ℕ) (suffix : Table) (state : ℕ → ℕ → Prop)
    (key loss : ℕ) : Prop :=
  state key loss ∧ CanFill low key (budget-loss) suffix

def seatFilter (budget low : ℕ) (suffix rows : Table) : Table :=
  rows.filter fun r =>
    let need := required low (budget-r.2) suffix
    need &&& r.1 == need

/-- A seat not yet occupied was either bought in this step or remains
available at the smaller residual budget after this step. -/
theorem fill_before {budget low x y u v p : ℕ} {clear : ℕ → ℕ} {ys rest : Table}
    (keep : ∀ k, clear k &&& low = k &&& low)
    (paid : ∃ w, (y,w) ∈ ys ∧ w ≤ v) (within : u + v + p ≤ budget)
    (after : CanFill low (clear (x ||| y)) (budget-(u+v+p)) rest) :
    CanFill low x (budget-u) (ys ++ rest) := by
  intro i hi hx
  cases hy : y.testBit i with
  | true =>
    obtain ⟨w,mem,le⟩ := paid
    exact ⟨y,w,List.mem_append_left _ mem,by omega,hy⟩
  | false =>
    have h := congrArg (fun k : ℕ => k.testBit i) (keep (x ||| y))
    simp [hi,hx,hy] at h
    obtain ⟨m,c,mem,le,bit⟩ := after i hi h
    exact ⟨m,c,List.mem_append_right _ mem,by omega,bit⟩

variable {ι : Type} [Fintype ι]

theorem strict_step {budget low bytes extra : ℕ} {groups : ι → Table} {xs ys out rest : Table}
    {left right : ℕ → ℕ → Prop} {future : ι → ℕ → ℕ → Prop}
    {clear penalty : ℕ → ℕ}
    (width : low < 256^bytes) (keep : ∀ k, clear k &&& low = k &&& low)
    (prev : Covers budget
      (extendible budget low (fillable budget low (ys ++ rest) left)
        (fun i : Option ι => i.elim right future)) xs)
    (curr : Covers budget right ys)
    (next : ∀ i, Covers budget (future i) (groups i))
    (ok : checkJoin budget clear penalty xs ys out = true) :
    Covers budget (extendible budget low
      (fillable budget low rest (combine clear penalty left right)) future)
      (seatFilter budget low rest (prune budget low bytes extra groups out)) := by
  rintro _ _ ⟨⟨⟨x,u,y,v,hx,hy,disjoint,rfl,rfl⟩,fill⟩,tail⟩ within
  have before := fill_before (x := x) keep (curr y v hy (by omega)) within fill
  obtain ⟨a,mem,le⟩ := step_sound (extra := extra) width keep prev curr next ok _ _
    ⟨⟨x,u,y,v,⟨hx,before⟩,hy,disjoint,rfl,rfl⟩,tail⟩ within
  exact ⟨a,List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr (Suffix.cheaper fill le)⟩,le⟩

def singles (rents : List ℕ) : Table :=
  rents.zipIdx.map fun p => (2^p.2,p.1)

private theorem member_le {a : ℕ} {l : List ℕ} (mem : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at mem
  | cons b l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | h
    · omega
    · have := ih h
      omega

/-- At the last step each unoccupied seat is paid for in the terminal rent. -/
theorem terminal_fill {rents : List ℕ} {mask : ℕ} :
    CanFill (2^rents.length-1) mask (unused rents mask) (singles rents) := by
  intro i hi hu
  have lt : i < rents.length := by simpa using hi
  have mem : (rents[i],i) ∈ rents.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem lt)
  refine ⟨2^i,rents[i],List.mem_map.mpr ⟨_,mem,rfl⟩,?_,Nat.testBit_two_pow_self⟩
  apply member_le
  exact List.mem_map.mpr ⟨_,mem,by simp [hu]⟩

/-- A terminal certificate only needs coverage for states passing both filters. -/
theorem strict_final {budget : ℕ} {rows : Table} {rents : List ℕ}
    {state : ℕ → ℕ → Prop}
    (covered : Covers budget (extendible (ι := Empty) budget (2^rents.length-1)
      (fillable budget (2^rents.length-1) (singles rents) state)
      (fun i => nomatch i)) rows)
    (ok : checkFinal budget rents rows = true)
    {mask loss : ℕ} (h : state mask loss) : budget ≤ loss + unused rents mask := by
  by_contra! small
  have fill : CanFill (2^rents.length-1) mask (budget-loss) (singles rents) := by
    intro i hi hu
    obtain ⟨m,c,mem,le,bit⟩ := terminal_fill (rents := rents) i hi hu
    exact ⟨m,c,mem,by omega,bit⟩
  apply (not_le_of_gt small)
  apply final_sound covered ok
  refine ⟨⟨h,fill⟩,fun _ => 0,fun _ => 0,?_,?_,?_⟩
  · intro i
    cases i
  · intro i
    cases i
  · simp
    omega

-- With two seats and budget 3, seat one costs too much to leave empty.
-- The two rows leaving seat zero empty have different amounts of remaining budget.
example : seatFilter 3 3 (singles [2,4]) [(1,0),(2,1),(2,2),(3,3)] =
    [(2,1),(3,3)] := by decide +kernel

#print axioms strict_step
#print axioms strict_final
end Delacorte
