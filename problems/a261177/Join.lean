import Mathlib

/-! Mask joins and the terminal rent check for the Delacorte search in seats.py. -/
namespace Delacorte

abbrev Table := List (ℕ × ℕ)

/-- Every feasible mask with loss within budget has a row at least as good.
A relaxation can contain extra rows, including impossible placements. -/
def Covers (budget : ℕ) (feasible : ℕ → ℕ → Prop) (rows : Table) : Prop :=
  ∀ mask loss, feasible mask loss → loss ≤ budget →
    ∃ v, (mask,v) ∈ rows ∧ v ≤ loss

/-- After charging a penalty, forget the settled fields of the packed mask. -/
def combine (clear penalty : ℕ → ℕ) (left right : ℕ → ℕ → Prop)
    (mask loss : ℕ) : Prop :=
  ∃ x u y v, left x u ∧ right y v ∧ x &&& y = 0 ∧
    mask = clear (x ||| y) ∧ loss = u + v + penalty (x ||| y)

def checkJoin (budget : ℕ) (clear penalty : ℕ → ℕ) (xs ys out : Table) : Bool :=
  xs.all fun x => ys.all fun y =>
    let k := x.1 ||| y.1
    let loss := x.2 + y.2 + penalty k
    x.1 &&& y.1 != 0 || budget < x.2 + y.2 || budget < loss ||
      out.any (fun z => z.1 == clear k && z.2 ≤ loss)

theorem join_append {b : ℕ} {c p : ℕ → ℕ} {x y r out : Table}
    (hx : checkJoin b c p x r out = true) (hy : checkJoin b c p y r out = true) :
    checkJoin b c p (x ++ y) r out = true := by
  unfold checkJoin at *
  rw [List.all_append,hx,hy]
  rfl

theorem join_sound {budget : ℕ} {clear penalty : ℕ → ℕ}
    {left right : ℕ → ℕ → Prop} {xs ys out : Table}
    (l : Covers budget left xs) (r : Covers budget right ys)
    (ok : checkJoin budget clear penalty xs ys out = true) :
    Covers budget (combine clear penalty left right) out := by
  rintro _ _ ⟨x,u,y,v,hx,hy,disjoint,rfl,rfl⟩ small
  obtain ⟨a,ma,la⟩ := l x u hx (by omega)
  obtain ⟨b,mb,lb⟩ := r y v hy (by omega)
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok (x,a) ma) (y,b) mb
  have within : ¬budget < a + b + penalty (x ||| y) := by omega
  have cheap : ¬budget < a + b := by omega
  simp [disjoint,cheap,within] at h
  obtain ⟨w,mem,bound⟩ := h
  exact ⟨w,mem,by omega⟩

def unused (rents : List ℕ) (mask : ℕ) : ℕ :=
  (rents.zipIdx.map fun p => if mask.testBit p.2 then 0 else p.1).sum

def checkFinal (budget : ℕ) (rents : List ℕ) (rows : Table) : Bool :=
  rows.all fun p => budget ≤ p.2 + unused rents p.1

theorem final_sound {budget : ℕ} {feasible : ℕ → ℕ → Prop} {rows : Table}
    {rents : List ℕ} (covered : Covers budget feasible rows)
    (ok : checkFinal budget rents rows = true) {mask loss : ℕ}
    (h : feasible mask loss) : budget ≤ loss + unused rents mask := by
  by_cases small : loss ≤ budget
  · obtain ⟨v,mem,le⟩ := covered _ _ h small
    have result : budget ≤ v + unused rents mask := of_decide_eq_true
      (List.all_eq_true.mp ok (mask,v) mem)
    omega
  · omega

#print axioms join_sound
#print axioms final_sound
end Delacorte

namespace Delacorte

/-- An empty output certificate rules out every placement within budget. -/
theorem no_join {budget : ℕ} {clear penalty : ℕ → ℕ}
    {left right : ℕ → ℕ → Prop} {xs ys : Table}
    (l : Covers budget left xs) (r : Covers budget right ys)
    (ok : checkJoin budget clear penalty xs ys [] = true)
    {mask loss : ℕ} (h : combine clear penalty left right mask loss) :
    budget < loss := by
  by_contra! small
  obtain ⟨_,mem,_⟩ := join_sound l r ok _ _ h small
  simp at mem

-- Two ways to occupy seats 0 and 1. Only the cheaper loss must survive.
example : checkJoin 10 id (fun _ => 1) [(1,3),(2,5)] [(1,2),(2,1)] [(3,5)] = true := by
  decide +kernel

example : checkJoin 10 id (fun _ => 1) [(1,3),(2,5)] [(1,2),(2,1)] [(3,6)] = false := by
  decide +kernel

end Delacorte

namespace Delacorte

/-- At the final join the only remaining divisor is 2. On sides 7
and 8 it has 24 and 32 multiples, so no parity correction is due. -/
def evenPenalty (n shift mask : ℕ) : ℕ :=
  let bits := mask >>> shift
  let selected := (List.range (n*n)).filter fun k => bits.testBit k
  let x := (selected.map fun k => (2 * (k / n) : ℕ)).sum
  let y := (selected.map fun k => (2 * (k % n) : ℕ)).sum
  let center := selected.length * (n-1)
  Nat.dist x center ^ 2 + Nat.dist y center ^ 2

def clearHigh (n mask : ℕ) : ℕ := mask % (2^(n*n))

end Delacorte
