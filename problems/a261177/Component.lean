import Join

namespace Delacorte.Component

abbrev Vec := ℤ × ℤ
abbrev Placement := Vec → ℕ → ℤ → Prop

structure Bucket where
  key : Vec
  top : ℤ
  rows : Table

/-- A bucket can have an unattainable top, even when it has no rows. -/
def Represents (budget : ℕ) (p : Placement) (bs : List Bucket) : Prop :=
  ∀ a x s, p a x s → ∃ b ∈ bs, b.key = a ∧ s ≤ b.top ∧
    (b.top - s ≤ (budget : ℤ) → ∃ u, (x,u) ∈ b.rows ∧ (u : ℤ) ≤ b.top - s)

def pair (key : Vec → Vec → Vec) (charge : Vec → Vec → ℤ)
    (left right : Placement) : Placement :=
  fun k m s => ∃ a x u b y v, left a x u ∧ right b y v ∧ x &&& y = 0 ∧
    k = key a b ∧ m = x ||| y ∧ s = u + v - charge a b

def checkPair (budget : ℕ) (key : Vec → Vec → Vec) (charge : Vec → Vec → ℤ)
    (xs ys out : List Bucket) : Bool :=
  xs.all fun l => ys.all fun r => out.any fun t =>
    let gap := t.top - (l.top + r.top - charge l.key r.key)
    t.key == key l.key r.key && decide (0 ≤ gap) &&
      (decide ((budget : ℤ) < gap) ||
        checkJoin budget id (fun _ => gap.toNat) l.rows r.rows t.rows)

theorem pair_sound {budget : ℕ} {key : Vec → Vec → Vec} {charge : Vec → Vec → ℤ}
    {left right : Placement} {xs ys out : List Bucket}
    (hl : Represents budget left xs) (hr : Represents budget right ys)
    (ok : checkPair budget key charge xs ys out = true) :
    Represents budget (pair key charge left right) out := by
  rintro _ _ _ ⟨a,x,u,b,y,v,hx,hy,free,rfl,rfl,rfl⟩
  obtain ⟨l,ml,rfl,lu,lrows⟩ := hl a x u hx
  obtain ⟨r,mr,rfl,rv,rrows⟩ := hr b y v hy
  obtain ⟨t,mt,ht⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp ok l ml) r mr)
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.or_eq_true] at ht
  obtain ⟨⟨same,nonneg⟩,test⟩ := ht
  refine ⟨t,mt,same,by omega,?_⟩
  intro small
  rcases test with high | checked
  · omega
  obtain ⟨i,mi,li⟩ := lrows (by omega)
  obtain ⟨j,mj,rj⟩ := rrows (by omega)
  have hits := List.all_eq_true.mp (List.all_eq_true.mp checked (x,i) mi) (y,j) mj
  simp [free] at hits
  rcases hits with (overB | overB) | ⟨z,mz,le⟩
  · omega
  · omega
  exact ⟨z,mz,by omega⟩

/-- Cells retain their original bit positions even after symmetry filtering. -/
structure Cell where
  pos : Vec
  index : ℕ
  rent : ℤ

def norm (a : Vec) : ℤ := a.1 * a.1 + a.2 * a.2

def leaf (cells : List Cell) (tag weight : ℕ) : Placement :=
  fun a x s => ∃ c ∈ cells, a = c.pos ∧ x = tag <<< c.index ∧
    s = weight * norm c.pos - c.rent

def initial (cells : List Cell) (tag weight : ℕ) : List Bucket :=
  cells.map fun c => ⟨c.pos,weight * norm c.pos - c.rent,[(tag <<< c.index,0)]⟩

theorem leaf_sound (budget : ℕ) (cells : List Cell) (tag weight : ℕ) :
    Represents budget (leaf cells tag weight) (initial cells tag weight) := by
  rintro _ _ _ ⟨c,mc,rfl,rfl,rfl⟩
  exact ⟨_,List.mem_map.mpr ⟨c,mc,rfl⟩,rfl,le_rfl,fun _ => ⟨0,by simp,by simp⟩⟩

def unitState : Placement := fun a m s => a = (0,0) ∧ m = 0 ∧ s = 0

def unitTable : List Bucket := [⟨(0,0),0,[(0,0)]⟩]

theorem unit_sound (budget : ℕ) : Represents budget unitState unitTable := by
  rintro _ _ _ ⟨rfl,rfl,rfl⟩
  exact ⟨⟨(0,0),0,[(0,0)]⟩,by simp [unitTable],rfl,le_rfl,fun _ => ⟨0,by simp,by simp⟩⟩

/-- Collapse vectors by pairing with the empty placement and a constant key. -/
theorem close_sound {budget : ℕ} {p : Placement} {bs : List Bucket}
    {top : ℤ} {rows : Table} {fee : Vec → ℤ}
    (input : Represents budget p bs)
    (ok : checkPair budget (fun _ _ => (0,0)) (fun a _ => fee a)
      bs unitTable [⟨(0,0),top,rows⟩] = true) :
    (∀ a x s, p a x s → s - fee a ≤ top) ∧
    Covers budget (fun m loss => ∃ a s, p a m s ∧ (loss : ℤ) = top - (s - fee a)) rows := by
  have bound (a x s) (h : p a x s) :=
    pair_sound input (unit_sound budget) ok (0,0) x (s - fee a)
      ⟨a,x,s,(0,0),0,0,h,⟨rfl,rfl,rfl⟩,by simp,rfl,by simp,by simp⟩
  constructor
  · intro a x s h
    obtain ⟨b,mem,_,le,_⟩ := bound a x s h
    obtain rfl := List.mem_singleton.mp mem
    exact le
  · rintro m loss ⟨a,s,h,eq⟩ small
    obtain ⟨b,mem,_,_,cover⟩ := bound a m s h
    obtain rfl := List.mem_singleton.mp mem
    simp only at cover
    obtain ⟨w,mw,le⟩ := cover (by omega)
    exact ⟨w,mw,by omega⟩

-- Both labels can choose the same two cells. The relaxed maximum is -2,
-- but both collision-free placements have score -4 and the same mask.
private def sample := initial [⟨(1,1),0,3⟩,⟨(-1,1),1,5⟩] 1 1

example : checkPair 2 (fun _ _ => (0,0)) (fun _ _ => 0) sample sample
    [⟨(0,0),-2,[(3,2)]⟩] = true := by decide +kernel

example : checkPair 2 (fun _ _ => (0,0)) (fun _ _ => 0) sample sample
    [⟨(0,0),-2,[]⟩] = false := by decide +kernel

example : checkPair 1 (fun _ _ => (0,0)) (fun _ _ => 0) sample sample
    [⟨(0,0),-2,[]⟩] = true := by decide +kernel

#print axioms leaf_sound
#print axioms close_sound
end Delacorte.Component
