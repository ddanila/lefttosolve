import Mathlib.Data.Nat.Nth
import Mathlib.Data.Int.Basic

/-!
# OEIS A326169: mating times in Fröhlich's two-sex Langton ant

Source: https://oeis.org/A326169
The ant and egg rules and initial condition are those of A326166's
illustrations and reference implementation. Coordinates increase east
and north, and headings are numbered north, east, south, west.
An iteration is recorded once if at least one pair mates, independently
of the number of eggs laid in that iteration.
-/

namespace OMA.S_oeis_a326169

abbrev Cell := ℤ × ℤ

structure Ant where
  cell : Cell
  heading : Fin 4
  male : Bool
deriving DecidableEq, BEq

structure Colony where
  ants : List Ant
  black : List Cell
  eggs : List (Cell × ℕ)

def initial : Colony := ⟨[⟨(0, 0), 0, true⟩, ⟨(2, 0), 2, false⟩], [], []⟩

def direction (heading : Fin 4) : Cell :=
  match heading.val with
  | 0 => (0, 1)
  | 1 => (1, 0)
  | 2 => (0, -1)
  | _ => (-1, 0)

/-- All ants turn using the colors before any cell is flipped. -/
def advance (black : List Cell) (ant : Ant) : Ant :=
  let h := ant.heading + (if black.contains ant.cell then 3 else 1)
  let d := direction h
  ⟨(ant.cell.1 + d.1, ant.cell.2 + d.2), h, ant.male⟩

/-- An occupied cell flips once even if several ants depart from it. -/
def flipOccupied (black : List Cell) (ants : List Ant) : List Cell :=
  let occupied := (ants.map Ant.cell).eraseDups
  black.filter (fun c => !occupied.contains c) ++ occupied.filter (fun c => !black.contains c)

def countAt (ants : List Ant) (cell : Cell) (male : Bool) : ℕ :=
  (ants.filter (fun a => a.cell == cell && a.male == male)).length

/-- Move simultaneously, hatch at most one existing egg per empty cell,
then add one egg per disjoint opposite-sex pair at the new positions. -/
def step (s : Colony) : Colony :=
  let moved := s.ants.map (advance s.black)
  let black := flipOccupied s.black s.ants
  let occupied := (moved.map Ant.cell).eraseDups
  let hatched := s.eggs.filterMap fun (c, e) =>
    if decide (0 < e) && !occupied.contains c then some ⟨c, 0, !black.contains c⟩ else none
  let remaining := s.eggs.filterMap fun (c, e) =>
    let left := if occupied.contains c then e else e - 1
    if 0 < left then some (c, left) else none
  let newEggs := occupied.filterMap fun c =>
    let count := min (countAt moved c true) (countAt moved c false)
    let oldCount := (remaining.lookup c).getD 0
    if 0 < count + oldCount then some (c, count + oldCount) else none
  ⟨moved ++ hatched, black, remaining.filter (fun p => !occupied.contains p.1) ++ newEggs⟩

def colony : ℕ → Colony
  | 0 => initial
  | t + 1 => step (colony t)

def hasMating (s : Colony) : Bool :=
  s.ants.any fun a => a.male && s.ants.any fun b => !b.male && a.cell == b.cell

def matesAt (t : ℕ) : Prop := hasMating (colony t) = true

/-- With offset one, the n-th iteration with mating is n + 128 for n ≥ 28. -/
theorem main : ∀ n : ℕ, 28 ≤ n → Nat.nth matesAt (n - 1) = n + 128 := by
  sorry

end OMA.S_oeis_a326169
