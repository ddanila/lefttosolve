import Lean

/-! Cyclic version of the packed frontier in open-math-agents PR #200013.
Six bits per lane for residues modulo five. This is a feasibility test. -/
namespace CyclicBand

def ones (w : Nat) := ((1 <<< (6 * 2^(2*w))) - 1) / 63
def tile (x n : Nat) : Nat → Nat
  | 0 => x
  | k+1 =>
    let h := tile x n k
    h ||| (h <<< (n <<< k))

def mask (w i : Nat) :=
  let n := 6 * 2^i
  tile (((1 <<< n) - 1) <<< n) (2*n) (2*w-(i+1))

structure Pass where
  low : Nat
  high : Nat
  shift : Nat
  moves : List (Nat × Nat)

def pass (w i : Nat) : Pass :=
  let high := mask w i
  let moves := (List.range (w-1)).map fun j =>
    let k := (i+w+j+1) % (2*w)
    (mask w k, 6 * 2^k)
  ⟨63 * ones w - high, high, 6 * 2^i, moves⟩

def subIf (u x d : Nat) :=
  x - d * (((x + (32-d)*u) &&& (32*u)) >>> 5)

def reduce (u x : Nat) :=
  subIf u (subIf u ((x &&& (15*u)) + ((x >>> 4) &&& (3*u))) 10) 5

def update (u x : Nat) (p : Pass) :=
  let lo := x &&& p.low
  let base := (lo <<< p.shift) ||| ((x &&& p.high) >>> p.shift)
  reduce u (p.moves.foldl (fun s m => s + ((lo &&& m.1) >>> m.2)) base)

def cycleSteps (w : Nat) :=
  (List.range w).map fun i => (pass w (w-1-i), pass w (2*w-1-i))

def run (w count : Nat) : Nat × List Nat :=
  let u := ones w
  let layout := cycleSteps w
  (List.range count).foldl (fun x _ =>
    layout.foldl (fun y p =>
      let z := update u (update u y.1 p.1) p.2
      (z, z % 64 :: y.2)) x) (1, [])

/-- At most ten terms contribute, each between zero and four. -/
theorem lane_reduction : ∀ x : Fin 41, reduce 1 x.val = x.val % 5 := by
  decide +kernel

/-- Encode the published residues for n = 1 through 50, earliest first. -/
def reference : List Nat := [0, 1, 2, 4, 4, 0, 4, 3, 1, 1, 0, 0, 1, 4, 3, 2, 2, 3, 1, 0, 2, 2, 3, 4, 3, 4, 4, 3, 3, 2, 1, 0, 4, 2, 2, 0, 1, 0, 3, 1, 2, 2, 1, 0, 0, 4, 4, 1, 3, 0]

set_option maxHeartbeats 0 in
theorem prefix_check : (run 10 5).2.reverse = reference := by
  decide +kernel

end CyclicBand
