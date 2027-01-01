import Std.Data.HashMap.Lemmas

/-!
# Executable A381003 extension and greedy search

This module only needs Lean's standard library. See Saturate and Compute
for proofs of termination bounds, correctness and minimality.
-/

namespace A381003
open Std (HashMap)

abbrev Map := HashMap Nat Nat

def get (m : Map) (i : Nat) := m.getD i 0

/-- A missing left endpoint has positive index since we include 0. -/
def Done (m : Map) (i : Nat) : Prop :=
  let v := get m i
  if i = 0 then v = 0 else
    0 < v ∧ ((i-v ∉ m ∧ i+v ∉ m) ∨
      (i-v ∈ m ∧ i+v ∈ m ∧ get m (i+v) = v + get m (i-v)))

instance (m : Map) (i) : Decidable (Done m i) := by
  unfold Done
  dsimp only
  infer_instance

def bad (m : Map) := m.keys.find? (fun i => decide (¬ Done m i))

def force (m : Map) (i : Nat) : Option Map :=
  let v := get m i
  if i = 0 ∨ v = 0 then none
  else if i-v ∈ m then
    if i+v ∈ m then none else some (m.insert (i+v) (v+get m (i-v)))
  else some (m.insert (i-v) (get m (i+v)-v))

def run : Nat → Map → Option Map
  | 0, _ => none
  | n+1, m =>
    match bad m with
    | none => some m
    | some i => (force m i).bind (run n)

/-- A linear scan. In particular we need no quadratic deduplication pass. -/
def boundList (m : Map) : List Nat → Nat
  | [] => 0
  | i :: is => max (i + 2 * get m i) (boundList m is)

def horizon (B s : Nat) :=
  let c := 8*3^(s+(4*s+4))*((4*s+6)*(3^s*B))
  c + (c+B)/2

def base (m : Map) := boundList m m.keys

def limit (m : Map) := max (base m) (horizon (base m) m.size)

def propagate (m : Map) := run (limit m + 2) m

def trial (m : Map) (i d : Nat) := propagate (m.insert i d)

/-- Number of trials including zero and the guaranteed fallback. -/
def trials (m : Map) (i : Nat) := 7 * max (limit m) i + 2 + i/2

def scan (m : Map) (i : Nat) : Nat → Nat → Map
  | _, 0 => m
  | d, n+1 =>
    match trial m i d with
    | some k => k
    | none => scan m i (d+1) n

def update (m : Map) (i : Nat) : Map :=
  if i ∈ m then m else scan m i 0 (trials m i)

def start : Map := (∅ : Map).insert 0 0

def visit (s : Map) : Nat → Map
  | 0 => s
  | n+1 => update (visit s n) n

def first (n : Nat) : List Nat :=
  (List.range n).map (get (visit start n))

end A381003
