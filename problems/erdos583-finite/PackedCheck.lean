import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic

namespace Erdos583Finite

private def decodeChar (c : Char) : Nat :=
  let n := c.toNat
  if n ≥ 97 then n - 71
  else if n ≥ 65 then n - 65
  else if n ≥ 48 then n + 4
  else if n = 43 then 62 else 63

private def splitPaths : List Nat → List Nat → List (List Nat)
  | [], current => if current.isEmpty then [] else [current.reverse]
  | x :: xs, current =>
    if x < 6 then splitPaths xs (x :: current)
    else if current.isEmpty then splitPaths xs []
    else current.reverse :: splitPaths xs []

def decodePaths (row : List Char) : List (List Nat) :=
  splitPaths (row.flatMap fun c => let n := decodeChar c; [n % 8, n / 8]) []

def possibleEdges (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun u => (List.range n).filterMap fun v =>
    if u < v then some (u, v) else none

def graphEdges (n mask : Nat) : List (Nat × Nat) :=
  ((possibleEdges n).zipIdx).filterMap fun (edge, i) =>
    if mask.testBit i then some edge else none

def vertexListEdges : List Nat → List (Nat × Nat)
  | u :: v :: rest => (min u v, max u v) :: vertexListEdges (v :: rest)
  | _ => []

def reachStep (edges : List (Nat × Nat)) (reached : List Nat) : List Nat :=
  edges.foldl (fun acc (u, v) =>
    if reached.contains u && !acc.contains v then v :: acc
    else if reached.contains v && !acc.contains u then u :: acc
    else acc) reached

def connectedMask (n : Nat) (edges : List (Nat × Nat)) : Bool :=
  let reached := (reachStep edges)^[n] [0]
  (List.range n).all reached.contains

def checkRow (n mask : Nat) (row : List Char) : Bool :=
  let edges := graphEdges n mask
  let paths := decodePaths row
  if paths.isEmpty then !connectedMask n edges
  else
    let used := paths.flatMap vertexListEdges
    paths.length ≤ n / 2 &&
    paths.all (fun path => 2 ≤ path.length && path.all (· < n) && decide path.Nodup) &&
    used.length == edges.length && edges.all used.contains

def checkBlock (n offset : Nat) (data : String) : Bool :=
  let chars := data.toList
  chars.length % 10 == 0 &&
    (List.range (chars.length / 10)).all fun i =>
      checkRow n (offset + i) ((chars.drop (10 * i)).take 10)

/-- A positive row with a nonempty witness lists every graph edge exactly once. -/
theorem checkRow_edges {n mask : Nat} {row : List Char}
    (checked : checkRow n mask row = true)
    (nonempty : (decodePaths row).isEmpty = false)
    (unique : (graphEdges n mask).Nodup) :
    (decodePaths row).length ≤ n / 2 ∧
    (∀ path ∈ decodePaths row, 2 ≤ path.length ∧ (∀ v ∈ path, v < n) ∧ path.Nodup) ∧
    ((decodePaths row).flatMap vertexListEdges).Perm (graphEdges n mask) := by
  simp only [checkRow, nonempty, Bool.false_eq_true, if_false, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at checked
  obtain ⟨⟨⟨count, valid⟩, length⟩, cover⟩ := checked
  refine ⟨count, ?_, ?_⟩
  · intro path hp
    obtain ⟨⟨size, bounds⟩, distinct⟩ := valid path hp
    exact ⟨size, bounds, distinct⟩
  · obtain ⟨l, perm, sublist⟩ := List.subperm_iff.mp (unique.subperm cover)
    have equal : (graphEdges n mask).length = l.length := length.symm.trans perm.length_eq.symm
    rw [sublist.eq_of_length equal]
    exact perm.symm

/-- An accepted block verifies each of its fixed-width rows. -/
theorem checkBlock_row {n offset i : Nat} {data : String}
    (checked : checkBlock n offset data = true) (index : i < data.toList.length / 10) :
    checkRow n (offset + i) ((data.toList.drop (10 * i)).take 10) = true := by
  simp only [checkBlock, Bool.and_eq_true, List.all_eq_true] at checked
  exact checked.2 _ (List.mem_range.mpr index)

end Erdos583Finite
