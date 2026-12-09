import Mathlib.Data.List.Sort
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
    paths.length ≤ n / 2 &&
    paths.all (fun path => 2 ≤ path.length && path.all (· < n) && decide path.Nodup) &&
    (paths.flatMap vertexListEdges).mergeSort
      (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)) == edges

def checkBlock (n offset : Nat) (data : String) : Bool :=
  let chars := data.toList
  chars.length % 10 == 0 &&
    (List.range (chars.length / 10)).all fun i =>
      checkRow n (offset + i) ((chars.drop (10 * i)).take 10)

end Erdos583Finite
