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
  ((List.range n).product (List.range n)).filter fun (u, v) => u < v

def graphEdges (n mask : Nat) : List (Nat × Nat) :=
  (((possibleEdges n).zipIdx).filter fun entry => mask.testBit entry.2).map Prod.fst

theorem graphEdges_nodup (n mask : Nat) : (graphEdges n mask).Nodup := by
  have unique : (possibleEdges n).Nodup :=
    (List.nodup_range.product List.nodup_range).filter _
  unfold graphEdges
  apply List.Sublist.nodup (List.filter_sublist.map Prod.fst)
  simpa only [List.zipIdx_map_fst] using unique

def vertexListEdges : List Nat → List (Nat × Nat)
  | u :: v :: rest => (min u v, max u v) :: vertexListEdges (v :: rest)
  | _ => []

/-- The order-independent adjacency test on encoded edges supplies a path chain. -/
theorem chain_of_vertexListEdges {R : Nat → Nat → Prop}
    (symm : ∀ {u v}, R u v → R v u) (path : List Nat)
    (valid : ∀ e ∈ vertexListEdges path, R e.1 e.2) : path.IsChain R := by
  induction path with
  | nil => exact List.IsChain.nil
  | cons u tail ih =>
    cases tail with
    | nil => exact List.IsChain.singleton u
    | cons v rest =>
      simp only [vertexListEdges, List.mem_cons] at valid
      apply List.isChain_cons_cons.mpr
      refine ⟨?_, ih (fun e he => valid e (Or.inr he))⟩
      have edge := valid _ (Or.inl rfl)
      by_cases h : u ≤ v
      · simpa [min_eq_left h, max_eq_right h] using edge
      · have hv : v ≤ u := (Nat.le_of_lt (Nat.lt_of_not_ge h))
        exact symm (by simpa [min_eq_right hv, max_eq_left hv] using edge)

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

def checkRows (n offset : Nat) : Nat → List Char → Bool
  | 0, _ => true
  | count + 1, chars =>
    checkRow n offset (chars.take 10) &&
      checkRows n (offset + 1) count (chars.drop 10)

def checkBlock (n offset : Nat) (data : String) : Bool :=
  let chars := data.toList
  chars.length % 10 == 0 && checkRows n offset (chars.length / 10) chars

/-- A positive row with a nonempty witness lists every graph edge exactly once. -/
theorem checkRow_edges {n mask : Nat} {row : List Char}
    (checked : checkRow n mask row = true)
    (nonempty : (decodePaths row).isEmpty = false) :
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
  · obtain ⟨l, perm, sublist⟩ := List.subperm_iff.mp ((graphEdges_nodup n mask).subperm cover)
    have equal : (graphEdges n mask).length = l.length := length.symm.trans perm.length_eq.symm
    rw [sublist.eq_of_length equal]
    exact perm.symm

private theorem checkRows_row {n offset count i : Nat} {chars : List Char}
    (checked : checkRows n offset count chars = true) (index : i < count) :
    checkRow n (offset + i) ((chars.drop (10 * i)).take 10) = true := by
  induction count generalizing offset i chars with
  | zero => omega
  | succ count ih =>
    simp only [checkRows, Bool.and_eq_true] at checked
    cases i with
    | zero => simpa using checked.1
    | succ i =>
      have step := ih checked.2 (show i < count by omega)
      rw [List.drop_drop] at step
      simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using step

/-- An accepted block verifies each of its fixed-width rows. -/
theorem checkBlock_row {n offset i : Nat} {data : String}
    (checked : checkBlock n offset data = true) (index : i < data.toList.length / 10) :
    checkRow n (offset + i) ((data.toList.drop (10 * i)).take 10) = true := by
  simp only [checkBlock, Bool.and_eq_true] at checked
  exact checkRows_row checked.2 index

end Erdos583Finite
