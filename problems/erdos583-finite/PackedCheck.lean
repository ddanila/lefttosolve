import Mathlib.Data.Nat.BinaryRec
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

def rowDigits (row : List Char) : List Nat :=
  row.flatMap fun c => let n := decodeChar c; [n % 8, n / 8]

/-- Decode base-eight digits with a leading 1 as the end marker. -/
def unpackNumber : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, value =>
    if value ≤ 1 then [] else value % 8 :: unpackNumber fuel (value / 8)

def decodePaths (row : List Nat) : List (List Nat) := splitPaths row []

def possibleEdges (n : Nat) : List (Nat × Nat) :=
  ((List.range n).product (List.range n)).filter fun (u, v) => u < v

def graphEdges (n mask : Nat) : List (Nat × Nat) :=
  (((possibleEdges n).zipIdx).filter fun entry => mask.testBit entry.2).map Prod.fst

def encodeGraph (n : Nat) (adj : Nat × Nat → Bool) : Nat :=
  ((possibleEdges n).map adj).foldr Nat.bit 0

private theorem encode_bits (bits : List Bool) (i : Nat) :
    (bits.foldr Nat.bit 0).testBit i = bits[i]?.getD false := by
  induction bits generalizing i with
  | nil => simp
  | cons b bits ih =>
    cases i with
    | zero => simp
    | succ i => simp [Nat.testBit_succ, Nat.bit_div_two, ih]

theorem encodeGraph_bound (n : Nat) (adj : Nat × Nat → Bool) :
    encodeGraph n adj < 2 ^ (possibleEdges n).length := by
  have bound (bits : List Bool) : bits.foldr Nat.bit 0 < 2 ^ bits.length := by
    induction bits with
    | nil => decide
    | cons b bits ih => simpa only [List.foldr_cons, List.length_cons,
        Nat.bit_lt_two_pow_succ_iff] using ih
  simpa [encodeGraph] using bound ((possibleEdges n).map adj)

theorem mem_graphEdges_encode (n : Nat) (adj : Nat × Nat → Bool) (e : Nat × Nat) :
    e ∈ graphEdges n (encodeGraph n adj) ↔ e ∈ possibleEdges n ∧ adj e = true := by
  constructor
  · intro h
    obtain ⟨⟨edge, i⟩, hi, rfl⟩ := List.mem_map.mp h
    obtain ⟨hm, bit⟩ := List.mem_filter.mp hi
    have lookup := List.mk_mem_zipIdx_iff_getElem?.mp hm
    simp [encodeGraph, encode_bits, List.getElem?_map, lookup] at bit
    exact ⟨List.mem_iff_getElem?.mpr ⟨i, lookup⟩, bit⟩
  · rintro ⟨hm, adjTrue⟩
    obtain ⟨i, lookup⟩ := List.mem_iff_getElem?.mp hm
    refine List.mem_map.mpr ⟨(e, i), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact List.mk_mem_zipIdx_iff_getElem?.mpr lookup
    · simp [encodeGraph, encode_bits, List.getElem?_map, lookup, adjTrue]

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

def isCutRow (row : List Nat) : Bool :=
  row.head?.any (· == 6)

def decodeCut (row : List Nat) : List Nat := row.filter (· < 6)

def checkCut (n : Nat) (edges : List (Nat × Nat)) (cut : List Nat) : Bool :=
  (List.range n).any cut.contains &&
    (List.range n).any (fun v => !cut.contains v) &&
    edges.all (fun (u, v) => cut.contains u == cut.contains v)

def checkRow (n mask : Nat) (row : List Nat) : Bool :=
  let edges := graphEdges n mask
  if isCutRow row then checkCut n edges (decodeCut row)
  else
    let paths := decodePaths row
    let used := paths.flatMap vertexListEdges
    !paths.isEmpty && paths.length ≤ n / 2 &&
    paths.all (fun path => 2 ≤ path.length && path.all (· < n) && decide path.Nodup) &&
    used.length == edges.length && edges.all used.contains

def checkRows (n offset : Nat) : Nat → List Char → Bool
  | 0, _ => true
  | count + 1, chars =>
    checkRow n offset (rowDigits (chars.take 10)) &&
      checkRows n (offset + 1) count (chars.drop 10)

def checkBlock (n offset : Nat) (data : String) : Bool :=
  let chars := data.toList
  chars.length % 10 == 0 && checkRows n offset (chars.length / 10) chars

/-- A positive row with a path witness lists every graph edge exactly once. -/
theorem checkRow_edges {n mask : Nat} {row : List Nat}
    (checked : checkRow n mask row = true)
    (pathRow : isCutRow row = false) :
    (decodePaths row).length ≤ n / 2 ∧
    (∀ path ∈ decodePaths row, 2 ≤ path.length ∧ (∀ v ∈ path, v < n) ∧ path.Nodup) ∧
    ((decodePaths row).flatMap vertexListEdges).Perm (graphEdges n mask) := by
  simp only [checkRow, pathRow, Bool.false_eq_true, if_false, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at checked
  obtain ⟨⟨⟨⟨_, count⟩, valid⟩, length⟩, cover⟩ := checked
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
    checkRow n (offset + i) (rowDigits ((chars.drop (10 * i)).take 10)) = true := by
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
    checkRow n (offset + i) (rowDigits ((data.toList.drop (10 * i)).take 10)) = true := by
  simp only [checkBlock, Bool.and_eq_true] at checked
  exact checkRows_row checked.2 index

end Erdos583Finite
