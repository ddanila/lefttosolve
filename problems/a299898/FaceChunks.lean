import FaceTable

namespace A299898

open Coefficients OMA.S_oeis_a299898

def partialCode (cs : List FaceChart) : Code :=
  truncateZeros (sumCodes (cs.map polynomialForChart))

theorem denote_partialCode (cs : List FaceChart) :
    denote (partialCode cs) = (cs.map (denote ∘ polynomialForChart)).sum := by
  rw [partialCode, denote_truncateZeros, denote_sumCodes, List.map_map]

theorem denote_parts (cs : List FaceChart) (n : ℕ) :
    denote (partialCode cs) = denote (partialCode (cs.take n)) +
      denote (partialCode (cs.drop n)) := by
  simp only [denote_partialCode, ← List.sum_append, ← List.map_append, List.take_append_drop]

def chunkCode (i : ℕ) : Code := partialCode ((selectedCharts.drop (8*i)).take 8)

theorem checked_chunks (count : ℕ) (expected : ℕ → Code)
    (bound : selectedCharts.length ≤ 8*count)
    (values : ∀ i < count, chunkCode i = expected i) :
    denote compactCode = denote (sumCodes ((List.range count).map expected)) := by
  have iterate (start remain : ℕ)
      (limit : selectedCharts.length ≤ 8*(start+remain))
      (check : ∀ j < remain, chunkCode (start+j) = expected (start+j)) :
      denote (partialCode (selectedCharts.drop (8*start))) =
        denote (sumCodes ((List.range remain).map (fun j => expected (start+j)))) := by
    induction remain generalizing start with
    | zero =>
      have out : selectedCharts.length ≤ 8*start := by simpa using limit
      simp [List.drop_eq_nil_of_le out, partialCode, sumCodes, truncateZeros, denote]
    | succ remain ih =>
      rw [denote_parts _ 8, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, sumCodes, denote_add]
      have first := check 0 (by omega)
      simp only [Nat.add_zero] at first
      rw [show partialCode ((selectedCharts.drop (8*start)).take 8) = expected start from first]
      rw [List.drop_drop, show 8*start+8 = 8*(start+1) by omega]
      have newLimit : selectedCharts.length ≤ 8*(start+1+remain) := by omega
      have tail : ∀ j < remain, chunkCode (start+1+j) = expected (start+1+j) := by
        intro j hj
        have h := check (j+1) (by omega)
        simpa only [Nat.add_assoc, Nat.add_comm 1 j] using h
      rw [ih (start+1) newLimit tail]
      simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
  have all := iterate 0 count (by simpa using bound) (by simpa using values)
  simpa [partialCode, compactCode] using all

#print axioms checked_chunks

end A299898
