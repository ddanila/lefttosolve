import OMAReductions.R_Erdos583_erdos_583_R3_H2_R1
import CertificateBridge

/-! The finite Erdős 583 hypothesis from a table of checked graph witnesses. -/

namespace Erdos583Finite

/-- The finite upstream hypothesis follows from a verified row for each in-range mask. -/
theorem finiteBase
    (table : ∀ n : Nat, 0 < n → n ≤ 6 → Even n → ∀ mask : Nat,
      mask < 2 ^ (possibleEdges n).length → ∃ row : List Char, checkRow n mask row = true) :
    OMA.R_Erdos583_erdos_583_R3_H2_R1.H1 := by
  intro n hn G connected even _
  obtain ⟨v⟩ := connected.nonempty
  have positive : 0 < n := Nat.zero_lt_of_lt v.isLt
  have maskBound : maskOf G < 2 ^ (possibleEdges n).length :=
    encodeGraph_bound _ _
  obtain ⟨row, checked⟩ := table n positive hn even (maskOf G) maskBound
  obtain ⟨D, paths, disjoint, cover, count⟩ :=
    liftCheckedRow G row checked (connected_row_is_path connected row checked)
  refine ⟨D, ?_, ⟨disjoint, cover⟩, count.trans ?_⟩
  · intro H hH
    obtain ⟨u, w, p, simple, hp⟩ := paths H hH
    exact ⟨u, w, p, simple, hp.symm⟩
  · interval_cases n <;> norm_num

end Erdos583Finite
