import OMAReductions.R_oeis_a300362_R1
import Mathlib

/-!
Explicit seed representations and pairs of distinct representations
at the first multiples of four of the eight isolated positive exceptions.
For each tuple the two square roots and the half of w are supplied.
-/

open OMA.S_oeis_a300362 OMA.R_oeis_a300362_R1

theorem OMA.solution : OMA.R_oeis_a300362_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    apply (Set.ncard_pos (finite_reps _)).mpr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(0, 0, 0, 0), ⟨by decide, ⟨0,rfl⟩, by decide, ⟨0,rfl⟩, ⟨0,rfl⟩⟩⟩
    · exact ⟨(1, 4, 4, 4), ⟨by decide, ⟨3,rfl⟩, by decide, ⟨2,rfl⟩, ⟨2,rfl⟩⟩⟩
    · exact ⟨(9, 0, 0, 0), ⟨by decide, ⟨3,rfl⟩, by decide, ⟨0,rfl⟩, ⟨0,rfl⟩⟩⟩
    · exact ⟨(4, 6, 12, 0), ⟨by decide, ⟨4,rfl⟩, by decide, ⟨2,rfl⟩, ⟨0,rfl⟩⟩⟩
    · exact ⟨(2, 17, 8, 2), ⟨by decide, ⟨6,rfl⟩, by decide, ⟨2,rfl⟩, ⟨1,rfl⟩⟩⟩
    · exact ⟨(4, 0, 12, 18), ⟨by decide, ⟨2,rfl⟩, by decide, ⟨4,rfl⟩, ⟨9,rfl⟩⟩⟩
    · exact ⟨(8, 4, 20, 14), ⟨by decide, ⟨4,rfl⟩, by decide, ⟨4,rfl⟩, ⟨7,rfl⟩⟩⟩
    · exact ⟨(4, 16, 28, 10), ⟨by decide, ⟨6,rfl⟩, by decide, ⟨4,rfl⟩, ⟨5,rfl⟩⟩⟩
    · exact ⟨(38, 13, 8, 2), ⟨by decide, ⟨8,rfl⟩, by decide, ⟨2,rfl⟩, ⟨1,rfl⟩⟩⟩
  · intro n hn
    apply (Set.ncard_pos (finite_reps _)).mpr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(1, 0, 0, 0), ⟨by decide, ⟨1,rfl⟩, by decide, ⟨0,rfl⟩, ⟨0,rfl⟩⟩⟩
    · exact ⟨(0, 2, 0, 0), ⟨by decide, ⟨2,rfl⟩, by decide, ⟨0,rfl⟩, ⟨0,rfl⟩⟩⟩
    · exact ⟨(0, 0, 3, 0), ⟨by decide, ⟨0,rfl⟩, by decide, ⟨1,rfl⟩, ⟨0,rfl⟩⟩⟩
    · exact ⟨(4, 0, 3, 0), ⟨by decide, ⟨2,rfl⟩, by decide, ⟨1,rfl⟩, ⟨0,rfl⟩⟩⟩
    · exact ⟨(0, 8, 0, 6), ⟨by decide, ⟨4,rfl⟩, by decide, ⟨2,rfl⟩, ⟨3,rfl⟩⟩⟩
    · exact ⟨(2, 7, 8, 2), ⟨by decide, ⟨4,rfl⟩, by decide, ⟨2,rfl⟩, ⟨1,rfl⟩⟩⟩
    · exact ⟨(4, 0, 3, 12), ⟨by decide, ⟨2,rfl⟩, by decide, ⟨3,rfl⟩, ⟨6,rfl⟩⟩⟩
    · exact ⟨(9, 0, 12, 0), ⟨by decide, ⟨3,rfl⟩, by decide, ⟨2,rfl⟩, ⟨0,rfl⟩⟩⟩
  · intro n hn
    apply (Set.one_lt_ncard (finite_reps _)).mpr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(0, 8, 24, 12), ⟨by decide, ⟨4,rfl⟩, by decide, ⟨4,rfl⟩, ⟨6,rfl⟩⟩,
        (4, 16, 16, 16), ⟨by decide, ⟨6,rfl⟩, by decide, ⟨4,rfl⟩, ⟨8,rfl⟩⟩, by decide⟩
    · exact ⟨(36, 0, 0, 0), ⟨by decide, ⟨6,rfl⟩, by decide, ⟨0,rfl⟩, ⟨0,rfl⟩⟩,
        (16, 24, 8, 20), ⟨by decide, ⟨8,rfl⟩, by decide, ⟨4,rfl⟩, ⟨10,rfl⟩⟩, by decide⟩
    · exact ⟨(16, 24, 48, 0), ⟨by decide, ⟨8,rfl⟩, by decide, ⟨4,rfl⟩, ⟨0,rfl⟩⟩,
        (28, 4, 20, 44), ⟨by decide, ⟨6,rfl⟩, by decide, ⟨6,rfl⟩, ⟨22,rfl⟩⟩, by decide⟩
    · exact ⟨(32, 56, 40, 4), ⟨by decide, ⟨12,rfl⟩, by decide, ⟨4,rfl⟩, ⟨2,rfl⟩⟩,
        (8, 68, 32, 8), ⟨by decide, ⟨12,rfl⟩, by decide, ⟨4,rfl⟩, ⟨4,rfl⟩⟩, by decide⟩
    · exact ⟨(44, 76, 4, 4), ⟨by decide, ⟨14,rfl⟩, by decide, ⟨2,rfl⟩, ⟨2,rfl⟩⟩,
        (44, 28, 68, 20), ⟨by decide, ⟨10,rfl⟩, by decide, ⟨6,rfl⟩, ⟨10,rfl⟩⟩, by decide⟩
    · exact ⟨(28, 4, 100, 4), ⟨by decide, ⟨6,rfl⟩, by decide, ⟨6,rfl⟩, ⟨2,rfl⟩⟩,
        (60, 68, 36, 36), ⟨by decide, ⟨14,rfl⟩, by decide, ⟨6,rfl⟩, ⟨18,rfl⟩⟩, by decide⟩
    · exact ⟨(92, 4, 100, 4), ⟨by decide, ⟨10,rfl⟩, by decide, ⟨6,rfl⟩, ⟨2,rfl⟩⟩,
        (16, 64, 112, 40), ⟨by decide, ⟨12,rfl⟩, by decide, ⟨8,rfl⟩, ⟨20,rfl⟩⟩, by decide⟩
    · exact ⟨(152, 52, 32, 8), ⟨by decide, ⟨16,rfl⟩, by decide, ⟨4,rfl⟩, ⟨4,rfl⟩⟩,
        (80, 88, 104, 44), ⟨by decide, ⟨16,rfl⟩, by decide, ⟨8,rfl⟩, ⟨22,rfl⟩⟩, by decide⟩
