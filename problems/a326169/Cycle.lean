import Proof
import Mathlib.Data.Fin.VecNotation

namespace A326169

open OMA.S_oeis_a326169

private def phase : Fin 4 → List Ant := ![
  [⟨((-7), 10), 3, true⟩, ⟨((-7), 11), 2, false⟩, ⟨((-7), 11), 3, true⟩, ⟨((-7), 12), 0, true⟩,
   ⟨((-6), 10), 1, false⟩, ⟨((-6), 11), 1, true⟩, ⟨((-6), 11), 2, true⟩, ⟨((-6), 12), 0, false⟩,
   ⟨(3, 12), 3, true⟩, ⟨(3, 13), 3, false⟩, ⟨(4, 12), 1, false⟩, ⟨(4, 12), 2, false⟩,
   ⟨(4, 13), 0, true⟩, ⟨(4, 13), 1, true⟩, ⟨(5, 12), 2, false⟩, ⟨(5, 13), 0, false⟩],
  [⟨((-7), 11), 0, true⟩, ⟨((-6), 11), 1, false⟩, ⟨((-7), 10), 2, true⟩, ⟨((-6), 12), 1, true⟩,
   ⟨((-6), 11), 0, false⟩, ⟨((-6), 10), 2, true⟩, ⟨((-7), 11), 3, true⟩, ⟨((-7), 12), 3, false⟩,
   ⟨(3, 13), 0, true⟩, ⟨(3, 12), 2, false⟩, ⟨(4, 13), 0, false⟩, ⟨(5, 12), 1, false⟩,
   ⟨(5, 13), 1, true⟩, ⟨(4, 12), 2, true⟩, ⟨(4, 12), 3, false⟩, ⟨(4, 13), 3, false⟩],
  [⟨((-6), 11), 1, true⟩, ⟨((-6), 12), 0, false⟩, ⟨((-6), 10), 1, true⟩, ⟨((-6), 11), 2, true⟩,
   ⟨((-7), 11), 3, false⟩, ⟨((-7), 10), 3, true⟩, ⟨((-7), 12), 0, true⟩, ⟨((-7), 11), 2, false⟩,
   ⟨(4, 13), 1, true⟩, ⟨(4, 12), 1, false⟩, ⟨(3, 13), 3, false⟩, ⟨(5, 13), 0, false⟩,
   ⟨(5, 12), 2, true⟩, ⟨(3, 12), 3, true⟩, ⟨(4, 13), 0, false⟩, ⟨(4, 12), 2, false⟩],
  [⟨((-6), 10), 2, true⟩, ⟨((-7), 12), 3, false⟩, ⟨((-6), 11), 0, true⟩, ⟨((-7), 11), 3, true⟩,
   ⟨((-7), 10), 2, false⟩, ⟨((-7), 11), 0, true⟩, ⟨((-6), 12), 1, true⟩, ⟨((-6), 11), 1, false⟩,
   ⟨(4, 12), 2, true⟩, ⟨(4, 13), 0, false⟩, ⟨(3, 12), 2, false⟩, ⟨(4, 13), 3, false⟩,
   ⟨(4, 12), 3, true⟩, ⟨(3, 13), 0, true⟩, ⟨(5, 13), 1, false⟩, ⟨(5, 12), 1, false⟩]]

private def colors (i : Fin 4) : List Cell :=
  if i.val % 2 = 0 then [((-7), 11), ((-6), 10), ((-6), 12), (3, 13), (4, 12), (5, 13)]
  else [((-7), 10), ((-7), 12), ((-6), 11), (3, 12), (4, 13), (5, 12)]

private theorem motion_cert : ∀ i : Fin 4, (phase i).map (advance (colors i)) = phase (i + 1) := by
  decide +kernel

private theorem occupancy_cert : ∀ i : Fin 4,
    (phase (i + 1)).all (fun a => (phase i).any (fun b => b.cell == a.cell) &&
      ((colors (i + 1)).contains a.cell == !(colors i).contains a.cell)) = true := by
  decide +kernel

private theorem mating_cert : ∀ i : Fin 4, hasMating ⟨phase i, [], []⟩ = true := by
  decide +kernel

def startsCycle (s : Colony) : Bool :=
  (phase 0).all fun a =>
    (s.ants.any fun b => decide (b = a)) && (s.black.contains a.cell == (colors 0).contains a.cell)

theorem cycle_start_iff (s : Colony) :
    startsCycle s = true ↔ Tracks (phase 0) (colors 0) s := by
  simp only [startsCycle, Tracks, List.all_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h
    exact ⟨fun a ha => by obtain ⟨b, hb, rfl⟩ := (h a ha).1; exact hb,
      fun a ha => (h a ha).2⟩
  · intro h a ha
    exact ⟨⟨a, h.1 a ha, rfl⟩, h.2 a ha⟩

/-- It suffices to check the tracked ants and their colors at iteration 249. -/
theorem mating_from_249 (h : startsCycle (colony 249) = true) :
    ∀ t, 249 ≤ t → matesAt t := by
  apply mating_after_cycle phase colors motion_cert ?_ ?_ mating_cert ((cycle_start_iff _).mp h)
  · intro i a ha
    have hc := (List.all_eq_true.mp (occupancy_cert i)) a ha
    simp only [Bool.and_eq_true] at hc
    simpa [List.any_eq_true] using hc.1
  · intro i a ha
    have hc := (List.all_eq_true.mp (occupancy_cert i)) a ha
    simp only [Bool.and_eq_true] at hc
    exact beq_iff_eq.mp hc.2

end A326169
