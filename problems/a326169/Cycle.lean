import Proof
import Mathlib.Data.Fin.VecNotation

namespace A326169

open OMA.S_oeis_a326169

private def phase : Fin 8 → List Ant := ![
  [⟨(-7, 2), 3, true⟩, ⟨(-7, 3), 3, false⟩, ⟨(-6, 2), 1, false⟩, ⟨(-6, 3), 1, true⟩,
   ⟨(-5, 4), 3, true⟩, ⟨(-5, 5), 3, false⟩, ⟨(-4, 4), 1, false⟩, ⟨(-4, 5), 1, true⟩,
   ⟨(-3, 0), 2, false⟩, ⟨(-3, 1), 0, true⟩, ⟨(-2, 0), 2, true⟩, ⟨(-2, 1), 0, false⟩,
   ⟨(-2, 1), 2, true⟩, ⟨(-2, 2), 0, true⟩, ⟨(-1, 0), 2, true⟩, ⟨(-1, 1), 0, false⟩,
   ⟨(-1, 1), 2, true⟩, ⟨(-1, 2), 0, false⟩, ⟨(-1, 8), 2, true⟩, ⟨(-1, 9), 0, true⟩,
   ⟨(0, 0), 2, false⟩, ⟨(0, 1), 0, false⟩, ⟨(0, 8), 2, true⟩, ⟨(0, 9), 0, true⟩,
   ⟨(0, 11), 2, false⟩, ⟨(0, 12), 0, false⟩, ⟨(1, 11), 2, true⟩, ⟨(1, 12), 0, true⟩,
   ⟨(2, 4), 3, false⟩, ⟨(2, 5), 2, false⟩, ⟨(2, 5), 3, false⟩, ⟨(2, 6), 0, true⟩,
   ⟨(3, 4), 1, false⟩, ⟨(3, 5), 1, true⟩, ⟨(3, 5), 2, true⟩, ⟨(3, 6), 0, false⟩,
   ⟨(6, 3), 3, true⟩, ⟨(6, 4), 3, false⟩, ⟨(7, 3), 1, false⟩, ⟨(7, 4), 1, true⟩],
  [⟨(-7, 3), 0, true⟩, ⟨(-7, 2), 2, false⟩, ⟨(-6, 3), 0, false⟩, ⟨(-6, 2), 2, true⟩,
   ⟨(-5, 5), 0, true⟩, ⟨(-5, 4), 2, false⟩, ⟨(-4, 5), 0, false⟩, ⟨(-4, 4), 2, true⟩,
   ⟨(-2, 0), 1, false⟩, ⟨(-2, 1), 1, true⟩, ⟨(-3, 0), 3, true⟩, ⟨(-1, 1), 1, false⟩,
   ⟨(-3, 1), 3, true⟩, ⟨(-1, 2), 1, true⟩, ⟨(0, 0), 1, true⟩, ⟨(0, 1), 1, false⟩,
   ⟨(-2, 1), 3, true⟩, ⟨(-2, 2), 3, false⟩, ⟨(0, 8), 1, true⟩, ⟨(0, 9), 1, true⟩,
   ⟨(-1, 0), 3, false⟩, ⟨(-1, 1), 3, false⟩, ⟨(-1, 8), 3, true⟩, ⟨(-1, 9), 3, true⟩,
   ⟨(1, 11), 1, false⟩, ⟨(1, 12), 1, false⟩, ⟨(0, 11), 3, true⟩, ⟨(0, 12), 3, true⟩,
   ⟨(2, 5), 0, false⟩, ⟨(3, 5), 1, false⟩, ⟨(2, 4), 2, false⟩, ⟨(3, 6), 1, true⟩,
   ⟨(3, 5), 0, false⟩, ⟨(3, 4), 2, true⟩, ⟨(2, 5), 3, true⟩, ⟨(2, 6), 3, false⟩,
   ⟨(6, 4), 0, true⟩, ⟨(6, 3), 2, false⟩, ⟨(7, 4), 0, false⟩, ⟨(7, 3), 2, true⟩],
  [⟨(-6, 3), 1, true⟩, ⟨(-6, 2), 1, false⟩, ⟨(-7, 3), 3, false⟩, ⟨(-7, 2), 3, true⟩,
   ⟨(-4, 5), 1, true⟩, ⟨(-4, 4), 1, false⟩, ⟨(-5, 5), 3, false⟩, ⟨(-5, 4), 3, true⟩,
   ⟨(-2, 1), 0, false⟩, ⟨(-2, 2), 0, true⟩, ⟨(-3, 1), 0, true⟩, ⟨(-1, 2), 0, false⟩,
   ⟨(-3, 0), 2, true⟩, ⟨(-1, 1), 2, true⟩, ⟨(0, 1), 0, true⟩, ⟨(0, 0), 2, false⟩,
   ⟨(-2, 0), 2, true⟩, ⟨(-2, 1), 2, false⟩, ⟨(0, 9), 0, true⟩, ⟨(0, 8), 2, true⟩,
   ⟨(-1, 1), 0, false⟩, ⟨(-1, 0), 2, false⟩, ⟨(-1, 9), 0, true⟩, ⟨(-1, 8), 2, true⟩,
   ⟨(1, 12), 0, false⟩, ⟨(1, 11), 2, false⟩, ⟨(0, 12), 0, true⟩, ⟨(0, 11), 2, true⟩,
   ⟨(3, 5), 1, false⟩, ⟨(3, 6), 0, false⟩, ⟨(3, 4), 1, false⟩, ⟨(3, 5), 2, true⟩,
   ⟨(2, 5), 3, false⟩, ⟨(2, 4), 3, true⟩, ⟨(2, 6), 0, true⟩, ⟨(2, 5), 2, false⟩,
   ⟨(7, 4), 1, true⟩, ⟨(7, 3), 1, false⟩, ⟨(6, 4), 3, false⟩, ⟨(6, 3), 3, true⟩],
  [⟨(-6, 2), 2, true⟩, ⟨(-6, 3), 0, false⟩, ⟨(-7, 2), 2, false⟩, ⟨(-7, 3), 0, true⟩,
   ⟨(-4, 4), 2, true⟩, ⟨(-4, 5), 0, false⟩, ⟨(-5, 4), 2, false⟩, ⟨(-5, 5), 0, true⟩,
   ⟨(-1, 1), 1, false⟩, ⟨(-1, 2), 1, true⟩, ⟨(-2, 1), 1, true⟩, ⟨(-2, 2), 3, false⟩,
   ⟨(-2, 0), 1, true⟩, ⟨(-2, 1), 3, true⟩, ⟨(-1, 1), 3, true⟩, ⟨(-1, 0), 3, false⟩,
   ⟨(-3, 0), 3, true⟩, ⟨(-3, 1), 3, false⟩, ⟨(-1, 9), 3, true⟩, ⟨(-1, 8), 3, true⟩,
   ⟨(0, 1), 1, false⟩, ⟨(0, 0), 1, false⟩, ⟨(0, 9), 1, true⟩, ⟨(0, 8), 1, true⟩,
   ⟨(0, 12), 3, false⟩, ⟨(0, 11), 3, false⟩, ⟨(1, 12), 1, true⟩, ⟨(1, 11), 1, true⟩,
   ⟨(3, 4), 2, false⟩, ⟨(2, 6), 3, false⟩, ⟨(3, 5), 0, false⟩, ⟨(2, 5), 3, true⟩,
   ⟨(2, 4), 2, false⟩, ⟨(2, 5), 0, true⟩, ⟨(3, 6), 1, true⟩, ⟨(3, 5), 1, false⟩,
   ⟨(7, 3), 2, true⟩, ⟨(7, 4), 0, false⟩, ⟨(6, 3), 2, false⟩, ⟨(6, 4), 0, true⟩],
  [⟨(-7, 2), 3, true⟩, ⟨(-7, 3), 3, false⟩, ⟨(-6, 2), 1, false⟩, ⟨(-6, 3), 1, true⟩,
   ⟨(-5, 4), 3, true⟩, ⟨(-5, 5), 3, false⟩, ⟨(-4, 4), 1, false⟩, ⟨(-4, 5), 1, true⟩,
   ⟨(-1, 2), 0, false⟩, ⟨(-1, 1), 2, true⟩, ⟨(-2, 2), 0, true⟩, ⟨(-2, 1), 2, false⟩,
   ⟨(-2, 1), 0, true⟩, ⟨(-2, 0), 2, true⟩, ⟨(-1, 0), 2, true⟩, ⟨(-1, 1), 0, false⟩,
   ⟨(-3, 1), 0, true⟩, ⟨(-3, 0), 2, false⟩, ⟨(-1, 8), 2, true⟩, ⟨(-1, 9), 0, true⟩,
   ⟨(0, 0), 2, false⟩, ⟨(0, 1), 0, false⟩, ⟨(0, 8), 2, true⟩, ⟨(0, 9), 0, true⟩,
   ⟨(0, 11), 2, false⟩, ⟨(0, 12), 0, false⟩, ⟨(1, 11), 2, true⟩, ⟨(1, 12), 0, true⟩,
   ⟨(2, 4), 3, false⟩, ⟨(2, 5), 2, false⟩, ⟨(2, 5), 3, false⟩, ⟨(2, 6), 0, true⟩,
   ⟨(3, 4), 1, false⟩, ⟨(3, 5), 1, true⟩, ⟨(3, 5), 2, true⟩, ⟨(3, 6), 0, false⟩,
   ⟨(6, 3), 3, true⟩, ⟨(6, 4), 3, false⟩, ⟨(7, 3), 1, false⟩, ⟨(7, 4), 1, true⟩],
  [⟨(-7, 3), 0, true⟩, ⟨(-7, 2), 2, false⟩, ⟨(-6, 3), 0, false⟩, ⟨(-6, 2), 2, true⟩,
   ⟨(-5, 5), 0, true⟩, ⟨(-5, 4), 2, false⟩, ⟨(-4, 5), 0, false⟩, ⟨(-4, 4), 2, true⟩,
   ⟨(-2, 2), 3, false⟩, ⟨(-2, 1), 3, true⟩, ⟨(-1, 2), 1, true⟩, ⟨(-3, 1), 3, false⟩,
   ⟨(-1, 1), 1, true⟩, ⟨(-3, 0), 3, true⟩, ⟨(0, 0), 1, true⟩, ⟨(0, 1), 1, false⟩,
   ⟨(-2, 1), 1, true⟩, ⟨(-2, 0), 1, false⟩, ⟨(0, 8), 1, true⟩, ⟨(0, 9), 1, true⟩,
   ⟨(-1, 0), 3, false⟩, ⟨(-1, 1), 3, false⟩, ⟨(-1, 8), 3, true⟩, ⟨(-1, 9), 3, true⟩,
   ⟨(1, 11), 1, false⟩, ⟨(1, 12), 1, false⟩, ⟨(0, 11), 3, true⟩, ⟨(0, 12), 3, true⟩,
   ⟨(2, 5), 0, false⟩, ⟨(3, 5), 1, false⟩, ⟨(2, 4), 2, false⟩, ⟨(3, 6), 1, true⟩,
   ⟨(3, 5), 0, false⟩, ⟨(3, 4), 2, true⟩, ⟨(2, 5), 3, true⟩, ⟨(2, 6), 3, false⟩,
   ⟨(6, 4), 0, true⟩, ⟨(6, 3), 2, false⟩, ⟨(7, 4), 0, false⟩, ⟨(7, 3), 2, true⟩],
  [⟨(-6, 3), 1, true⟩, ⟨(-6, 2), 1, false⟩, ⟨(-7, 3), 3, false⟩, ⟨(-7, 2), 3, true⟩,
   ⟨(-4, 5), 1, true⟩, ⟨(-4, 4), 1, false⟩, ⟨(-5, 5), 3, false⟩, ⟨(-5, 4), 3, true⟩,
   ⟨(-2, 1), 2, false⟩, ⟨(-2, 0), 2, true⟩, ⟨(-1, 1), 2, true⟩, ⟨(-3, 0), 2, false⟩,
   ⟨(-1, 2), 0, true⟩, ⟨(-3, 1), 0, true⟩, ⟨(0, 1), 0, true⟩, ⟨(0, 0), 2, false⟩,
   ⟨(-2, 2), 0, true⟩, ⟨(-2, 1), 0, false⟩, ⟨(0, 9), 0, true⟩, ⟨(0, 8), 2, true⟩,
   ⟨(-1, 1), 0, false⟩, ⟨(-1, 0), 2, false⟩, ⟨(-1, 9), 0, true⟩, ⟨(-1, 8), 2, true⟩,
   ⟨(1, 12), 0, false⟩, ⟨(1, 11), 2, false⟩, ⟨(0, 12), 0, true⟩, ⟨(0, 11), 2, true⟩,
   ⟨(3, 5), 1, false⟩, ⟨(3, 6), 0, false⟩, ⟨(3, 4), 1, false⟩, ⟨(3, 5), 2, true⟩,
   ⟨(2, 5), 3, false⟩, ⟨(2, 4), 3, true⟩, ⟨(2, 6), 0, true⟩, ⟨(2, 5), 2, false⟩,
   ⟨(7, 4), 1, true⟩, ⟨(7, 3), 1, false⟩, ⟨(6, 4), 3, false⟩, ⟨(6, 3), 3, true⟩],
  [⟨(-6, 2), 2, true⟩, ⟨(-6, 3), 0, false⟩, ⟨(-7, 2), 2, false⟩, ⟨(-7, 3), 0, true⟩,
   ⟨(-4, 4), 2, true⟩, ⟨(-4, 5), 0, false⟩, ⟨(-5, 4), 2, false⟩, ⟨(-5, 5), 0, true⟩,
   ⟨(-3, 1), 3, false⟩, ⟨(-3, 0), 3, true⟩, ⟨(-2, 1), 3, true⟩, ⟨(-2, 0), 1, false⟩,
   ⟨(-2, 2), 3, true⟩, ⟨(-2, 1), 1, true⟩, ⟨(-1, 1), 3, true⟩, ⟨(-1, 0), 3, false⟩,
   ⟨(-1, 2), 1, true⟩, ⟨(-1, 1), 1, false⟩, ⟨(-1, 9), 3, true⟩, ⟨(-1, 8), 3, true⟩,
   ⟨(0, 1), 1, false⟩, ⟨(0, 0), 1, false⟩, ⟨(0, 9), 1, true⟩, ⟨(0, 8), 1, true⟩,
   ⟨(0, 12), 3, false⟩, ⟨(0, 11), 3, false⟩, ⟨(1, 12), 1, true⟩, ⟨(1, 11), 1, true⟩,
   ⟨(3, 4), 2, false⟩, ⟨(2, 6), 3, false⟩, ⟨(3, 5), 0, false⟩, ⟨(2, 5), 3, true⟩,
   ⟨(2, 4), 2, false⟩, ⟨(2, 5), 0, true⟩, ⟨(3, 6), 1, true⟩, ⟨(3, 5), 1, false⟩,
   ⟨(7, 3), 2, true⟩, ⟨(7, 4), 0, false⟩, ⟨(6, 3), 2, false⟩, ⟨(6, 4), 0, true⟩]]

private def colors (i : Fin 8) : List Cell :=
  if i.val % 2 = 0 then [(-7, 3), (-6, 2), (-5, 5), (-4, 4), (-3, 0), (-1, 0), (-1, 2), (-1, 8), (0, 1), (0, 9), (0, 11), (1, 12), (2, 5), (3, 4), (3, 6), (6, 4), (7, 3)]
  else [(-7, 2), (-6, 3), (-5, 4), (-4, 5), (-3, 1), (-2, 0), (-2, 1), (-2, 2), (-1, 1), (-1, 9), (0, 0), (0, 8), (0, 12), (1, 11), (2, 4), (2, 6), (3, 5), (6, 3), (7, 4)]

private theorem motion_cert : ∀ i : Fin 8, (phase i).map (advance (colors i)) = phase (i + 1) := by
  decide +kernel

private theorem occupancy_cert : ∀ i : Fin 8,
    (phase (i + 1)).all (fun a => (phase i).any (fun b => b.cell == a.cell) &&
      ((colors (i + 1)).contains a.cell == !(colors i).contains a.cell)) = true := by
  decide +kernel

private theorem mating_cert : ∀ i : Fin 8, hasMating ⟨phase i, [], []⟩ = true := by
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

/-- It suffices to check the tracked ants and their colors at iteration 224. -/
theorem mating_from_224 (h : startsCycle (colony 224) = true) :
    ∀ t, 224 ≤ t → matesAt t := by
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
