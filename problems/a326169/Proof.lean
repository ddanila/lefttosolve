import Statement

namespace A326169

open OMA.S_oeis_a326169

theorem mem_step_of_mem {s : Colony} {a : Ant} (ha : a ∈ s.ants) :
    advance s.black a ∈ (step s).ants := by
  have he : advanceFrom (Std.TreeSet.ofList s.black).contains a = advance s.black a := by
    simp [advance, advanceFrom, Std.TreeSet.contains_ofList]
  rw [← he]
  unfold step
  exact List.mem_append_left _ (List.mem_map_of_mem ha)

theorem flip_at_occupied {s : Colony} {a : Ant} (ha : a ∈ s.ants) :
    (step s).black.contains a.cell = !s.black.contains a.cell := by
  have ho : ∃ b ∈ s.ants, b.cell = a.cell := ⟨a, ha, rfl⟩
  change (flipOccupied s.black s.ants).contains a.cell = !s.black.contains a.cell
  by_cases hc : a.cell ∈ s.black <;>
    simp [flipOccupied, Std.TreeSet.mem_toList, Std.TreeSet.contains_ofList, ho, hc]

theorem mating_monotone {a b : List Ant} (h : ∀ x ∈ a, x ∈ b)
    (hm : hasMating ⟨a, [], []⟩ = true) :
    hasMating ⟨b, [], []⟩ = true := by
  simp only [hasMating, List.any_eq_true, Bool.and_eq_true] at hm ⊢
  obtain ⟨x, hx, hs, y, hy, ht, he⟩ := hm
  exact ⟨x, h x hx, hs, y, h y hy, ht, he⟩

/-- The tracked ants are present, and every cell they occupy has its predicted color. -/
def Tracks (ants : List Ant) (black : List Cell) (s : Colony) : Prop :=
  (∀ a ∈ ants, a ∈ s.ants) ∧
    ∀ a ∈ ants, s.black.contains a.cell = black.contains a.cell

/-- Occupancy in every phase means that outside ants cannot affect the
movement or colors of the tracked ants. -/
theorem tracks_step {ants next : List Ant} {black nextBlack : List Cell} {s : Colony}
    (h : Tracks ants black s)
    (hm : ants.map (advance black) = next)
    (ho : ∀ a ∈ next, ∃ b ∈ ants, b.cell = a.cell)
    (hc : ∀ a ∈ next, nextBlack.contains a.cell = !black.contains a.cell) :
    Tracks next nextBlack (step s) := by
  constructor
  · intro a ha
    rw [← hm] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have he : advance s.black b = advance black b := by
      simp only [advance, advanceFrom, h.2 b hb]
    exact he ▸ mem_step_of_mem (h.1 b hb)
  · intro a ha
    obtain ⟨b, hb, he⟩ := ho a ha
    rw [← he, flip_at_occupied (h.1 b hb), h.2 b hb, he, hc a ha]

/-- A finite cycle of tracked ants guarantees mating forever after it is entered. -/
theorem mating_after_cycle {period : ℕ} [NeZero period]
    (phase : Fin period → List Ant) (colors : Fin period → List Cell)
    (hm : ∀ i, (phase i).map (advance (colors i)) = phase (i + 1))
    (ho : ∀ i, ∀ a ∈ phase (i + 1), ∃ b ∈ phase i, b.cell = a.cell)
    (hc : ∀ i, ∀ a ∈ phase (i + 1), (colors (i + 1)).contains a.cell = !(colors i).contains a.cell)
    (hp : ∀ i, hasMating ⟨phase i, [], []⟩ = true)
    {start : ℕ} (hstart : Tracks (phase 0) (colors 0) (colony start)) :
    ∀ t, start ≤ t → matesAt t := by
  have invariant (t : ℕ) : ∃ i, Tracks (phase i) (colors i) (colony (start + t)) := by
    induction t with
    | zero => exact ⟨0, by simpa only [Nat.add_zero] using hstart⟩
    | succ t ih =>
      obtain ⟨i, hi⟩ := ih
      exact ⟨i + 1, tracks_step hi (hm i) (ho i) (hc i)⟩
  intro t ht
  obtain ⟨k, rfl⟩ : ∃ k, t = start + k := ⟨t - start, by omega⟩
  obtain ⟨i, hi⟩ := invariant k
  exact mating_monotone hi.1 (hp i)

end A326169
