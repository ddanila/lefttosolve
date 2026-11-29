import Geometry

namespace A324274

open OMA.S_oeis_a324274

/-- Start of a block of four top-row moves. -/
def TopBlock (k : ℕ) (s : State) : Prop :=
  s.1 = (4 * k + 1, 0) ∧
    ∀ x : ℕ, (x, 0) ∈ s.2 ↔ x < 4 * k ∨ x = 4 * k + 1

private theorem top_0 (k : ℕ) : label (4 * k, 0) % 2 = 1 := by
  rw [label_parity]; simp

private theorem top_1 (k : ℕ) : label (4 * k + 1, 0) % 2 = 0 := by
  rw [label_parity]; simp [Nat.add_mod]

private theorem top_2 (k : ℕ) : label (4 * k + 2, 0) % 2 = 0 := by
  rw [label_parity]; simp [Nat.add_mod]

private theorem top_3 (k : ℕ) : label (4 * k + 3, 0) % 2 = 1 := by
  rw [label_parity]; simp [Nat.add_mod]

theorem top_steps {k : ℕ} {s : State} (hs : TopBlock k s) :
    ∃ s₁ s₂ s₃ s₄ : State,
      advance s = some s₁ ∧ advance s₁ = some s₂ ∧
      advance s₂ = some s₃ ∧ advance s₃ = some s₄ ∧
      s₁.1 = (4 * k, 0) ∧ s₂.1 = (4 * k + 2, 0) ∧
      s₃.1 = (4 * k + 3, 0) ∧ TopBlock (k + 1) s₄ := by
  rcases s with ⟨p, v⟩
  rcases hs with ⟨rfl, hv⟩
  let s₁ : State := ((4 * k, 0), insert (4 * k, 0) v)
  let s₂ : State := ((4 * k + 2, 0), insert (4 * k + 2, 0) s₁.2)
  let s₃ : State := ((4 * k + 3, 0), insert (4 * k + 3, 0) s₂.2)
  let s₄ : State := ((4 * (k + 1) + 1, 0), insert (4 * (k + 1) + 1, 0) s₃.2)
  have hf₀ : (4 * k, 0) ∉ v := by rw [hv]; omega
  have he₁ : advance ((4 * k + 1, 0), v) = some s₁ := by
    simp [advance, destinations, top_1, top_0, hf₀, s₁]
  have he₂ : advance s₁ = some s₂ := by
    by_cases hk : 2 ≤ 4 * k
    · have hh : (4 * k - 2, 0) ∈ v := by rw [hv]; omega
      simp [s₁, s₂, advance, destinations, top_0, top_2, hk, hh, hv]
    · simp [s₁, s₂, advance, destinations, top_0, top_2, hk, hv]
  have he₃ : advance s₂ = some s₃ := by
    have hk : 1 ≤ 4 * k + 2 := by omega
    simp [s₁, s₂, s₃, advance, destinations, top_2, top_1, top_3, hk, hv]; omega
  have he₄ : advance s₃ = some s₄ := by
    have hk : 2 ≤ 4 * k + 3 := by omega
    have hseen : (4 * k + 1, 0) ∈ v := (hv _).mpr (Or.inr rfl)
    have hx : 4 * k + 3 + 2 = 4 * (k + 1) + 1 := by omega
    simp [s₁, s₂, s₃, s₄, advance, destinations, top_3, top_1, hk, hseen, hx, hv]; omega
  refine ⟨s₁, s₂, s₃, s₄, he₁, he₂, he₃, he₄, rfl, rfl, rfl, rfl, ?_⟩
  intro x
  simp only [s₄, s₃, s₂, s₁, Finset.mem_insert, Prod.mk.injEq, and_true, hv]
  omega

private theorem run_four {p : Square} {t : ℕ} {s : State}
    (ht : run p t = some s) {k : ℕ} (hs : TopBlock k s) :
    ∃ s' : State, run p (t + 4) = some s' ∧ TopBlock (k + 1) s' := by
  obtain ⟨s₁, s₂, s₃, s₄, h₁, h₂, h₃, h₄, _, _, _, hnext⟩ := top_steps hs
  exact ⟨s₄, by simp [run, ht, h₁, h₂, h₃, h₄],
    hnext⟩

private theorem run_blocks {p : Square} {t : ℕ} {s : State}
    (ht : run p t = some s) (hs : TopBlock 0 s) (k : ℕ) :
    ∃ s' : State, run p (t + 4 * k) = some s' ∧ TopBlock k s' := by
  induction k with
  | zero => exact ⟨s, by simpa using ht, hs⟩
  | succ k ih =>
    obtain ⟨s', ht', hs'⟩ := ih
    simpa only [show t + 4 * (k + 1) = (t + 4 * k) + 4 by omega] using run_four ht' hs'

/-- The column of the square visited at a given offset on the infinite top-row walk. -/
def topColumn (n : ℕ) : ℕ :=
  4 * (n / 4) + if n % 4 = 0 then 1
    else if n % 4 = 1 then 0 else n % 4

theorem top_squareAt {p : Square} {t : ℕ} {s : State}
    (ht : run p t = some s) (hs : TopBlock 0 s) (n : ℕ) :
    squareAt p (t + n) = some (topColumn n, 0) := by
  obtain ⟨s', ht', hs'⟩ := run_blocks ht hs (n / 4)
  obtain ⟨s₁, s₂, s₃, _, h₁, h₂, h₃, _, hp₁, hp₂, hp₃, _⟩ := top_steps hs'
  have hmod : n % 4 < 4 := Nat.mod_lt _ (by decide)
  rw [show t + n = (t + 4 * (n / 4)) + n % 4 by omega]
  unfold topColumn
  interval_cases n % 4
  · simpa [squareAt, ht'] using hs'.1
  · simp [squareAt, run, ht', h₁, hp₁]
  · simp [squareAt, run, ht', h₁, h₂, hp₂]
  · simp [squareAt, run, ht', h₁, h₂, h₃, hp₃]

theorem square_two_top (n : ℕ) : squareAt (1, 0) n = some (topColumn n, 0) := by
  have hstart : TopBlock 0 ((1, 0), {(1, 0)}) := by
    refine ⟨rfl, ?_⟩
    intro x
    simp
  simpa using top_squareAt (p := (1, 0)) (t := 0) rfl hstart n

theorem square_two_infinite : Infinite (1, 0) := by
  intro n
  rw [square_two_top]
  rfl

theorem advance_spec {s r : State} (h : advance s = some r) :
    r.2 = insert r.1 s.2 ∧
      (label r.1 % 2 ≠ label s.1 % 2 ∧ r.1 ∉ s.2) := by
  unfold advance at h
  cases he : (destinations s.1).find? (fun q =>
      decide (label q % 2 ≠ label s.1 % 2 ∧ q ∉ s.2)) with
  | none => rw [he] at h; contradiction
  | some q =>
    have hb := List.find?_some he
    have hf : label q % 2 ≠ label s.1 % 2 ∧ q ∉ s.2 := of_decide_eq_true hb
    rw [he] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst r
    exact ⟨rfl, hf⟩

theorem run_visited {p q : Square} {s : State} {i t : ℕ}
    (ht : run p t = some s) (hi : squareAt p i = some q) (hit : i ≤ t) :
    q ∈ s.2 := by
  induction t generalizing s with
  | zero =>
    have he : i = 0 := by omega
    subst i
    simp [run] at ht
    simp [squareAt, run] at hi
    subst s
    subst q
    simp
  | succ t ih =>
    rw [run] at ht
    cases he : run p t with
    | none => simp [he] at ht
    | some v =>
      have ha : advance v = some s := by simpa [he] using ht
      rw [(advance_spec ha).1]
      by_cases h : i = t + 1
      · subst i
        have hq : s.1 = q := by
          simpa [squareAt, run, he, ha] using hi
        exact Finset.mem_insert.mpr (Or.inl hq.symm)
      · exact Finset.mem_insert.mpr (Or.inr (ih he (by omega)))

theorem earlier_square_ne {p q : Square} {s : State} {i t : ℕ}
    (ht : run p t = some s) (hi : squareAt p i = some q) (hit : i < t) :
    q ≠ s.1 := by
  cases t with
  | zero => omega
  | succ t =>
    rw [run] at ht
    cases he : run p t with
    | none => simp [he] at ht
    | some v =>
      have ha : advance v = some s := by simpa [he] using ht
      have hmem := run_visited he hi (by omega : i ≤ t)
      intro hq
      exact (advance_spec ha).2.2 (hq ▸ hmem)

theorem escape_from_topBlock {p : Square} {t : ℕ} {s : State}
    (ht : run p t = some s) (hs : TopBlock 0 s) :
    squareAt p t = some (1, 0) ∧
      (∀ n < t, ∀ x : ℕ, squareAt p n ≠ some (x, 0)) ∧
      ∀ n, squareAt p (t + n) = squareAt (1, 0) n := by
  have hstart : s.1 = (1, 0) := hs.1
  refine ⟨by simp [squareAt, ht, hstart], ?_, ?_⟩
  · intro n hn x hx
    have hm := (hs.2 x).mp (run_visited ht hx hn.le)
    have he : x = 1 := by simpa using hm
    exact earlier_square_ne ht hx hn (by rw [hstart, he])
  · intro n
    rw [top_squareAt ht hs, square_two_top]

end A324274
