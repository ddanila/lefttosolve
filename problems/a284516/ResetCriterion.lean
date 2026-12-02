import Mathlib

namespace ResetCriterion

variable {State : Type}

def Path (step : State → State → Prop) : ℕ → State → State → Prop
  | 0, source, target => source = target
  | length + 1, source, target =>
    ∃ next, step source next ∧ Path step length next target

theorem path_of_walk (step : State → State → Prop) (walk : ℕ → State)
    (legal : ∀ i, step (walk i) (walk (i + 1))) (start length : ℕ) :
    Path step length (walk start) (walk (start + length)) := by
  induction length generalizing start with
  | zero => rfl
  | succ length ih =>
    refine ⟨walk (start + 1), legal start, ?_⟩
    convert ih (start + 1) using 2; omega

def predecessor (step : State → State → Prop) (domain target : Set State) : Set State :=
  { s | s ∈ domain ∧ ∃ t, step s t ∧ t ∈ target }

def exactLevels (step : State → State → Prop) (domain : Set State) : ℕ → Set State
  | 0 => domain
  | n + 1 => predecessor step domain (exactLevels step domain n)

def resetLevels (step : State → State → Prop) (domain : Set State) (zero : State) :
    ℕ → Set State
  | 0 => {zero}
  | n + 1 =>
    resetLevels step domain zero n ∪ predecessor step domain (resetLevels step domain zero n)

theorem exactLevels_iff (step : State → State → Prop) (domain : Set State)
    (closed : ∀ s t, s ∈ domain → step s t → t ∈ domain) (n : ℕ) (s : State)
    (member : s ∈ domain) :
    s ∈ exactLevels step domain n ↔ ∃ t, Path step n s t := by
  induction n generalizing s with
  | zero =>
    simp [exactLevels, Path, member]
  | succ n ih =>
    constructor
    · rintro ⟨_, t, edge, rest⟩
      obtain ⟨u, path⟩ := (ih t (closed s t member edge)).mp rest
      exact ⟨u, t, edge, path⟩
    · rintro ⟨u, t, edge, path⟩
      exact ⟨member, t, edge, (ih t (closed s t member edge)).mpr ⟨u, path⟩⟩

/-- A rank on dead states excludes long paths, and a rank on the remaining states
    supplies bounded reset paths. Both conditions can be checked on individual vertices. -/
theorem inclusion_of_ranks (step : State → State → Prop) (domain : Set State)
    (zero : State) (winning : State → Prop) (rank : State → ℕ)
    (horizon bound : ℕ)
    (dead_bound : ∀ s, s ∈ domain → ¬winning s → rank s < horizon)
    (dead_step : ∀ s t, s ∈ domain → ¬winning s → step s t →
      ¬winning t ∧ rank t < rank s)
    (win_bound : ∀ s, s ∈ domain → winning s → rank s ≤ bound)
    (win_step : ∀ s, s ∈ domain → winning s →
      s = zero ∨ ∃ t, t ∈ domain ∧ winning t ∧ step s t ∧ rank t < rank s) :
    exactLevels step domain horizon ⊆ resetLevels step domain zero bound := by
  have dead_path (n : ℕ) (s : State)
      (live : s ∈ exactLevels step domain n) (dead : ¬winning s) : n ≤ rank s := by
    induction n generalizing s with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      obtain ⟨member, t, edge, rest⟩ := live
      obtain ⟨next_dead, decrease⟩ := dead_step s t member dead edge
      exact Nat.lt_of_le_of_lt (ih t rest next_dead) decrease
  have zero_reset (n : ℕ) : zero ∈ resetLevels step domain zero n := by
    induction n with
    | zero => rfl
    | succ n ih => exact Or.inl ih
  have win_path (n : ℕ) (s : State)
      (member : s ∈ domain) (win : winning s) (small : rank s ≤ n) :
      s ∈ resetLevels step domain zero n := by
    induction n generalizing s with
    | zero =>
      rcases win_step s member win with same | ⟨t, _, _, _, decrease⟩
      · exact same
      · omega
    | succ n ih =>
      rcases win_step s member win with same | ⟨t, next_member, next_win, edge, decrease⟩
      · exact same.symm ▸ zero_reset (n + 1)
      · exact Or.inr ⟨member, t, edge, ih t next_member next_win (by omega)⟩
  intro s live
  have member : s ∈ domain := by
    cases horizon with
    | zero => exact live
    | succ n => exact live.1
  by_cases win : winning s
  · exact win_path bound s member win (win_bound s member win)
  · exact False.elim (Nat.not_lt_of_ge (dead_path horizon s live win) (dead_bound s member win))

theorem path_of_resetLevels (step : State → State → Prop) (domain : Set State)
    (zero : State) (n : ℕ) (s : State) (member : s ∈ resetLevels step domain zero n) :
    ∃ length ≤ n, Path step length s zero := by
  induction n generalizing s with
  | zero => exact ⟨0, le_rfl, member⟩
  | succ n ih =>
    rcases member with shorter | ⟨_, t, edge, rest⟩
    · obtain ⟨length, bound, path⟩ := ih s shorter
      exact ⟨length, bound.trans (Nat.le_succ n), path⟩
    · obtain ⟨length, bound, path⟩ := ih t rest
      exact ⟨length + 1, Nat.succ_le_succ bound, t, edge, path⟩

/-- Apply finite reset verification at every position of an infinite legal walk. -/
theorem reset_of_walk (step : State → State → Prop) (reachable : State → Prop)
    (zero : State) (zero_mem : reachable zero)
    (closed : ∀ s t, reachable s → step s t → reachable t)
    (horizon bound : ℕ)
    (checked : ∀ s, reachable s → (∃ t, Path step horizon s t) →
      ∃ length ≤ bound, Path step length s zero)
    (walk : ℕ → State) (initial : walk 0 = zero)
    (legal : ∀ i, step (walk i) (walk (i + 1))) (i : ℕ) :
    ∃ length ≤ bound, Path step length (walk i) zero := by
  have membership (j : ℕ) : reachable (walk j) := by
    induction j with
    | zero => simpa [initial] using zero_mem
    | succ j ih => exact closed _ _ ih (legal j)
  exact checked _ (membership i) ⟨_, path_of_walk step walk legal i horizon⟩

/-- The diagram inclusion implies the bounded reset property of every legal walk. -/
theorem reset_of_inclusion (step : State → State → Prop) (domain : Set State)
    (zero : State) (zero_mem : zero ∈ domain)
    (closed : ∀ s t, s ∈ domain → step s t → t ∈ domain)
    (horizon bound : ℕ)
    (included : exactLevels step domain horizon ⊆ resetLevels step domain zero bound)
    (walk : ℕ → State) (initial : walk 0 = zero)
    (legal : ∀ i, step (walk i) (walk (i + 1))) (i : ℕ) :
    ∃ length ≤ bound, Path step length (walk i) zero := by
  apply reset_of_walk step domain zero zero_mem closed horizon bound _ walk initial legal i
  intro s member path
  exact path_of_resetLevels step domain zero bound s
    (included ((exactLevels_iff step domain closed horizon s member).mpr path))

end ResetCriterion
