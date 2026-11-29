import OMAStatements.S_oeis_a400940

open OMA.S_oeis_a400940
open scoped Classical

namespace A400940

/-- The position after k transitions. -/
def position (k : ℕ) : ℕ := (history k).headD 1

private theorem position_succ (k : ℕ) :
    position (k + 1) =
      if position k % 2 = 0 ∧ position k / 2 ∉ history k
      then position k / 2
      else position k + (k + 2) := by
  by_cases h : (history k).headD 1 % 2 = 0 ∧ (history k).headD 1 / 2 ∉ history k <;>
    simp_all [position, history]

private theorem history_succ (k : ℕ) : history (k + 1) = position (k + 1) :: history k := by
  simp only [position, history, List.headD_cons]

private theorem mem_history_iff (m k : ℕ) :
    m ∈ history k ↔ ∃ j ≤ k, position j = m := by
  induction k with
  | zero => simp [history, position, eq_comm]
  | succ k ih =>
    rw [history_succ, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨j, hj, he⟩)
      · exact ⟨k + 1, le_rfl, h.symm⟩
      · exact ⟨j, by omega, he⟩
    · rintro ⟨j, hj, he⟩
      by_cases hj' : j = k + 1
      · exact Or.inl (hj' ▸ he).symm
      · exact Or.inr ⟨j, by omega, he⟩

/-- If twice a value is visited, the value itself is visited. -/
theorem visited_of_double {m k : ℕ} (h : position k = 2 * m) :
    ∃ j ≤ k + 1, position j = m := by
  by_cases hm : m ∈ history k
  · obtain ⟨j, hj, he⟩ := (mem_history_iff m k).mp hm
    exact ⟨j, by omega, he⟩
  · refine ⟨k + 1, le_rfl, ?_⟩
    rw [position_succ, h]
    simp [hm]

private theorem visited_of_power_two {m r : ℕ}
    (h : ∃ k, position k = 2 ^ r * m) : ∃ j, position j = m := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    obtain ⟨k, hk⟩ := h
    have he : position k = 2 * (2 ^ r * m) := by rw [hk, pow_succ]; ring
    obtain ⟨j, _, hj⟩ := visited_of_double he
    exact ih ⟨j, hj⟩

private theorem eventually_avoids (m : ℕ) :
    ∃ N, ∀ k ≥ N, position k ≠ m := by
  by_cases h : ∃ j, position j = m
  · obtain ⟨j, hj⟩ := h
    refine ⟨max (j + 1) (m + 1), ?_⟩
    intro k hk
    have hjk : j + 1 ≤ k := (le_max_left _ _).trans hk
    have hmk : m + 1 ≤ k := (le_max_right _ _).trans hk
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    have hseen := (mem_history_iff m l).mpr ⟨j, by omega, hj⟩
    rw [position_succ]
    split
    · rename_i hhalf
      exact fun he => hhalf.2 (he.symm ▸ hseen)
    · omega
  · exact ⟨0, fun k _ hk => h ⟨k, hk⟩⟩

/-- Regardless of surjectivity, the walk eventually leaves every bounded interval. -/
theorem eventually_above (B : ℕ) : ∃ N, ∀ k ≥ N, B < position k := by
  induction B with
  | zero =>
    obtain ⟨N, hN⟩ := eventually_avoids 0
    exact ⟨N, fun k hk => Nat.pos_of_ne_zero (hN k hk)⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := eventually_avoids (B + 1)
    exact ⟨max N M, fun k hk => by
      have h₁ := hN k ((le_max_left _ _).trans hk)
      have h₂ := hM k ((le_max_right _ _).trans hk)
      omega⟩

/-- Surjectivity is equivalent to infinitely many visits to every odd dyadic chain. -/
theorem target_iff_infinite_chain_visits :
    (type_of% @OMA.S_oeis_a400940.main) ↔
      ∀ q : ℕ, Odd q → {k : ℕ | ∃ r, position k = 2 ^ r * q}.Infinite := by
  constructor
  · intro h q hq
    rw [Set.infinite_iff_exists_gt]
    intro N
    let B := (Finset.range (N + 1)).sup position
    obtain ⟨k, hk⟩ := h (2 ^ (B + 1) * q) (by
      exact Nat.mul_pos (by positivity) hq.pos)
    change position k = 2 ^ (B + 1) * q at hk
    refine ⟨k, ⟨B + 1, hk⟩, ?_⟩
    by_contra! hle
    have hb : position k ≤ B := Finset.le_sup (Finset.mem_range.mpr (by omega))
    have hpow : 2 ^ B ≤ 2 ^ (B + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 2 ^ (B + 1) * 1 ≤ 2 ^ (B + 1) * q :=
      Nat.mul_le_mul_left _ hq.pos
    have hbig : B < 2 ^ (B + 1) * q := (Nat.lt_two_pow_self (n := B)).trans_le
      (hpow.trans (by simpa using hmul))
    omega
  · intro h m hm
    obtain ⟨r, q, hq, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
    obtain ⟨N, hN⟩ := eventually_above (2 ^ r * q)
    obtain ⟨k, ⟨s, hs⟩, hk⟩ := Set.infinite_iff_exists_gt.mp (h q hq) N
    have hbig := hN k hk.le
    have hrs : r ≤ s := by
      by_contra! hlt
      have hm := Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by decide : 0 < 2) hlt.le)
      omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
    apply visited_of_power_two (r := d)
    exact ⟨k, by rw [hs, pow_add]; ring⟩

end A400940
