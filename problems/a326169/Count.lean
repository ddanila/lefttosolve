import Proof
import Cycle

namespace A326169

open OMA.S_oeis_a326169

private instance (t : ℕ) : Decidable (matesAt t) :=
  inferInstanceAs (Decidable (hasMating (colony t) = true))

def prefixCount : ℕ → Colony → ℕ
  | 0, _ => 0
  | k + 1, s => (if hasMating s then 1 else 0) + prefixCount k (step s)

theorem prefixCount_spec (k start : ℕ) :
    Nat.count matesAt (start + k) =
      Nat.count matesAt start + prefixCount k (colony start) := by
  induction k generalizing start with
  | zero => simp [prefixCount]
  | succ k ih =>
    rw [show start + (k + 1) = (start + 1) + k by omega, ih,
      Nat.count_succ, prefixCount]
    simp only [Nat.add_assoc, colony]; rfl

def allMating : ℕ → Colony → Bool
  | 0, _ => true
  | k + 1, s => hasMating s && allMating k (step s)

theorem allMating_sound (k start : ℕ) (h : allMating k (colony start) = true) :
    ∀ t < k, matesAt (start + t) := by
  induction k generalizing start with
  | zero => omega
  | succ k ih =>
    simp only [allMating, Bool.and_eq_true] at h
    intro t ht
    cases t with
    | zero => simpa only [Nat.add_zero, matesAt] using h.1
    | succ t =>
      rw [show start + (t + 1) = start + 1 + t by omega]
      exact ih (start + 1) h.2 t (by omega)

/-- Twenty-seven events before iteration 156, followed by uninterrupted
mating, give the conjectured offset-one sequence. -/
theorem nth_of_prefix_and_tail
    (hcount : prefixCount 156 initial = 27) (htail : ∀ t, 156 ≤ t → matesAt t) :
    ∀ n, 28 ≤ n → Nat.nth matesAt (n - 1) = n + 128 := by
  have base : Nat.count matesAt 156 = 27 := by
    simpa [colony, hcount] using prefixCount_spec 156 0
  have counts (k : ℕ) : Nat.count matesAt (156 + k) = 27 + k := by
    induction k with
    | zero => simpa using base
    | succ k ih =>
      rw [← Nat.add_assoc, Nat.count_succ, if_pos (htail _ (by omega)), ih, Nat.add_assoc]
  intro n hn
  have he : Nat.count matesAt (n + 128) = n - 1 := by
    rw [show n + 128 = 156 + (n - 28) by omega, counts]
    omega
  rw [← he]
  exact Nat.nth_count (htail _ (by omega))

/-- Three concrete checks suffice for the full offset-one claim. -/
theorem finish
    (hcount : prefixCount 156 initial = 27)
    (hgap : allMating 68 (colony 156) = true)
    (hentry : startsCycle (colony 224) = true) :
    ∀ n, 28 ≤ n → Nat.nth matesAt (n - 1) = n + 128 := by
  apply nth_of_prefix_and_tail hcount
  intro t ht
  by_cases h : 224 ≤ t
  · exact mating_from_224 hentry t h
  · have he : t = 156 + (t - 156) := by omega
    rw [he]
    exact allMating_sound 68 156 hgap _ (by omega)

end A326169
