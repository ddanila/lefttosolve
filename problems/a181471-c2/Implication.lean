import Mathlib

/-!
Comparison for A181471, corrected question. Michael M. Ross, Minimal Repair
of Largest Prime Factors in Short Blocks, Lemma 7, Corollary 11 and Table 3,
doi:10.5281/zenodo.24807960. The two published counts and the finite
arithmetic checks on doi:10.5281/zenodo.24830864 are inputs.
-/

namespace A181471

noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {k : ℕ | 2 ≤ k ∧ Nat.nth Nat.Prime (n - 1) ∣ k ^ 2 - 1 ∧
    ∀ q : ℕ, q.Prime → q ∣ k ^ 2 - 1 → q ≤ Nat.nth Nat.Prime (n - 1)}

def pairs : Set ℕ := {b | b * (b + 1) ∈ Nat.smoothNumbers 152}
def census : Set ℕ := {k | 2 ≤ k ∧ k ^ 2 - 1 ∈ Nat.smoothNumbers 152}
def evens : Set ℕ := {k | k ∈ census ∧ k % 2 = 0}
def centre (b : ℕ) := 2 * b + 1

theorem union_census : census = (centre '' pairs) ∪ evens := by
  have eq (b : ℕ) : (2 * b + 1)^2 - 1 = 4 * (b * (b + 1)) := by
    apply Nat.sub_eq_of_eq_add
    ring
  ext k
  constructor
  · intro hk
    obtain ⟨le, sm⟩ := hk
    by_cases h : k % 2 = 0
    · exact Or.inr ⟨⟨le, sm⟩, h⟩
    · have he : centre (k / 2) = k := by unfold centre; omega
      refine Or.inl ⟨k / 2, ?_, he⟩
      have hh : (2 * (k / 2) + 1) ^ 2 - 1 ∈ Nat.smoothNumbers 152 := by
        change centre (k / 2) ^ 2 - 1 ∈ Nat.smoothNumbers 152
        rwa [he]
      rw [eq] at hh
      exact Nat.mem_smoothNumbers_of_dvd hh (dvd_mul_left _ _)
  · rintro (⟨b, hb, rfl⟩ | he)
    · change b * (b + 1) ∈ Nat.smoothNumbers 152 at hb
      have pos := Nat.ne_zero_of_mem_smoothNumbers hb
      have nz : b ≠ 0 := left_ne_zero_of_mul pos
      change 2 ≤ 2 * b + 1 ∧ (2 * b + 1)^2 - 1 ∈ Nat.smoothNumbers 152
      rw [eq]
      exact ⟨by omega, Nat.mul_mem_smoothNumbers
        (Nat.mem_smoothNumbers_of_lt (by decide) (by decide)) hb⟩
    · exact he.1

theorem cardinal (oddRows : pairs.ncard = 86125) (evenRows : evens.ncard = 18039) :
    census.ncard = 104164 := by
  have inj : Function.Injective centre := by
    intro x y he
    unfold centre at he
    omega
  have disj : Disjoint (centre '' pairs) evens := by
    refine Set.disjoint_left.mpr ?_
    rintro k ⟨b, _, rfl⟩ e
    have h : (2 * b + 1) % 2 = 0 := e.2
    omega
  have h₁ := Set.finite_of_ncard_pos (show 0 < pairs.ncard by omega)
  have h₂ := Set.finite_of_ncard_pos (show 0 < evens.ncard by omega)
  rw [union_census, Set.ncard_union_eq disj (h₁.image _) h₂,
    Set.ncard_image_of_injective pairs inj, oddRows, evenRows]

def below (p k : ℕ) : Prop := p ∣ k ^ 2 - 1 ∧ k ^ 2 - 1 ∈ Nat.smoothNumbers (p + 1)

noncomputable def count (T : Finset ℕ) (p : ℕ) :=
  Set.ncard {k : ℕ | k ∈ T ∧ below p k}

theorem read_row {T : Finset ℕ} (ht : (↑T : Set ℕ) = census) {p n : ℕ}
    (idx : Nat.nth Nat.Prime (n - 1) = p) (le : p ≤ 151) : a n = count T p := by
  unfold a count
  rw [idx]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, ← Finset.mem_coe, ht, census, below]
  constructor
  · rintro ⟨hk, h, hmax⟩
    have sm : k^2 - 1 ∈ Nat.smoothNumbers (p + 1) :=
      Nat.mem_smoothNumbers'.mpr (fun q hp hd => Nat.lt_succ_iff.mpr (hmax q hp hd))
    exact ⟨⟨hk, Nat.smoothNumbers_mono (Nat.add_le_add_right le 1) sm⟩, h, sm⟩
  · rintro ⟨⟨hk, _⟩, h, sm⟩
    exact ⟨hk, h, fun q hp hd => Nat.lt_succ_iff.mp (Nat.mem_smoothNumbers'.mp sm q hp hd)⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem fromPublished {T : Finset ℕ} (oddRows : pairs.ncard = 86125)
    (evenRows : evens.ncard = 18039) (size : T.card = 104164) (valid : ∀ k ∈ T, k ∈ census)
    (h24 : count T 89 = 2371)
    (h25 : count T 97 = 2734)
    (h26 : count T 101 = 3360)
    (h27 : count T 103 = 4022)
    (h28 : count T 107 = 4637)
    (h29 : count T 109 = 5575)
    (h30 : count T 113 = 6424)
    (h31 : count T 127 = 7268)
    (h32 : count T 131 = 8351)
    (h33 : count T 137 = 9661) :
    a 24 = 2371 ∧ a 25 = 2734 ∧ a 26 = 3360 ∧ a 27 = 4022 ∧ a 28 = 4637 ∧
      a 29 = 5575 ∧ a 30 = 6424 ∧ a 31 = 7268 ∧ a 32 = 8351 ∧ a 33 = 9661 := by
  have h := cardinal oddRows evenRows
  have ht : (↑T : Set ℕ) = census := by
    refine Set.eq_of_subset_of_ncard_le (fun k hk => valid k hk) ?_ ?_
    · simpa only [Set.ncard_coe_finset, size] using h.le
    · exact Set.finite_of_ncard_pos (by rw [h]; decide)
  refine ⟨(read_row ht ?_ ?_).trans h24,
    (read_row ht ?_ ?_).trans h25,
    (read_row ht ?_ ?_).trans h26,
    (read_row ht ?_ ?_).trans h27,
    (read_row ht ?_ ?_).trans h28,
    (read_row ht ?_ ?_).trans h29,
    (read_row ht ?_ ?_).trans h30,
    (read_row ht ?_ ?_).trans h31,
    (read_row ht ?_ ?_).trans h32,
    (read_row ht ?_ ?_).trans h33⟩
  · rw [show 24 - 1 = Nat.count Nat.Prime 89 by decide]
    exact Nat.nth_count (by decide)
  · decide
  · rw [show 25 - 1 = Nat.count Nat.Prime 97 by decide]
    exact Nat.nth_count (by decide)
  · decide
  · rw [show 26 - 1 = Nat.count Nat.Prime 101 by decide]
    exact Nat.nth_count (by decide)
  · decide
  · rw [show 27 - 1 = Nat.count Nat.Prime 103 by decide]
    exact Nat.nth_count (by decide)
  · decide
  · rw [show 28 - 1 = Nat.count Nat.Prime 107 by decide]
    exact Nat.nth_count (by decide)
  · decide
  · rw [show 29 - 1 = Nat.count Nat.Prime 109 by decide]
    exact Nat.nth_count (by decide)
  · decide
  · rw [show 30 - 1 = Nat.count Nat.Prime 113 by decide]
    exact Nat.nth_count (by decide)
  · decide
  · rw [show 31 - 1 = Nat.count Nat.Prime 127 by decide]
    exact Nat.nth_count (by decide)
  · decide
  · rw [show 32 - 1 = Nat.count Nat.Prime 131 by decide]
    exact Nat.nth_count (by decide)
  · decide
  · rw [show 33 - 1 = Nat.count Nat.Prime 137 by decide]
    exact Nat.nth_count (by decide)
  · decide

#print axioms fromPublished

end A181471
