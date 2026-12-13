import OMAStatements.S_oeis_a074636
import Alternation

open OMA.S_oeis_a074636

namespace Alternation

theorem tail_orbit (n k : ℕ) (hk : 0 < k) : Orbit k (fun i => b n (k+i)) := by
  intro i
  simp only [← Nat.add_assoc, step]
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k+i ≠ 0 by omega)
  rw [← Nat.cast_add, hj]
  simp [b]

/-- Every putative counterexample has arbitrarily late inner and outer
visits, with an explicit bound on waiting for the latter. -/
theorem necessary {n : ℕ} (h : ∀ t : ℕ, 1 ≤ t → b n t ≠ 0) (k : ℕ) (hk : 0 < k) :
    (∃ i : ℕ, b n (k+i) ^ 2 ≤ (k:ℤ)+i) ∧
    (∃ i ≤ Nat.log 4 k + 5, (k:ℤ)+i < b n (k+i) ^ 2) :=
  excursions hk (tail_orbit n k hk) (fun i => h (k+i) (by omega))

#print axioms necessary

theorem within {n k : ℕ} (hk : 576 ≤ k)
    (band : ∀ i ≤ Nat.log 4 k + 7, 2*b n (k+i)^2 ≤ 3*((k:ℤ)+i)) :
    ∃ i ≤ Nat.log 4 k + 6, b n (k+i) = 0 := by
  by_contra! h
  obtain ⟨i, hi, outside⟩ := large_excursion hk (tail_orbit n k (by omega)) h
  exact (band i hi).not_gt outside

/-- A single short window inside a wider band suffices for termination. -/
theorem window (n : ℕ) :
    (∃ t : ℕ, 1 ≤ t ∧ b n t = 0) ↔
      ∃ k : ℕ, 576 ≤ k ∧ ∀ i ≤ Nat.log 4 k + 7, 2*b n (k+i)^2 ≤ 3*((k:ℤ)+i) := by
  constructor
  · rintro ⟨t, ht, hit⟩
    have stay (j : ℕ) : b n (t+j) = 0 := by
      induction j with
      | zero => exact hit
      | succ j ih =>
        have a := tail_orbit n t ht j
        simp only at a
        rw [a, ih]
        simp [step]
    refine ⟨t+576, by omega, fun i _ => ?_⟩
    rw [Nat.add_assoc, stay]
    simp
    omega
  · rintro ⟨k, hk, band⟩
    obtain ⟨i, _, hit⟩ := within hk band
    exact ⟨k+i, by omega, hit⟩

#print axioms within
#print axioms window

end Alternation
