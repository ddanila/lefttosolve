import Mathlib

namespace LocalDigits

def LeastCopy (digits : ℕ → ℕ) : Prop :=
  ∀ i, digits i < 10 ∧
    IsLeast {r : ℕ | ∃ j ≠ i, digits j = digits i ∧ Nat.dist i j = r} (digits i + 1)

/-- At the newly read position, reject nearby repeats and check every
older digit whose deadline has just arrived. -/
def ChecksAt (digits : ℕ → ℕ) (n : ℕ) : Prop :=
  digits n < 10 ∧
    (∀ i < n, digits i = digits n → digits n + 1 ≤ n - i) ∧
    (∀ i < n, i + (digits i + 1) = n →
      digits n = digits i ∨
        (digits i + 1 ≤ i ∧ digits (i - (digits i + 1)) = digits i))

theorem leastCopy_iff_checksAt (digits : ℕ → ℕ) :
    LeastCopy digits ↔ ∀ n, ChecksAt digits n := by
  constructor
  · intro legal n
    refine ⟨(legal n).1, ?_, ?_⟩
    · intro i earlier same
      have far : digits n + 1 ≤ Nat.dist n i :=
        (legal n).2.2 ⟨i, earlier.ne, same, rfl⟩
      simpa [Nat.dist_eq_sub_of_le_right earlier.le] using far
    · intro i earlier deadline
      obtain ⟨j, different, same, distance⟩ := (legal i).2.1
      by_cases right : i ≤ j
      · rw [Nat.dist_eq_sub_of_le right] at distance
        have atDeadline : j = n := by omega
        exact Or.inl (atDeadline ▸ same)
      · have left : j ≤ i := by omega
        rw [Nat.dist_eq_sub_of_le_right left] at distance
        have exactLeft : j = i - (digits i + 1) := by omega
        exact Or.inr ⟨by omega, exactLeft ▸ same⟩
  · intro checks i
    refine ⟨(checks i).1, ?_, ?_⟩
    · let n := i + (digits i + 1)
      have later : i < n := by dsimp [n]; omega
      rcases (checks n).2.2 i later rfl with same | ⟨room, same⟩
      · refine ⟨n, later.ne.symm, same, ?_⟩
        rw [Nat.dist_eq_sub_of_le later.le]
        dsimp [n]
        omega
      · refine ⟨i - (digits i + 1), by omega, same, ?_⟩
        rw [Nat.dist_eq_sub_of_le_right (Nat.sub_le _ _)]
        omega
    · rintro distance ⟨j, different, same, rfl⟩
      by_cases left : j < i
      · rw [Nat.dist_eq_sub_of_le_right left.le]
        exact (checks i).2.1 j left same
      · have right : i < j := by omega
        rw [Nat.dist_eq_sub_of_le right.le]
        simpa [same] using (checks j).2.1 i right same.symm

/-- Once earlier digits are known to be decimal, the check at a position
depends only on that digit and the twenty preceding positions. -/
theorem checksAt_congr (left right : ℕ → ℕ) (n : ℕ)
    (leftDigits : ∀ i < n, left i < 10) (rightDigits : ∀ i < n, right i < 10)
    (agree : ∀ i ≤ n, n ≤ i + 20 → left i = right i) :
    ChecksAt left n ↔ ChecksAt right n := by
  have transfer (a b : ℕ → ℕ) (bDigits : ∀ i < n, b i < 10)
      (equal : ∀ i ≤ n, n ≤ i + 20 → a i = b i)
      (checked : ChecksAt a n) : ChecksAt b n := by
    have sameCurrent := equal n le_rfl (by omega)
    have currentBound : b n < 10 := sameCurrent ▸ checked.1
    refine ⟨currentBound, ?_, ?_⟩
    · intro i earlier same
      by_cases near : n ≤ i + 20
      · have sameOld := equal i earlier.le near
        rw [← sameCurrent, ← sameOld] at same
        rw [← sameCurrent]
        exact checked.2.1 i earlier same
      · omega
    · intro i earlier deadline
      have digitBound := bDigits i earlier
      have sameOld := equal i earlier.le (by omega)
      have oldDeadline : i + (a i + 1) = n := by rw [sameOld]; exact deadline
      rcases checked.2.2 i earlier oldDeadline with same | ⟨room, same⟩
      · exact Or.inl (sameCurrent.symm.trans (same.trans sameOld))
      · have oldRoom : b i + 1 ≤ i := by omega
        have partner := equal (i - (b i + 1)) (by omega) (by omega)
        rw [sameOld] at same
        exact Or.inr ⟨oldRoom, partner.symm.trans same⟩
  exact ⟨transfer left right rightDigits agree,
    transfer right left leftDigits (fun i hi hnear => (agree i hi hnear).symm)⟩

end LocalDigits
