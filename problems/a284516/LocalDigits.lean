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


def PriorCopy (digits : ℕ → ℕ) (n digit age : ℕ) : Prop :=
  0 < age ∧ age ≤ digit + 1 ∧ age ≤ n ∧ digits (n - age) = digit

/-- Zero means there is no relevant earlier copy. -/
noncomputable def recentAge (digits : ℕ → ℕ) (n digit : ℕ) : ℕ := by
  classical
  exact if found : ∃ age, PriorCopy digits n digit age then Nat.find found else 0

theorem recentAge_spec (digits : ℕ → ℕ) (n digit : ℕ) :
    (recentAge digits n digit = 0 ∧ ¬ ∃ age, PriorCopy digits n digit age) ∨
      (PriorCopy digits n digit (recentAge digits n digit) ∧
        ∀ age, PriorCopy digits n digit age → recentAge digits n digit ≤ age) := by
  classical
  unfold recentAge
  split
  · rename_i found
    exact Or.inr ⟨Nat.find_spec found, fun _ prior => Nat.find_min' found prior⟩
  · rename_i missing
    exact Or.inl ⟨rfl, missing⟩

theorem due_copy_is_latest (digits : ℕ → ℕ) (n i : ℕ)
    (earlier : i < n) (deadline : i + (digits i + 1) = n)
    (prefixLegal : ∀ j < n, ChecksAt digits j) :
    recentAge digits n (digits i) = digits i + 1 := by
  have due : PriorCopy digits n (digits i) (digits i + 1) := by
    refine ⟨by omega, le_rfl, by omega, ?_⟩
    rw [show n - (digits i + 1) = i by omega]
  rcases recentAge_spec digits n (digits i) with ⟨_, missing⟩ | ⟨latest, minimum⟩
  · exact (missing ⟨_, due⟩).elim
  · have atMost := minimum _ due
    rcases latest with ⟨positive, bounded, inRange, same⟩
    by_contra unequal
    have later : i < n - recentAge digits n (digits i) := by omega
    have beforeNow : n - recentAge digits n (digits i) < n := by omega
    have separation := (prefixLegal _ beforeNow).2.1 i later same.symm
    rw [same] at separation
    omega

/-- The selected digit must clear its cooldown. Every other digit whose
latest copy is due now must already have a left partner. -/
def LatestChecks (digits : ℕ → ℕ) (n : ℕ) : Prop :=
  digits n < 10 ∧
    (recentAge digits n (digits n) = 0 ∨ recentAge digits n (digits n) = digits n + 1) ∧
    ∀ digit, digit ≠ digits n → recentAge digits n digit = digit + 1 →
      digit + 1 ≤ n - (digit + 1) ∧ digits (n - (digit + 1) - (digit + 1)) = digit

theorem checksAt_iff_latest (digits : ℕ → ℕ) (n : ℕ)
    (prefixLegal : ∀ i < n, ChecksAt digits i) :
    ChecksAt digits n ↔ LatestChecks digits n := by
  constructor
  · intro checks
    refine ⟨checks.1, ?_, ?_⟩
    · rcases recentAge_spec digits n (digits n) with ⟨zero, _⟩ | ⟨latest, _⟩
      · exact Or.inl zero
      · rcases latest with ⟨positive, bounded, inRange, same⟩
        have separation := checks.2.1 _ (by omega) same
        exact Or.inr (by omega)
    · intro digit notChosen due
      rcases recentAge_spec digits n digit with ⟨zero, _⟩ | ⟨latest, _⟩
      · omega
      · rw [due] at latest
        rcases latest with ⟨_, _, inRange, same⟩
        have earlier : n - (digit + 1) < n := by omega
        have deadline : n - (digit + 1) + (digits (n - (digit + 1)) + 1) = n := by
          rw [same]
          omega
        rcases checks.2.2 _ earlier deadline with chosen | ⟨room, partner⟩
        · exact (notChosen (same.symm.trans chosen.symm)).elim
        · simpa [same] using And.intro room partner
  · intro latest
    refine ⟨latest.1, ?_, ?_⟩
    · intro i earlier same
      by_contra tooClose
      have prior : PriorCopy digits n (digits n) (n - i) := by
        refine ⟨by omega, by omega, by omega, ?_⟩
        rw [show n - (n - i) = i by omega]
        exact same
      rcases recentAge_spec digits n (digits n) with ⟨_, missing⟩ | ⟨copy, minimum⟩
      · exact missing ⟨_, prior⟩
      · have positive := copy.1
        have bound := minimum _ prior
        rcases latest.2.1 with zero | atDeadline <;> omega
    · intro i earlier deadline
      by_cases chosen : digits n = digits i
      · exact Or.inl chosen
      · have due := due_copy_is_latest digits n i earlier deadline prefixLegal
        have partner := latest.2.2 (digits i) (Ne.symm chosen) due
        rw [show n - (digits i + 1) = i by omega] at partner
        exact Or.inr partner

theorem recentAge_append_chosen (digits : ℕ → ℕ) (n digit : ℕ)
    (chosen : digits n = digit) : recentAge digits (n + 1) digit = 1 := by
  have copy : PriorCopy digits (n + 1) digit 1 := by
    exact ⟨by omega, by omega, by omega, by simpa using chosen⟩
  rcases recentAge_spec digits (n + 1) digit with ⟨_, missing⟩ | ⟨latest, minimum⟩
  · exact (missing ⟨1, copy⟩).elim
  · have positive := latest.1
    have bound := minimum 1 copy
    omega

theorem recentAge_append_other (digits : ℕ → ℕ) (n digit : ℕ)
    (other : digits n ≠ digit) :
    recentAge digits (n + 1) digit =
      if 0 < recentAge digits n digit ∧ recentAge digits n digit < digit + 1
      then recentAge digits n digit + 1 else 0 := by
  have back (age : ℕ) (copy : PriorCopy digits (n + 1) digit age) :
      1 < age ∧ PriorCopy digits n digit (age - 1) ∧ age - 1 < digit + 1 := by
    rcases copy with ⟨positive, bounded, inRange, same⟩
    have later : 1 < age := by
      by_contra h
      rw [show age = 1 by omega, show n + 1 - 1 = n by omega] at same
      exact other same
    refine ⟨later, ⟨by omega, by omega, by omega, ?_⟩, by omega⟩
    rwa [show n - (age - 1) = n + 1 - age by omega]
  have forward (age : ℕ) (copy : PriorCopy digits n digit age)
      (within : age < digit + 1) : PriorCopy digits (n + 1) digit (age + 1) := by
    rcases copy with ⟨positive, bounded, inRange, same⟩
    exact ⟨by omega, by omega, by omega, by simpa using same⟩
  rcases recentAge_spec digits n digit with ⟨zero, missing⟩ | ⟨old, oldMinimum⟩
  · simp only [zero, Nat.lt_irrefl, false_and, if_false]
    rcases recentAge_spec digits (n + 1) digit with ⟨zero, _⟩ | ⟨new, _⟩
    · exact zero
    · exact (missing ⟨_, (back _ new).2.1⟩).elim
  · by_cases within : recentAge digits n digit < digit + 1
    · rw [if_pos ⟨old.1, within⟩]
      have candidate := forward _ old within
      rcases recentAge_spec digits (n + 1) digit with ⟨_, missing⟩ | ⟨new, newMinimum⟩
      · exact (missing ⟨_, candidate⟩).elim
      · obtain ⟨positive, predecessor, _⟩ := back _ new
        have lower := oldMinimum _ predecessor
        have upper := newMinimum _ candidate
        omega
    · rw [if_neg (fun h => within h.2)]
      rcases recentAge_spec digits (n + 1) digit with ⟨zero, _⟩ | ⟨new, _⟩
      · exact zero
      · obtain ⟨_, predecessor, inside⟩ := back _ new
        have bound := oldMinimum _ predecessor
        omega

/-- On a legal append, the new copy has a left partner exactly when
the previous copy was due. -/
theorem chosen_left_partner_iff_due (digits : ℕ → ℕ) (n : ℕ)
    (prefixLegal : ∀ i < n, ChecksAt digits i) (legal : ChecksAt digits n) :
    PriorCopy digits n (digits n) (digits n + 1) ↔
      recentAge digits n (digits n) = digits n + 1 := by
  constructor
  · intro partner
    have cooldown := ((checksAt_iff_latest digits n prefixLegal).mp legal).2.1
    rcases recentAge_spec digits n (digits n) with ⟨_, missing⟩ | ⟨copy, _⟩
    · exact (missing ⟨_, partner⟩).elim
    · rcases cooldown with zero | due
      · have positive := copy.1
        omega
      · exact due
  · intro due
    rcases recentAge_spec digits n (digits n) with ⟨zero, _⟩ | ⟨copy, _⟩
    · omega
    · rwa [due] at copy

/-- The copy at the given age already meets its exact-distance
requirement on the left. -/
def HasLeftPartner (digits : ℕ → ℕ) (n digit age : ℕ) : Prop :=
  digit + 1 ≤ n - age ∧ digits (n - age - (digit + 1)) = digit

theorem retained_left_partner (digits : ℕ → ℕ) (n digit : ℕ)
    (other : digits n ≠ digit)
    (keep : 0 < recentAge digits n digit ∧ recentAge digits n digit < digit + 1) :
    HasLeftPartner digits (n + 1) digit (recentAge digits (n + 1) digit) ↔
      HasLeftPartner digits n digit (recentAge digits n digit) := by
  rw [recentAge_append_other digits n digit other, if_pos keep]
  simp [HasLeftPartner]

theorem selected_left_partner (digits : ℕ → ℕ) (n : ℕ)
    (prefixLegal : ∀ i < n, ChecksAt digits i) (legal : ChecksAt digits n) :
    HasLeftPartner digits (n + 1) (digits n) (recentAge digits (n + 1) (digits n)) ↔
      recentAge digits n (digits n) = digits n + 1 := by
  rw [recentAge_append_chosen digits n (digits n) rfl]
  rw [← chosen_left_partner_iff_due digits n prefixLegal legal]
  simp [HasLeftPartner, PriorCopy]

end LocalDigits
