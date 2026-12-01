import Direct594

namespace OMA.S_oeis_a383586

theorem exactBoundary (S d : ℕ) (upper : diameterAtMost S (d + 1))
    (lower : ¬ diameterAtMost S d) : hasDiameter S (d + 1) := by
  refine ⟨upper, fun e he h => lower ?_⟩
  intro a ha
  have grow (n : ℕ) : canEmptyWithin (e + n) a := by
    induction n with
    | zero => exact h a ha
    | succ n ih => exact canEmptyWithin_succ ih
  simpa [Nat.add_sub_of_le (show e ≤ d by omega)] using grow (d - e)


theorem dominant_pour {a b : State} (large : Fin 4)
    (dominates : ∀ i, i ≠ large → a i < a large)
    (positive : 0 < a large) (move : pour a b) :
    0 < b large ∧ (∀ i, i ≠ large → b i ≤ 2 * a i) ∧
      (b large = a large ∨ ∃ i, i ≠ large ∧
        b large = a large - a i ∧ b i = 2 * a i) := by
  obtain ⟨i, j, distinct, ordered, rfl⟩ := move
  have hi : i ≠ large := by
    intro he
    subst i
    exact (Nat.not_lt_of_ge ordered) (dominates j (Ne.symm distinct))
  refine ⟨?_, ?_, ?_⟩
  · by_cases hj : j = large
    · subst j
      simpa using Nat.sub_pos_of_lt (dominates i distinct)
    · simpa [Function.update_of_ne (Ne.symm hj), Function.update_of_ne (Ne.symm hi)]
        using positive
  · intro k _
    by_cases hj : k = j
    · subst k
      simp
      omega
    · by_cases hk : k = i
      · subst k
        simp [Function.update_of_ne hj]
      · simp [Function.update_of_ne hj, Function.update_of_ne hk]
        omega
  · by_cases hj : j = large
    · subst j
      exact Or.inr ⟨i, hi, by simp, by simp [Function.update_of_ne distinct]⟩
    · exact Or.inl (by simp [Function.update_of_ne (Ne.symm hj),
        Function.update_of_ne (Ne.symm hi)])

theorem dominant_pour_budget {a b : State} (large : Fin 4) (m budget : ℕ)
    (small : ∀ i, i ≠ large → a i ≤ m)
    (reserve : (2 * budget + 1) * m < a large) (move : pour a b) :
    (∀ i, i ≠ large → b i ≤ 2 * m) ∧ budget * (2 * m) < b large := by
  have reserve' : budget * (2 * m) + m < a large := by
    convert reserve using 1
    ring
  have dominates (i : Fin 4) (hi : i ≠ large) : a i < a large := by
    have := small i hi
    omega
  obtain ⟨_, growth, stays | ⟨i, hi, donates, _⟩⟩ :=
    dominant_pour large dominates (by omega) move
  · exact ⟨fun i hi => (growth i hi).trans (Nat.mul_le_mul_left 2 (small i hi)),
      by omega⟩
  · exact ⟨fun j hj => (growth j hj).trans (Nat.mul_le_mul_left 2 (small j hj)),
      by have := small i hi; omega⟩

/-- In the auxiliary game, a designated donor can supply any smaller vessel. -/
def auxiliarySafe (large : Fin 4) : ℕ → State → Prop
  | 0, a => ∀ i, i ≠ large → 0 < a i
  | d + 1, a => (∀ i, i ≠ large → 0 < a i) ∧
      ∀ i j : Fin 4, i ≠ large → i ≠ j → (j = large ∨ a i ≤ a j) →
        auxiliarySafe large d
          (Function.update (Function.update a i (2 * a i)) j (a j - a i))

def reserveFactor : ℕ → ℕ
  | 0 => 0
  | d + 1 => 2 * reserveFactor d + 1

theorem auxiliarySafe_blocks (large : Fin 4) (d m : ℕ) (a : State)
    (small : ∀ i, i ≠ large → a i ≤ m)
    (reserve : reserveFactor d * m < a large)
    (safe : auxiliarySafe large d a) : ¬ canEmptyWithin d a := by
  induction d generalizing a m with
  | zero =>
    rintro ⟨i, hi⟩
    by_cases h : i = large
    · subst i
      omega
    · exact (Nat.ne_of_gt (safe i h)) hi
  | succ d ih =>
    rw [reserveFactor] at reserve
    rintro (⟨i, hi⟩ | ⟨b, move, reach⟩)
    · by_cases h : i = large
      · subst i
        omega
      · exact (Nat.ne_of_gt (safe.1 i h)) hi
    · obtain ⟨growth, remaining⟩ := dominant_pour_budget large m (reserveFactor d)
        small reserve move
      obtain ⟨i, j, distinct, ordered, rfl⟩ := move
      have hi : i ≠ large := by
        intro he
        subst i
        have := small j (Ne.symm distinct)
        have hm : m ≤ (2 * reserveFactor d + 1) * m := by
          calc
            m = 1 * m := by simp
            _ ≤ _ := Nat.mul_le_mul_right m (by omega)
        omega
      exact ih (2 * m) _ growth remaining (safe.2 i j hi distinct (Or.inr ordered)) reach

theorem auxiliarySafe_congr (large : Fin 4) (d : ℕ) {a b : State}
    (same : ∀ i, i ≠ large → a i = b i) :
    auxiliarySafe large d a → auxiliarySafe large d b := by
  induction d generalizing a b with
  | zero =>
    intro safe i hi
    rw [← same i hi]
    exact safe i hi
  | succ d ih =>
    intro safe
    refine ⟨fun i hi => (same i hi) ▸ safe.1 i hi, ?_⟩
    intro i j hi distinct legal
    have allowed : j = large ∨ a i ≤ a j := by
      by_cases hj : j = large
      · exact Or.inl hj
      · simpa [hj, same i hi, same j hj] using legal
    apply ih _ (safe.2 i j hi distinct allowed)
    intro k hk
    by_cases kj : k = j
    · subst k
      simp [same i hi, same j hk]
    · by_cases ki : k = i
      · subst k
        simp [Function.update_of_ne distinct, same i hi]
      · simp [Function.update_of_ne kj, Function.update_of_ne ki, same k hk]

def auxiliaryCheck (large : Fin 4) : ℕ → State → Bool
  | 0, a => (List.finRange 4).all fun i => decide (i ≠ large → 0 < a i)
  | d + 1, a =>
    ((List.finRange 4).all fun i => decide (i ≠ large → 0 < a i)) &&
      (List.finRange 4).all fun i => (List.finRange 4).all fun j =>
        if i ≠ large ∧ i ≠ j ∧ (j = large ∨ a i ≤ a j) then
          auxiliaryCheck large d
            (Function.update (Function.update a i (2 * a i)) j (a j - a i))
        else true

theorem auxiliaryCheck_spec (large : Fin 4) (d : ℕ) (a : State) :
    auxiliaryCheck large d a = true ↔ auxiliarySafe large d a := by
  induction d generalizing a with
  | zero => simp [auxiliaryCheck, auxiliarySafe, List.all_eq_true]; grind
  | succ d ih =>
    simp [auxiliaryCheck, auxiliarySafe, List.all_eq_true, ih]
    grind


theorem auxiliaryTail (d x y z S m : ℕ) (hx : x ≤ m) (hy : y ≤ m) (hz : z ≤ m)
    (reserve : x + y + z + reserveFactor d * m < S)
    (safe : auxiliarySafe 3 d ![x, y, z, 0]) : ¬ diameterAtMost S d := by
  intro upper
  let a : State := ![x, y, z, S - x - y - z]
  have sum_eq : total a = S := by
    simp [a, total, Fin.sum_univ_four]
    omega
  have ha : auxiliarySafe 3 d a := by
    apply auxiliarySafe_congr 3 d _ safe
    intro i hi
    fin_cases i <;> simp_all [a]
  apply auxiliarySafe_blocks 3 d m a _ _ ha (upper a sum_eq)
  · intro i hi
    fin_cases i <;> simp_all [a]
  · change reserveFactor d * m < S - x - y - z
    omega


theorem depthSixLower : ¬ diameterAtMost 472 5 := by
  intro upper
  have reached := upper ![31, 37, 133, 271] (by decide)
  exact (by decide +kernel : canEmptyCheckFast 5 ![31, 37, 133, 271] ≠ true)
    ((canEmptyCheckFast_spec _ _).mpr reached)


set_option maxHeartbeats 0 in
private theorem depthSixBranch0 : auxiliarySafe 3 5 ![54, 19, 53, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSixBranch1 : auxiliarySafe 3 5 ![54, 46, 26, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSixBranch2 : auxiliarySafe 3 5 ![54, 46, 53, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSixBranch3 : auxiliarySafe 3 5 ![27, 92, 7, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSixBranch4 : auxiliarySafe 3 5 ![27, 92, 53, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

set_option maxHeartbeats 0 in
private theorem depthSixBranch5 : auxiliarySafe 3 5 ![27, 46, 106, 0] :=
  (auxiliaryCheck_spec 3 5 _).mp (by decide)

theorem depthSixAuxSafe : auxiliarySafe 3 6 ![27, 46, 53, 0] := by
  constructor
  · intro i hi
    fin_cases i <;> simp_all
  · intro i j hi distinct legal
    fin_cases i <;> fin_cases j <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSixBranch0
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSixBranch1
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSixBranch2
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSixBranch3
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSixBranch4
      intro k hk
      fin_cases k <;> simp_all
    · apply auxiliarySafe_congr 3 5 _ depthSixBranch5
      intro k hk
      fin_cases k <;> simp_all

theorem depthSixTail (S : ℕ) (hs : 3465 < S) : ¬ diameterAtMost S 6 :=
  auxiliaryTail 6 27 46 53 S 53 (by decide) (by decide) (by decide) hs depthSixAuxSafe


theorem lastDiameter_six_of_parts (upper : diameterAtMost 472 6)
    (finite : ∀ S : ℕ, 473 ≤ S → S ≤ 3465 → ¬ diameterAtMost S 6) :
    hasDiameter 472 6 ∧ ∀ S : ℕ, 472 < S → ¬ hasDiameter S 6 := by
  refine ⟨exactBoundary 472 5 upper depthSixLower, ?_⟩
  intro S hs reached
  by_cases tail : 3465 < S
  · exact depthSixTail S tail reached.1
  · exact finite S (by omega) (by omega) reached.1

end OMA.S_oeis_a383586
