import OMAReductions.R_oeis_a383586_R1

namespace OMA.S_oeis_a383586

/-- A strictly largest vessel can only be a donor in a move that touches it.
It remains positive, and each other vessel grows by at most a factor of two. -/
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


end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

def tailTripleCheck : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, x, y, z => (x != 0) && (y != 0) && (z != 0)
  | d + 1, x, y, z =>
    (x != 0) && (y != 0) && (z != 0) &&
      (if x ≤ y then tailTripleCheck d (2*x) (y-x) z else true) &&
      (if x ≤ z then tailTripleCheck d (2*x) y (z-x) else true) &&
      tailTripleCheck d (2*x) y z &&
      (if y ≤ x then tailTripleCheck d (x-y) (2*y) z else true) &&
      (if y ≤ z then tailTripleCheck d x (2*y) (z-y) else true) &&
      tailTripleCheck d x (2*y) z &&
      (if z ≤ x then tailTripleCheck d (x-z) y (2*z) else true) &&
      (if z ≤ y then tailTripleCheck d x (y-z) (2*z) else true) &&
      tailTripleCheck d x y (2*z)

theorem tailTripleCheck_sound (d x y z r : ℕ)
    (checked : tailTripleCheck d x y z = true) :
    auxiliarySafe 3 d (![x, y, z, r] : State) := by
  induction d generalizing x y z r with
  | zero =>
    simp [tailTripleCheck, Bool.and_eq_true] at checked
    intro i hi
    fin_cases i <;> simp_all <;> omega
  | succ d ih =>
    simp only [tailTripleCheck, Bool.and_eq_true] at checked
    rcases checked with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hz⟩, xy⟩, xz⟩, xr⟩, yx⟩, yz⟩, yr⟩, zx⟩, zy⟩, zr⟩
    constructor
    · intro i hi
      fin_cases i <;> simp_all <;> omega
    · intro i j hi distinct legal
      fin_cases i <;> fin_cases j <;> simp_all
      · apply auxiliarySafe_congr 3 d _ (ih (2*x) (y-x) z 0 (xy.resolve_left (by omega)))
        intro k hk
        fin_cases k <;> simp_all
      · apply auxiliarySafe_congr 3 d _ (ih (2*x) y (z-x) 0 (xz.resolve_left (by omega)))
        intro k hk
        fin_cases k <;> simp_all
      · apply auxiliarySafe_congr 3 d _ (ih (2*x) y z 0 xr)
        intro k hk
        fin_cases k <;> simp_all
      · apply auxiliarySafe_congr 3 d _ (ih (x-y) (2*y) z 0 (yx.resolve_left (by omega)))
        intro k hk
        fin_cases k <;> simp_all
      · apply auxiliarySafe_congr 3 d _ (ih x (2*y) (z-y) 0 (yz.resolve_left (by omega)))
        intro k hk
        fin_cases k <;> simp_all
      · apply auxiliarySafe_congr 3 d _ (ih x (2*y) z 0 yr)
        intro k hk
        fin_cases k <;> simp_all
      · apply auxiliarySafe_congr 3 d _ (ih (x-z) y (2*z) 0 (zx.resolve_left (by omega)))
        intro k hk
        fin_cases k <;> simp_all
      · apply auxiliarySafe_congr 3 d _ (ih x (y-z) (2*z) 0 (zy.resolve_left (by omega)))
        intro k hk
        fin_cases k <;> simp_all
      · apply auxiliarySafe_congr 3 d _ (ih x y (2*z) 0 zr)
        intro k hk
        fin_cases k <;> simp_all

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

def tailTripleOne (x y z : ℕ) : Bool :=
  (x != 0) && (y != 0) && (z != 0) && (x != y) && (x != z) && (y != z)

theorem tailTripleOne_eq (x y z : ℕ) : tailTripleOne x y z = tailTripleCheck 1 x y z := by
  apply Bool.eq_iff_iff.mpr
  simp [tailTripleOne, tailTripleCheck, Bool.and_eq_true, Nat.sub_eq_zero_iff_le]
  omega

def tailTripleFast : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, x, y, z => tailTripleOne x y z
  | d + 1, x, y, z =>
    (x != 0) && (y != 0) && (z != 0) &&
      (if x ≤ y then tailTripleFast d (2*x) (y-x) z else true) &&
      (if x ≤ z then tailTripleFast d (2*x) y (z-x) else true) &&
      tailTripleFast d (2*x) y z &&
      (if y ≤ x then tailTripleFast d (x-y) (2*y) z else true) &&
      (if y ≤ z then tailTripleFast d x (2*y) (z-y) else true) &&
      tailTripleFast d x (2*y) z &&
      (if z ≤ x then tailTripleFast d (x-z) y (2*z) else true) &&
      (if z ≤ y then tailTripleFast d x (y-z) (2*z) else true) &&
      tailTripleFast d x y (2*z)

theorem tailTripleFast_eq (d x y z : ℕ) :
    tailTripleFast d x y z = tailTripleCheck (d + 1) x y z := by
  induction d generalizing x y z with
  | zero => exact tailTripleOne_eq x y z
  | succ d ih =>
    simp only [tailTripleFast, ih]
    rfl

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

def tailPairTwo (x y : ℕ) : Bool :=
  (x != y) && (x != 2*y) && (y != 2*x) && (x != 3*y) && (y != 3*x)

def tailTripleTwo (x y z : ℕ) : Bool :=
  (x != 0) && (y != 0) && (z != 0) &&
  tailPairTwo x y && tailPairTwo x z && tailPairTwo y z &&
  (x != y+z) && (y != x+z) && (z != x+y)

set_option maxHeartbeats 0 in
theorem tailTripleTwo_eq (x y z : ℕ) :
    tailTripleTwo x y z = tailTripleFast 1 x y z := by
  apply Bool.eq_iff_iff.mpr
  simp [tailTripleTwo, tailPairTwo, tailTripleOne, tailTripleFast, Bool.and_eq_true]
  omega

def tailTripleFastTwo : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, x, y, z => tailTripleTwo x y z
  | d + 1, x, y, z =>
    (x != 0) && (y != 0) && (z != 0) &&
      (if x ≤ y then tailTripleFastTwo d (2*x) (y-x) z else true) &&
      (if x ≤ z then tailTripleFastTwo d (2*x) y (z-x) else true) &&
      tailTripleFastTwo d (2*x) y z &&
      (if y ≤ x then tailTripleFastTwo d (x-y) (2*y) z else true) &&
      (if y ≤ z then tailTripleFastTwo d x (2*y) (z-y) else true) &&
      tailTripleFastTwo d x (2*y) z &&
      (if z ≤ x then tailTripleFastTwo d (x-z) y (2*z) else true) &&
      (if z ≤ y then tailTripleFastTwo d x (y-z) (2*z) else true) &&
      tailTripleFastTwo d x y (2*z)

theorem tailTripleFastTwo_eq (d x y z : ℕ) :
    tailTripleFastTwo d x y z = tailTripleFast (d + 1) x y z := by
  induction d generalizing x y z with
  | zero => exact tailTripleTwo_eq x y z
  | succ d ih =>
    simp only [tailTripleFastTwo, ih]
    rfl

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth4UpstreamTailWitness :
    ¬ canEmptyWithin 4 (![5, 13, 19, 556] : State) := by
  have checked : tailTripleFastTwo 2 5 13 19 = true := by decide +kernel
  rw [tailTripleFastTwo_eq, tailTripleFast_eq] at checked
  apply auxiliarySafe_blocks 3 4 19 _ _ _ (tailTripleCheck_sound 4 5 13 19 556 checked)
  · intro k hk
    fin_cases k <;> simp_all
  · decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth5UpstreamTailWitness :
    ¬ canEmptyWithin 5 (![13, 23, 27, 1954] : State) := by
  have checked : tailTripleFastTwo 3 13 23 27 = true := by decide +kernel
  rw [tailTripleFastTwo_eq, tailTripleFast_eq] at checked
  apply auxiliarySafe_blocks 3 5 27 _ _ _ (tailTripleCheck_sound 5 13 23 27 1954 checked)
  · intro k hk
    fin_cases k <;> simp_all
  · decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth6UpstreamTailWitness :
    ¬ canEmptyWithin 6 (![27, 46, 53, 7939] : State) := by
  have checked : tailTripleFastTwo 4 27 46 53 = true := by decide +kernel
  rw [tailTripleFastTwo_eq, tailTripleFast_eq] at checked
  apply auxiliarySafe_blocks 3 6 53 _ _ _ (tailTripleCheck_sound 6 27 46 53 7939 checked)
  · intro k hk
    fin_cases k <;> simp_all
  · decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth7UpstreamTailWitness :
    ¬ canEmptyWithin 7 (![16, 62, 291, 46864] : State) := by
  have checked : tailTripleFastTwo 5 16 62 291 = true := by decide +kernel
  rw [tailTripleFastTwo_eq, tailTripleFast_eq] at checked
  apply auxiliarySafe_blocks 3 7 291 _ _ _ (tailTripleCheck_sound 7 16 62 291 46864 checked)
  · intro k hk
    fin_cases k <;> simp_all
  · decide

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem eightFastBranch0 : tailTripleCheck 7 64 100 485 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem eightFastBranch1 : tailTripleCheck 7 64 132 453 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem eightFastBranch2 : tailTripleCheck 7 64 132 485 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem eightFastBranch3 : tailTripleCheck 7 32 264 353 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem eightFastBranch4 : tailTripleCheck 7 32 264 485 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem eightFastBranch5 : tailTripleCheck 7 32 132 970 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

theorem depthEightUpstreamTailFast :
    ¬ canEmptyWithin 8 (![32, 132, 485, 165496] : State) := by
  have checked : tailTripleCheck 8 32 132 485 = true := by
    rw [tailTripleCheck]
    simp [eightFastBranch0, eightFastBranch1, eightFastBranch2,
      eightFastBranch3, eightFastBranch4, eightFastBranch5]
  apply auxiliarySafe_blocks 3 8 485 _ _ _ (tailTripleCheck_sound 8 32 132 485 165496 checked)
  · intro k hk
    fin_cases k <;> simp_all
  · decide

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State236_481_2046 : tailTripleCheck 7 236 481 2046 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State236_752_7100 : tailTripleCheck 7 236 752 7100 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State236_1504_2046 : tailTripleCheck 7 236 1504 2046 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State236_1504_2798 : tailTripleCheck 7 236 1504 2798 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State236_1504_3550 : tailTripleCheck 7 236 1504 3550 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State236_3008_271 : tailTripleCheck 7 236 3008 271 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State236_3008_1023 : tailTripleCheck 7 236 3008 1023 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State236_3008_1775 : tailTripleCheck 7 236 3008 1775 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State472_516_3550 : tailTripleCheck 7 472 516 3550 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State472_752_3078 : tailTripleCheck 7 472 752 3078 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State472_752_3314 : tailTripleCheck 7 472 752 3314 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State472_752_3550 : tailTripleCheck 7 472 752 3550 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State472_1032_1259 : tailTripleCheck 7 472 1032 1259 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State472_1032_1775 : tailTripleCheck 7 472 1032 1775 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State472_1268_1023 : tailTripleCheck 7 472 1268 1023 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State472_1268_1775 : tailTripleCheck 7 472 1268 1775 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State472_1504_787 : tailTripleCheck 7 472 1504 787 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State472_1504_1023 : tailTripleCheck 7 472 1504 1023 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State472_1504_1539 : tailTripleCheck 7 472 1504 1539 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State472_1504_1775 : tailTripleCheck 7 472 1504 1775 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State944_44_1775 : tailTripleCheck 7 944 44 1775 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State944_280_1539 : tailTripleCheck 7 944 280 1539 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State944_280_1775 : tailTripleCheck 7 944 280 1775 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State944_516_1303 : tailTripleCheck 7 944 516 1303 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State944_516_1775 : tailTripleCheck 7 944 516 1775 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State944_752_1067 : tailTripleCheck 7 944 752 1067 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State944_752_1303 : tailTripleCheck 7 944 752 1303 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State944_752_1539 : tailTripleCheck 7 944 752 1539 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail9Depth7State944_752_1775 : tailTripleCheck 7 944 752 1775 = true := by
  rw [← tailTripleFast_eq 6, ← tailTripleFastTwo_eq 5]
  decide +kernel

end OMA.S_oeis_a383586


namespace OMA.S_oeis_a383586

theorem tail9Depth8State236_752_3550 : tailTripleCheck 8 236 752 3550 = true := by
  rw [tailTripleCheck]
  simp [tail9Depth7State472_516_3550, tail9Depth7State472_752_3314, tail9Depth7State472_752_3550, tail9Depth7State236_1504_2798, tail9Depth7State236_1504_3550, tail9Depth7State236_752_7100]

theorem tail9Depth8State236_1504_1023 : tailTripleCheck 8 236 1504 1023 = true := by
  rw [tailTripleCheck]
  simp [tail9Depth7State472_1268_1023, tail9Depth7State472_1504_787, tail9Depth7State472_1504_1023, tail9Depth7State236_3008_1023, tail9Depth7State236_481_2046, tail9Depth7State236_1504_2046]

theorem tail9Depth8State236_1504_1775 : tailTripleCheck 8 236 1504 1775 = true := by
  rw [tailTripleCheck]
  simp [tail9Depth7State472_1268_1775, tail9Depth7State472_1504_1539, tail9Depth7State472_1504_1775, tail9Depth7State236_3008_271, tail9Depth7State236_3008_1775, tail9Depth7State236_1504_3550]

theorem tail9Depth8State472_516_1775 : tailTripleCheck 8 472 516 1775 = true := by
  rw [tailTripleCheck]
  simp [tail9Depth7State944_44_1775, tail9Depth7State944_516_1303, tail9Depth7State944_516_1775, tail9Depth7State472_1032_1259, tail9Depth7State472_1032_1775, tail9Depth7State472_516_3550]

theorem tail9Depth8State472_752_1539 : tailTripleCheck 8 472 752 1539 = true := by
  rw [tailTripleCheck]
  simp [tail9Depth7State944_280_1539, tail9Depth7State944_752_1067, tail9Depth7State944_752_1539, tail9Depth7State472_1504_787, tail9Depth7State472_1504_1539, tail9Depth7State472_752_3078]

theorem tail9Depth8State472_752_1775 : tailTripleCheck 8 472 752 1775 = true := by
  rw [tailTripleCheck]
  simp [tail9Depth7State944_280_1775, tail9Depth7State944_752_1303, tail9Depth7State944_752_1775, tail9Depth7State472_1504_1023, tail9Depth7State472_1504_1775, tail9Depth7State472_752_3550]

theorem tail9Depth9State236_752_1775 : tailTripleCheck 9 236 752 1775 = true := by
  rw [tailTripleCheck]
  simp [tail9Depth8State472_516_1775, tail9Depth8State472_752_1539, tail9Depth8State472_752_1775, tail9Depth8State236_1504_1023, tail9Depth8State236_1504_1775, tail9Depth8State236_752_3550]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth9UpstreamTailTriple :
    ¬ canEmptyWithin 9 (![ 236, 752, 1775, 1411894] : State) := by
  have safe := tailTripleCheck_sound 9 236 752 1775 1411894 tail9Depth9State236_752_1775
  apply auxiliarySafe_blocks 3 9 1775 _ _ _ safe
  · intro k hk
    fin_cases k <;> simp_all
  · decide

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586.DepthTenReverseRows

def rowNorm (a b c : Int) : Nat := a.natAbs + b.natAbs + c.natAbs

def basis (a b c : Int) : Bool :=
  ((a == 1) && (b == 0) && (c == 0)) ||
  ((a == 0) && (b == 1) && (c == 0)) ||
  ((a == 0) && (b == 0) && (c == 1))

def halfCheck (x : Int) (test : Int → Bool) : Bool :=
  x % 2 == 0 && test (x / 2)

def rowReachable : Nat → Int → Int → Int → Bool
  | 0, a, b, c => basis a b c
  | d + 1, a, b, c =>
    basis a b c ||
      (decide (rowNorm a b c ≤ 2^(d+1)) &&
        (halfCheck (a+b) (fun x => rowReachable d x b c) ||
         halfCheck (a+c) (fun x => rowReachable d x b c) ||
         halfCheck a (fun x => rowReachable d x b c) ||
         halfCheck (b+a) (fun y => rowReachable d a y c) ||
         halfCheck (b+c) (fun y => rowReachable d a y c) ||
         halfCheck b (fun y => rowReachable d a y c) ||
         halfCheck (c+a) (fun z => rowReachable d a b z) ||
         halfCheck (c+b) (fun z => rowReachable d a b z) ||
         halfCheck c (fun z => rowReachable d a b z)))

def excludesZeroRow (i : Nat) : Bool :=
  let a : Int := (i : Int) - 1024
  let b := ((-(1458 * a) * 3604 + 1024) % 5005) - 1024
  let c := -(1458*a + 1504*b) / 5005
  if rowNorm a b c == 0 || 1024 < rowNorm a b c then true
  else !rowReachable 10 a b c

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem rowsExcluded : (List.range 2049).all excludesZeroRow = true := by
  decide +kernel


theorem norm_step (a b c : Int) :
    rowNorm (2*a-b) b c ≤ 2 * rowNorm a b c := by
  have triangle := Int.natAbs_add_le (2*a) (-b)
  simp [Int.natAbs_mul] at triangle
  unfold rowNorm
  omega

theorem halfCheck_step (a : Int) (test : Int → Bool) (checked : test a = true) :
    halfCheck (2*a) test = true := by
  simp [halfCheck, checked]

theorem rowReachable_step
    (d : Nat) (a b c : Int)
    (bound : rowNorm a b c ≤ 2^d)
    (checked : rowReachable d a b c = true) :
    rowReachable (d+1) (2*a-b) b c = true := by
  have nextBound : rowNorm (2*a-b) b c ≤ 2^(d+1) := by
    rw [Nat.pow_succ]
    have := norm_step a b c
    omega
  have branch := halfCheck_step a (fun x => rowReachable d x b c) checked
  simp [rowReachable, nextBound, branch]

theorem candidateSecond (a b c : Int)
    (bounds : -1024 ≤ b ∧ b ≤ 1024)
    (zero : 1458*a + 1504*b + 5005*c = 0) :
    ((-(1458*a) * 3604 + 1024) % 5005) - 1024 = b := by
  have identity : -(1458*a) * 3604 + 1024 =
      b + 1024 + 5005 * (1083*b + 3604*c) := by omega
  rw [identity]
  simp
  omega


theorem rowReachable_step_02 (d : Nat) (a b c : Int)
    (bound : rowNorm a b c ≤ 2^d)
    (checked : rowReachable d a b c = true) :
    rowReachable (d+1) (2*a-c) b c = true := by
  have triangle := Int.natAbs_add_le (2*a) (-c)
  simp [Int.natAbs_mul] at triangle
  have nextBound : rowNorm (2*a-c) b c ≤ 2^(d+1) := by
    rw [Nat.pow_succ]
    unfold rowNorm at *
    try simp [Int.natAbs_mul] at *
    omega
  have branch := halfCheck_step a (fun k => rowReachable d k b c) checked
  simp [rowReachable, nextBound, branch]

theorem rowReachable_step_03 (d : Nat) (a b c : Int)
    (bound : rowNorm a b c ≤ 2^d)
    (checked : rowReachable d a b c = true) :
    rowReachable (d+1) (2*a) b c = true := by
  have triangle := Int.natAbs_add_le (2*a) (-0)
  simp [Int.natAbs_mul] at triangle
  have nextBound : rowNorm (2*a) b c ≤ 2^(d+1) := by
    rw [Nat.pow_succ]
    unfold rowNorm at *
    try simp [Int.natAbs_mul] at *
    omega
  have branch := halfCheck_step a (fun k => rowReachable d k b c) checked
  simp [rowReachable, nextBound, branch]

theorem rowReachable_step_10 (d : Nat) (a b c : Int)
    (bound : rowNorm a b c ≤ 2^d)
    (checked : rowReachable d a b c = true) :
    rowReachable (d+1) a (2*b-a) c = true := by
  have triangle := Int.natAbs_add_le (2*b) (-a)
  simp [Int.natAbs_mul] at triangle
  have nextBound : rowNorm a (2*b-a) c ≤ 2^(d+1) := by
    rw [Nat.pow_succ]
    unfold rowNorm at *
    try simp [Int.natAbs_mul] at *
    omega
  have branch := halfCheck_step b (fun k => rowReachable d a k c) checked
  simp [rowReachable, nextBound, branch]

theorem rowReachable_step_12 (d : Nat) (a b c : Int)
    (bound : rowNorm a b c ≤ 2^d)
    (checked : rowReachable d a b c = true) :
    rowReachable (d+1) a (2*b-c) c = true := by
  have triangle := Int.natAbs_add_le (2*b) (-c)
  simp [Int.natAbs_mul] at triangle
  have nextBound : rowNorm a (2*b-c) c ≤ 2^(d+1) := by
    rw [Nat.pow_succ]
    unfold rowNorm at *
    try simp [Int.natAbs_mul] at *
    omega
  have branch := halfCheck_step b (fun k => rowReachable d a k c) checked
  simp [rowReachable, nextBound, branch]

theorem rowReachable_step_13 (d : Nat) (a b c : Int)
    (bound : rowNorm a b c ≤ 2^d)
    (checked : rowReachable d a b c = true) :
    rowReachable (d+1) a (2*b) c = true := by
  have triangle := Int.natAbs_add_le (2*b) (-0)
  simp [Int.natAbs_mul] at triangle
  have nextBound : rowNorm a (2*b) c ≤ 2^(d+1) := by
    rw [Nat.pow_succ]
    unfold rowNorm at *
    try simp [Int.natAbs_mul] at *
    omega
  have branch := halfCheck_step b (fun k => rowReachable d a k c) checked
  simp [rowReachable, nextBound, branch]

theorem rowReachable_step_20 (d : Nat) (a b c : Int)
    (bound : rowNorm a b c ≤ 2^d)
    (checked : rowReachable d a b c = true) :
    rowReachable (d+1) a b (2*c-a) = true := by
  have triangle := Int.natAbs_add_le (2*c) (-a)
  simp [Int.natAbs_mul] at triangle
  have nextBound : rowNorm a b (2*c-a) ≤ 2^(d+1) := by
    rw [Nat.pow_succ]
    unfold rowNorm at *
    try simp [Int.natAbs_mul] at *
    omega
  have branch := halfCheck_step c (fun k => rowReachable d a b k) checked
  simp [rowReachable, nextBound, branch]

theorem rowReachable_step_21 (d : Nat) (a b c : Int)
    (bound : rowNorm a b c ≤ 2^d)
    (checked : rowReachable d a b c = true) :
    rowReachable (d+1) a b (2*c-b) = true := by
  have triangle := Int.natAbs_add_le (2*c) (-b)
  simp [Int.natAbs_mul] at triangle
  have nextBound : rowNorm a b (2*c-b) ≤ 2^(d+1) := by
    rw [Nat.pow_succ]
    unfold rowNorm at *
    try simp [Int.natAbs_mul] at *
    omega
  have branch := halfCheck_step c (fun k => rowReachable d a b k) checked
  simp [rowReachable, nextBound, branch]

theorem rowReachable_step_23 (d : Nat) (a b c : Int)
    (bound : rowNorm a b c ≤ 2^d)
    (checked : rowReachable d a b c = true) :
    rowReachable (d+1) a b (2*c) = true := by
  have triangle := Int.natAbs_add_le (2*c) (-0)
  simp [Int.natAbs_mul] at triangle
  have nextBound : rowNorm a b (2*c) ≤ 2^(d+1) := by
    rw [Nat.pow_succ]
    unfold rowNorm at *
    try simp [Int.natAbs_mul] at *
    omega
  have branch := halfCheck_step c (fun k => rowReachable d a b k) checked
  simp [rowReachable, nextBound, branch]

theorem noVanishingReachableRow (a b c : Int)
    (positive : rowNorm a b c > 0) (bound : rowNorm a b c ≤ 1024)
    (zero : 1458*a + 1504*b + 5005*c = 0) :
    rowReachable 10 a b c = false := by
  unfold rowNorm at bound
  have ha : -1024 ≤ a ∧ a ≤ 1024 := by omega
  have hb : -1024 ≤ b ∧ b ≤ 1024 := by omega
  let i := (a+1024).toNat
  have ai : (i : Int) - 1024 = a := by dsimp [i]; omega
  have hi : i ∈ List.range 2049 := by
    apply List.mem_range.mpr
    dsimp [i]
    omega
  have check := List.all_eq_true.mp rowsExcluded i hi
  dsimp only [excludesZeroRow] at check
  rw [ai, candidateSecond a b c hb zero] at check
  have ci : -(1458*a+1504*b) / 5005 = c := by omega
  rw [ci] at check
  have normBound : rowNorm a b c ≤ 1024 := bound
  simpa [show rowNorm a b c ≠ 0 by omega, Nat.not_lt.mpr normBound] using check


def noZeroRows (d x y z : ℕ) : Prop :=
  ∀ a b c : Int, 0 < rowNorm a b c → rowNorm a b c ≤ 2^d →
    rowReachable d a b c = true → (x : Int)*a + (y : Int)*b + (z : Int)*c ≠ 0

theorem noZeroRows_positive (d x y z : ℕ) (safe : noZeroRows d x y z) :
    0 < x ∧ 0 < y ∧ 0 < z := by
  have one : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
  have xnz := safe 1 0 0 (by decide) (by simpa [rowNorm] using one)
    (by cases d <;> simp [rowReachable, basis])
  have ynz := safe 0 1 0 (by decide) (by simpa [rowNorm] using one)
    (by cases d <;> simp [rowReachable, basis])
  have znz := safe 0 0 1 (by decide) (by simpa [rowNorm] using one)
    (by cases d <;> simp [rowReachable, basis])
  omega

set_option maxHeartbeats 0 in
theorem noZeroRows_safe (d x y z r : ℕ) (safe : noZeroRows d x y z) :
    auxiliarySafe 3 d (![x, y, z, r] : State) := by
  induction d generalizing x y z r with
  | zero =>
    have ⟨hx, hy, hz⟩ := noZeroRows_positive 0 x y z safe
    intro i hi
    fin_cases i <;> simp_all
  | succ d ih =>
    have ⟨hx, hy, hz⟩ := noZeroRows_positive (d+1) x y z safe
    constructor
    · intro i hi
      fin_cases i <;> simp_all
    · intro i j hi distinct legal
      fin_cases i <;> fin_cases j <;> simp_all
      · apply auxiliarySafe_congr 3 d _ (ih (2*x) (y-x) z 0 ?_)
        · intro k hk
          fin_cases k <;> simp_all
        · intro a b c positive bound checked zero
          have nextBound : rowNorm (2*a-b) b c ≤ 2^(d+1) := by
            rw [Nat.pow_succ]
            have norm := norm_step a b c
            unfold rowNorm at *
            omega
          have nextPositive : 0 < rowNorm (2*a-b) b c := by
            unfold rowNorm at *
            omega
          apply safe (2*a-b) b c nextPositive nextBound (rowReachable_step d a b c bound checked)
          push_cast [Nat.cast_sub legal] at zero
          linear_combination zero
      · apply auxiliarySafe_congr 3 d _ (ih (2*x) y (z-x) 0 ?_)
        · intro k hk
          fin_cases k <;> simp_all
        · intro a b c positive bound checked zero
          have nextBound : rowNorm (2*a-c) b c ≤ 2^(d+1) := by
            rw [Nat.pow_succ]
            have norm := norm_step a c b
            unfold rowNorm at *
            omega
          have nextPositive : 0 < rowNorm (2*a-c) b c := by
            unfold rowNorm at *
            omega
          apply safe (2*a-c) b c nextPositive nextBound (rowReachable_step_02 d a b c bound checked)
          push_cast [Nat.cast_sub legal] at zero
          linear_combination zero
      · apply auxiliarySafe_congr 3 d _ (ih (2*x) y z 0 ?_)
        · intro k hk
          fin_cases k <;> simp_all
        · intro a b c positive bound checked zero
          have nextBound : rowNorm (2*a) b c ≤ 2^(d+1) := by
            rw [Nat.pow_succ]
            unfold rowNorm at *
            simp [Int.natAbs_mul]
            omega
          have nextPositive : 0 < rowNorm (2*a) b c := by
            unfold rowNorm at *
            omega
          apply safe (2*a) b c nextPositive nextBound (rowReachable_step_03 d a b c bound checked)
          push_cast at zero
          linear_combination zero
      · apply auxiliarySafe_congr 3 d _ (ih (x-y) (2*y) z 0 ?_)
        · intro k hk
          fin_cases k <;> simp_all
        · intro a b c positive bound checked zero
          have nextBound : rowNorm a (2*b-a) c ≤ 2^(d+1) := by
            rw [Nat.pow_succ]
            have norm := norm_step b a c
            unfold rowNorm at *
            omega
          have nextPositive : 0 < rowNorm a (2*b-a) c := by
            unfold rowNorm at *
            omega
          apply safe a (2*b-a) c nextPositive nextBound (rowReachable_step_10 d a b c bound checked)
          push_cast [Nat.cast_sub legal] at zero
          linear_combination zero
      · apply auxiliarySafe_congr 3 d _ (ih x (2*y) (z-y) 0 ?_)
        · intro k hk
          fin_cases k <;> simp_all
        · intro a b c positive bound checked zero
          have nextBound : rowNorm a (2*b-c) c ≤ 2^(d+1) := by
            rw [Nat.pow_succ]
            have norm := norm_step b c a
            unfold rowNorm at *
            omega
          have nextPositive : 0 < rowNorm a (2*b-c) c := by
            unfold rowNorm at *
            omega
          apply safe a (2*b-c) c nextPositive nextBound (rowReachable_step_12 d a b c bound checked)
          push_cast [Nat.cast_sub legal] at zero
          linear_combination zero
      · apply auxiliarySafe_congr 3 d _ (ih x (2*y) z 0 ?_)
        · intro k hk
          fin_cases k <;> simp_all
        · intro a b c positive bound checked zero
          have nextBound : rowNorm a (2*b) c ≤ 2^(d+1) := by
            rw [Nat.pow_succ]
            unfold rowNorm at *
            simp [Int.natAbs_mul]
            omega
          have nextPositive : 0 < rowNorm a (2*b) c := by
            unfold rowNorm at *
            omega
          apply safe a (2*b) c nextPositive nextBound (rowReachable_step_13 d a b c bound checked)
          push_cast at zero
          linear_combination zero
      · apply auxiliarySafe_congr 3 d _ (ih (x-z) y (2*z) 0 ?_)
        · intro k hk
          fin_cases k <;> simp_all
        · intro a b c positive bound checked zero
          have nextBound : rowNorm a b (2*c-a) ≤ 2^(d+1) := by
            rw [Nat.pow_succ]
            have norm := norm_step c a b
            unfold rowNorm at *
            omega
          have nextPositive : 0 < rowNorm a b (2*c-a) := by
            unfold rowNorm at *
            omega
          apply safe a b (2*c-a) nextPositive nextBound (rowReachable_step_20 d a b c bound checked)
          push_cast [Nat.cast_sub legal] at zero
          linear_combination zero
      · apply auxiliarySafe_congr 3 d _ (ih x (y-z) (2*z) 0 ?_)
        · intro k hk
          fin_cases k <;> simp_all
        · intro a b c positive bound checked zero
          have nextBound : rowNorm a b (2*c-b) ≤ 2^(d+1) := by
            rw [Nat.pow_succ]
            have norm := norm_step c b a
            unfold rowNorm at *
            omega
          have nextPositive : 0 < rowNorm a b (2*c-b) := by
            unfold rowNorm at *
            omega
          apply safe a b (2*c-b) nextPositive nextBound (rowReachable_step_21 d a b c bound checked)
          push_cast [Nat.cast_sub legal] at zero
          linear_combination zero
      · apply auxiliarySafe_congr 3 d _ (ih x y (2*z) 0 ?_)
        · intro k hk
          fin_cases k <;> simp_all
        · intro a b c positive bound checked zero
          have nextBound : rowNorm a b (2*c) ≤ 2^(d+1) := by
            rw [Nat.pow_succ]
            unfold rowNorm at *
            simp [Int.natAbs_mul]
            omega
          have nextPositive : 0 < rowNorm a b (2*c) := by
            unfold rowNorm at *
            omega
          apply safe a b (2*c) nextPositive nextBound (rowReachable_step_23 d a b c bound checked)
          push_cast at zero
          linear_combination zero

theorem depthTenReverseWitness :
    ¬ canEmptyWithin 10 (![1458, 1504, 5005, 8150242] : State) := by
  have safe : noZeroRows 10 1458 1504 5005 := by
    intro a b c positive bound checked zero
    have rejected := noVanishingReachableRow a b c positive bound zero
    simp [rejected] at checked
  apply auxiliarySafe_blocks 3 10 5005 _ _ _ (noZeroRows_safe 10 1458 1504 5005 8150242 safe)
  · intro k hk
    fin_cases k <;> simp_all
  · decide

end OMA.S_oeis_a383586.DepthTenReverseRows

namespace OMA.S_oeis_a383586

theorem upstreamTailWitnesses_of_depth10
    (depth10 : ¬ canEmptyWithin 10 (![1458, 1504, 5005, 8150242] : State)) :
    ∀ p ∈ ([(4,5,13,19), (5,13,23,27), (6,27,46,53), (7,16,62,291),
      (8,32,132,485), (9,236,752,1775), (10,1458,1504,5005)] :
      List (ℕ × ℕ × ℕ × ℕ)),
      let x := p.2.1
      let y := p.2.2.1
      let z := p.2.2.2
      ¬ canEmptyWithin p.1 (![x, y, z, 2^p.1 * (x+y+z) + 1 - (x+y+z)] : State) := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact depth4UpstreamTailWitness
  · exact depth5UpstreamTailWitness
  · exact depth6UpstreamTailWitness
  · exact depth7UpstreamTailWitness
  · exact depthEightUpstreamTailFast
  · exact depth9UpstreamTailTriple
  · exact depth10

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

theorem upstreamTailWitnesses :
    ∀ p ∈ ([(4,5,13,19), (5,13,23,27), (6,27,46,53), (7,16,62,291),
      (8,32,132,485), (9,236,752,1775), (10,1458,1504,5005)] :
      List (ℕ × ℕ × ℕ × ℕ)),
      let x := p.2.1
      let y := p.2.2.1
      let z := p.2.2.2
      ¬ canEmptyWithin p.1 (![x, y, z, 2^p.1 * (x+y+z) + 1 - (x+y+z)] : State) :=
  upstreamTailWitnesses_of_depth10 DepthTenReverseRows.depthTenReverseWitness

end OMA.S_oeis_a383586

theorem OMA.solution : OMA.R_oeis_a383586_R1.H3 :=
  OMA.S_oeis_a383586.upstreamTailWitnesses
