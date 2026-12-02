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
