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
