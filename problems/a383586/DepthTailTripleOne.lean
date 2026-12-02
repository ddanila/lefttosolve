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
