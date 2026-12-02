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
