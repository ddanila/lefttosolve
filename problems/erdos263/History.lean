import Mathlib

/-! Backward reconstruction for the unreduced observations. -/
namespace History263

theorem predecessor (D x h : ℕ) (dh : 0 < D) (hh : 0 < h) :
    (h ∣ D ∧ h^2 ∣ D+h*x) ↔
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ D = h*s ∧ h*r = s+x := by
  constructor
  · rintro ⟨⟨s,e⟩,⟨r,f⟩⟩
    rw [e, ← mul_add, pow_two, mul_assoc] at f
    have eq := (Nat.eq_of_mul_eq_mul_left hh f).symm
    have sp : 0 < s := Nat.pos_of_mul_pos_left (e ▸ dh : 0 < h*s)
    exact ⟨r,s,Nat.pos_of_mul_pos_left (show 0 < h*r by omega),sp,e,eq⟩
  · rintro ⟨r,s,_,_,e,f⟩
    exact ⟨⟨s,e⟩,r,by rw [e, ← mul_add, ← f]; ring⟩

theorem discriminant (D x h r : ℤ) (e : D+h*x = h^2*r) :
    (2*r*h-x)^2 = x^2+4*r*D := by
  linear_combination -4*r*e

/-- Different inputs for the same observation are impossible. -/
theorem unique (D x h k r : ℕ) (dh : 0 < D)
    (e : D+h*x = h^2*r) (f : D+k*x = k^2*r) : h = k := by
  have le (a b : ℕ) (u : D+a*x = a^2*r) (v : D+b*x = b^2*r) : a ≤ b := by
    by_contra! h'
    have lt := Nat.mul_lt_mul_of_pos_right h' dh
    have w := Nat.mul_le_mul_right (a*b*r) h'.le
    nlinarith [congrArg (fun z => b*z) u, congrArg (fun z => a*z) v]
  exact le_antisymm (le h k e f) (le k h f e)

theorem chain (b X D : ℕ → ℕ) (dp : ∀ i, 0 < D i) (hp : ∀ i, 0 < b i)
    (step : ∀ i, D (i+1) = b i*D i) (obs : ∀ i, b i*X i = D i+X (i+1)) (n : ℕ) :
    D n = D 0 * ∏ i ∈ Finset.range n, b i ∧
    b n ∣ D (n+1) ∧ b n^2 ∣ D (n+1)+b n*X (n+1) := by
  constructor
  · induction n with
    | zero => simp
    | succ i ih => rw [step,ih,Finset.prod_range_succ]; ring
  · apply (predecessor _ _ _ (dp _) (hp n)).mpr
    exact ⟨X n,D n,Nat.pos_of_mul_pos_left (by rw [obs]; exact Nat.add_pos_left (dp _) _),
      dp n,step n,obs n⟩

#print axioms predecessor
#print axioms discriminant
#print axioms unique
#print axioms chain
end History263
