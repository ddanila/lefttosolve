import EventPower

/-! A finite interval with no determinant cross-product failures. -/
namespace QuietBlock263
open EventRank263 EventSign263

theorem interior {f : ℕ → ℤ} {L : ℕ}
    (geo : ∀ i < L+2, f i*f (i+2) = f (i+1)^2)
    (a : (f 1).natAbs < 2^L) (b : (f (L+2)).natAbs < 2^L) :
    ∃ r : ℤ, (r = 1 ∨ r = -1) ∧ ∀ i ≤ L, f (i+2) = r*f (i+1) := by
  by_cases z : f 1 = 0
  · have zero (i : ℕ) (u : i ≤ L+1) : f (i+1) = 0 := by
      induction i with
      | zero => exact z
      | succ i ih =>
        have e := geo (i+1) (by omega)
        rw [ih (by omega),zero_mul] at e
        exact sq_eq_zero_iff.mp e.symm
    refine ⟨1,Or.inl rfl,fun i u => ?_⟩
    rw [zero i (by omega),one_mul]
    exact zero (i+1) (by omega)
  have nz (i : ℕ) (u : i ≤ L+1) : f (i+1) ≠ 0 := by
    induction i with
    | zero => exact z
    | succ i ih =>
      intro e
      have q := geo i (by omega)
      rw [e,mul_zero] at q
      exact ih (by omega) (sq_eq_zero_iff.mp q.symm)
  exact FlatMinor263.geometric (h := fun i => f (i+1)) nz
    (fun i l => by simpa [add_assoc] using geo (i+1) (by omega)) a b

theorem recurrence {x : ℕ → ℤ} {L : ℕ}
    (geo : ∀ i < L+2, d x i*d x (i+2) = d x (i+1)^2)
    (a : (d x 1).natAbs < 2^L) (b : (d x (L+2)).natAbs < 2^L)
    (nz : ∀ i ≤ L+1, M x (i+2) ≠ 0) :
    ∃ r A B C : ℤ, (r = 1 ∨ r = -1) ∧ C ≠ 0 ∧
      ∀ i ≤ L+2, C*(x (i+4)-r*x (i+1)) = A*x (i+2)+B*x (i+3) := by
  obtain ⟨r,s,e⟩ := interior geo a b
  let y (i : ℕ) := x (i+1)
  have u : ∀ i ≤ L+1, M y (i+1) ≠ 0 := by
    intro i j
    simpa [M,y,add_assoc] using nz i j
  have v : ∀ i ≤ L, d y (i+1) = r*d y i := by
    intro i j
    simpa [d,y,add_assoc] using e i j
  refine ⟨r,shift r y 0*y 3-shift r y 1*y 2,y 1*shift r y 1-y 2*shift r y 0,M y 1,s,u 0 (by omega),?_⟩
  simpa [shift,y,add_assoc] using signed r u v

theorem stride {e : ℕ → ℤ} {a s : ℤ}
    (h : ∀ i ≤ 22, e (i+2) = a*e (i+1) - s*e i)
    (mode : (s = 1 ∧ -2 ≤ a ∧ a ≤ 2) ∨ (s = -1 ∧ a = 0)) :
    e 24-2*e 12+e 0 = 0 := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  have h8 := h 8 (by decide)
  have h9 := h 9 (by decide)
  have h10 := h 10 (by decide)
  have h11 := h 11 (by decide)
  have h12 := h 12 (by decide)
  have h13 := h 13 (by decide)
  have h14 := h 14 (by decide)
  have h15 := h 15 (by decide)
  have h16 := h 16 (by decide)
  have h17 := h 17 (by decide)
  have h18 := h 18 (by decide)
  have h19 := h 19 (by decide)
  have h20 := h 20 (by decide)
  have h21 := h 21 (by decide)
  have h22 := h 22 (by decide)
  rcases mode with ⟨rfl,l,u⟩|⟨rfl,rfl⟩
  · interval_cases a <;> norm_num at * <;> linarith
  · norm_num at *; linarith

theorem quiet {x : ℕ → ℤ} {a s : ℤ}
    (h : ∀ i ≤ 22, x (i+3) = s*x i+(1-s-(a+1))*x (i+1)+(a+1)*x (i+2))
    (mode : (s = 1 ∧ -2 ≤ a ∧ a ≤ 2) ∨ (s = -1 ∧ a = 0)) :
    x 25-2*x 13+x 1 = x 24-2*x 12+x 0 := by
  have q := stride (e := fun i => x (i+1)-x i) (fun i l => by
    change x (i+3)-x (i+2) = a*(x (i+2)-x (i+1))-s*(x (i+1)-x i)
    linear_combination h i l) mode
  linear_combination q

#print axioms interior
#print axioms recurrence
#print axioms stride
#print axioms quiet
end QuietBlock263
