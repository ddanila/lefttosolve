import SmallCycles

namespace A069198

open OMA.S_oeis_a069198

/-- The selected divisor, with one denoting the undivided step. -/
def divisor (s : ℕ) : ℕ := if 3 ∣ s then 3 else if 2 ∣ s then 2 else 1

private theorem divisor_pos (s : ℕ) : 0 < divisor s := by
  unfold divisor
  split
  · decide
  · split <;> decide

private theorem divisor_mul_step (s : ℕ) : divisor s * step s = s := by
  by_cases h3 : 3 ∣ s
  · simpa [divisor, step, h3] using Nat.mul_div_cancel' h3
  · by_cases h2 : 2 ∣ s
    · simpa [divisor, step, h3, h2] using Nat.mul_div_cancel' h2
    · simp [divisor, step, h3, h2]

/-- Integer coefficients of the product of the scaled step matrices
`[[0,d],[1,1]]`, with the common denominator stored as `scale`. -/
structure Transfer where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  scale : ℤ

private def Transfer.prepend (M : Transfer) (e : ℤ) : Transfer :=
  ⟨M.b, M.a * e + M.b, M.d, M.c * e + M.d, M.scale * e⟩

/-- Transfer matrix along a prefix of the actual orbit. -/
def cycleTransfer : ℕ → ℕ × ℕ → Transfer
  | 0, _ => ⟨1, 0, 0, 1, 1⟩
  | n + 1, p => (cycleTransfer n (advance p)).prepend (divisor (p.1 + p.2))

private theorem transfer_scale_pos (n : ℕ) (p : ℕ × ℕ) :
    0 < (cycleTransfer n p).scale := by
  induction n generalizing p with
  | zero => simp [cycleTransfer]
  | succ n ih =>
    exact mul_pos (ih (advance p)) (by exact_mod_cast divisor_pos _)

private theorem transfer_det (n : ℕ) (p : ℕ × ℕ) :
    let M := cycleTransfer n p
    M.a * M.d - M.b * M.c = (-1 : ℤ) ^ n * M.scale := by
  induction n generalizing p with
  | zero => simp [cycleTransfer]
  | succ n ih =>
    simp only [cycleTransfer, Transfer.prepend, pow_succ]
    linear_combination -(divisor (p.1 + p.2) : ℤ) * ih (advance p)

private theorem transfer_action (n : ℕ) (p : ℕ × ℕ) :
    let M := cycleTransfer n p
    let q := advance^[n] p
    M.scale * (q.1 : ℤ) = M.a * (p.1 : ℤ) + M.b * (p.2 : ℤ) ∧
    M.scale * (q.2 : ℤ) = M.c * (p.1 : ℤ) + M.d * (p.2 : ℤ) := by
  induction n generalizing p with
  | zero => simp [cycleTransfer]
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := ih (advance p)
    have hstep : (divisor (p.1 + p.2) : ℤ) * (step (p.1 + p.2) : ℤ) =
        (p.1 : ℤ) + (p.2 : ℤ) := by
      exact_mod_cast divisor_mul_step (p.1 + p.2)
    change (divisor (p.1 + p.2) : ℤ) * ((advance p).2 : ℤ) =
      (p.1 : ℤ) + (p.2 : ℤ) at hstep
    simp only [show (advance p).1 = p.2 from rfl] at h₁ h₂
    simp only [cycleTransfer, Transfer.prepend, Function.iterate_succ_apply]
    constructor
    · linear_combination (divisor (p.1 + p.2) : ℤ) * h₁
        + (cycleTransfer n (advance p)).b * hstep
    · linear_combination (divisor (p.1 + p.2) : ℤ) * h₂
        + (cycleTransfer n (advance p)).d * hstep

/-- Any returning positive pair forces the trace relation. This is a
necessary test on a proposed divisor word before testing its branch conditions. -/
theorem trace_of_return {n : ℕ} {p : ℕ × ℕ} (hpos : 0 < p.1)
    (hreturn : advance^[n] p = p) :
    let M := cycleTransfer n p
    M.a + M.d = M.scale + (-1 : ℤ) ^ n := by
  let M := cycleTransfer n p
  have hact := transfer_action n p
  simp only [hreturn] at hact
  have hdet := transfer_det n p
  change M.scale * (p.1 : ℤ) = M.a * (p.1 : ℤ) + M.b * (p.2 : ℤ) ∧
    M.scale * (p.2 : ℤ) = M.c * (p.1 : ℤ) + M.d * (p.2 : ℤ) at hact
  have hdet' : (M.a * M.d - M.b * M.c - M.scale * (M.a + M.d) + M.scale ^ 2)
      * (p.1 : ℤ) = 0 := by
    linear_combination (M.scale - M.d) * hact.1 + M.b * hact.2
  have hnonzero : (p.1 : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hz := (mul_eq_zero.mp hdet').resolve_right hnonzero
  change M.a * M.d - M.b * M.c = (-1 : ℤ) ^ n * M.scale at hdet
  have hfactor : M.scale * (M.a + M.d - (M.scale + (-1 : ℤ) ^ n)) = 0 := by
    linear_combination hdet - hz
  have hm := (mul_eq_zero.mp hfactor).resolve_left (transfer_scale_pos n p).ne'
  exact sub_eq_zero.mp hm

end A069198
