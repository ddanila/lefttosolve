import ClearDenominator

namespace A299898

namespace Coefficients

abbrev Code := List ℤ

def add : Code → Code → Code
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: add p q

def scale (k : ℤ) (q : Code) : Code :=
  q.map (k * ·)

def multiply : Code → Code → Code
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: multiply p q)

def monomial (n : ℕ) : Code := List.replicate n 0 ++ [1]

def factors : List ℕ → Code
  | [] => [1]
  | d :: ds => multiply (add [1] (scale (-1) (monomial d))) (factors ds)

noncomputable def denote : Code → IntPoly
  | [] => 0
  | a :: p => Polynomial.C a + Polynomial.X * denote p

@[simp] theorem denote_add (p q : Code) : denote (add p q) = denote p + denote q := by
  induction p generalizing q with
  | nil => simp [add, denote]
  | cons a p ih =>
    cases q with
    | nil => simp [add, denote]
    | cons b q =>
      simp [add, denote, ih, map_add]
      ring

@[simp] theorem denote_scale (k : ℤ) (q : Code) :
    denote (scale k q) = Polynomial.C k * denote q := by
  induction q with
  | nil => simp [denote, scale]
  | cons a q ih =>
    simp only [scale, List.map_cons, denote, map_mul] at ih ⊢
    rw [ih]
    ring

@[simp] theorem denote_multiply (p q : Code) :
    denote (multiply p q) = denote p * denote q := by
  induction p with
  | nil => simp [multiply, denote]
  | cons a p ih =>
    simp [multiply, denote, ih]
    ring

@[simp] theorem denote_monomial (n : ℕ) : denote (monomial n) = Polynomial.X^n := by
  induction n with
  | zero => simp [monomial, denote]
  | succ n ih =>
    have shape : monomial (n+1) = 0 :: monomial n := by rfl
    rw [shape, denote, ih, map_zero, zero_add, pow_succ, mul_comm]

@[simp] theorem denote_factors (ds : List ℕ) : denote (factors ds) = periodPoly ds := by
  induction ds with
  | nil => simp [factors, periodPoly, denote]
  | cons d ds ih =>
    simp [factors, periodPoly, ih, denote, sub_eq_add_neg]

def shift (d : ℕ) (p : Code) : Code := List.replicate d 0 ++ p

@[simp] theorem denote_shift (d : ℕ) (p : Code) :
    denote (shift d p) = Polynomial.X^d * denote p := by
  induction d with
  | zero => simp [shift]
  | succ d ih =>
    have h : shift (d+1) p = 0 :: shift d p := by rfl
    rw [h, denote, ih, map_zero, zero_add, pow_succ']
    ring

def applyFactors : List ℕ → Code → Code
  | [], p => p
  | d :: ds, p => applyFactors ds (add p (shift d (scale (-1) p)))

@[simp] theorem denote_applyFactors (ds : List ℕ) (p : Code) :
    denote (applyFactors ds p) = denote p * periodPoly ds := by
  induction ds generalizing p with
  | nil => simp [applyFactors, periodPoly]
  | cons d ds ih =>
    simp only [applyFactors, periodPoly, ih, denote_add, denote_shift, denote_scale, map_neg, map_one]
    ring

def truncateZeros : Code → Code
  | [] => []
  | a :: p =>
    let q := truncateZeros p
    if a = 0 ∧ q = [] then [] else a :: q

@[simp] theorem denote_truncateZeros (p : Code) : denote (truncateZeros p) = denote p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    unfold truncateZeros
    dsimp only
    split
    · rename_i zero
      obtain ⟨rfl, empty⟩ := zero
      rw [empty, denote] at ih
      simp [denote, ← ih]
    · rw [denote, denote, ih]

end Coefficients

#print axioms Coefficients.denote_factors
#print axioms Coefficients.denote_truncateZeros

end A299898
