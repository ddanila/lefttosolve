import OMAStatements.S_mo_401778
namespace CoxeterQuiver

/-- A difference of naturals, used to perform integer arithmetic in primitive-recursive code. -/
abbrev IntegerPair := ℕ × ℕ

namespace IntegerPair

def value (x : IntegerPair) : ℤ := (x.1 : ℤ) - x.2

def add (x y : IntegerPair) : IntegerPair := (x.1 + y.1, x.2 + y.2)

def neg (x : IntegerPair) : IntegerPair := (x.2, x.1)

def mul (x y : IntegerPair) : IntegerPair :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def equal (x y : IntegerPair) : Bool := x.1 + y.2 == y.1 + x.2

def fromSigned (x : ℕ × Bool) : IntegerPair :=
  bif x.2 then (0, x.1) else (x.1, 0)

@[simp] theorem value_add (x y : IntegerPair) : value (add x y) = value x + value y := by
  simp only [value, add, Nat.cast_add]
  ring

@[simp] theorem value_neg (x : IntegerPair) : value (neg x) = -value x := by
  simp only [value, neg]
  ring

@[simp] theorem value_mul (x y : IntegerPair) : value (mul x y) = value x * value y := by
  simp only [value, mul, Nat.cast_add, Nat.cast_mul]
  ring

@[simp] theorem value_fromSigned (x : ℤ) :
    value (fromSigned (x.natAbs, decide (x < 0))) = x := by
  cases x with
  | ofNat a =>
      have hn : ¬ (a : ℤ) < 0 := by omega
      simp [value, fromSigned, Bool.cond_eq_ite, hn]
  | negSucc a => simp [value, fromSigned, Bool.cond_eq_ite]; omega

theorem equal_iff (x y : IntegerPair) : equal x y = true ↔ value x = value y := by
  simp only [equal, beq_iff_eq, value]
  omega

theorem primrec_add : Primrec₂ add :=
  ((Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂

theorem primrec_neg : Primrec neg := Primrec.snd.pair Primrec.fst

theorem primrec_mul : Primrec₂ mul := by
  let a : Primrec (fun p : IntegerPair × IntegerPair => p.1.1) := Primrec.fst.comp Primrec.fst
  let b : Primrec (fun p : IntegerPair × IntegerPair => p.1.2) := Primrec.snd.comp Primrec.fst
  let c : Primrec (fun p : IntegerPair × IntegerPair => p.2.1) := Primrec.fst.comp Primrec.snd
  let d : Primrec (fun p : IntegerPair × IntegerPair => p.2.2) := Primrec.snd.comp Primrec.snd
  exact ((Primrec.nat_add.comp (Primrec.nat_mul.comp a c) (Primrec.nat_mul.comp b d)).pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp a d) (Primrec.nat_mul.comp b c))).to₂

theorem primrec_equal : Primrec₂ equal :=
  (Primrec.beq.comp
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))).to₂

theorem primrec_fromSigned : Primrec fromSigned :=
  Primrec.cond Primrec.snd ((Primrec.const 0).pair Primrec.fst)
    (Primrec.fst.pair (Primrec.const 0))

/-- Horner evaluation for an ascending list of signed coefficients. -/
def horner (t : ℕ) (coeffs : List (ℕ × Bool)) : IntegerPair :=
  coeffs.foldr (fun c acc => add (fromSigned c) (mul (t, 0) acc)) (0, 0)

noncomputable def coefficientPolynomial (coeffs : List (ℕ × Bool)) : Polynomial ℤ :=
  coeffs.foldr (fun c p => Polynomial.C (value (fromSigned c)) + Polynomial.X * p) 0

theorem value_horner (t : ℕ) (coeffs : List (ℕ × Bool)) :
    value (horner t coeffs) = (coefficientPolynomial coeffs).eval (t : ℤ) := by
  induction coeffs with
  | nil => simp [horner, coefficientPolynomial, value]
  | cons c cs ih =>
      change value (add (fromSigned c) (mul (t, 0) (horner t cs))) =
        (Polynomial.C (value (fromSigned c)) + Polynomial.X * coefficientPolynomial cs).eval (t : ℤ)
      rw [value_add, value_mul, ih]
      simp [value]

theorem primrec_horner : Primrec₂ horner := by
  unfold Primrec₂ horner
  let Params := ℕ × List (ℕ × Bool)
  refine Primrec.list_foldr
    (h := fun (a : Params) (s : (ℕ × Bool) × IntegerPair) =>
      add (fromSigned s.1) (mul (a.1, 0) s.2))
    Primrec.snd (Primrec.const (0, 0)) ?_
  unfold Primrec₂
  exact primrec_add.comp (primrec_fromSigned.comp (Primrec.fst.comp Primrec.snd))
    (primrec_mul.comp ((Primrec.fst.comp Primrec.fst).pair (Primrec.const 0))
      (Primrec.snd.comp Primrec.snd))

end IntegerPair

end CoxeterQuiver

namespace CoxeterQuiver.IntegerPair

open Polynomial OMA.S_mo_401778

theorem coeff_coefficientPolynomial (coeffs : List (ℕ × Bool)) (k : ℕ) :
    (coefficientPolynomial coeffs).coeff k =
      ((coeffs[k]?).map (fun c => value (fromSigned c))).getD 0 := by
  induction coeffs generalizing k with
  | nil => simp [coefficientPolynomial]
  | cons c cs ih =>
      cases k with
      | zero => simp [coefficientPolynomial]
      | succ k =>
          change (C (value (fromSigned c)) + X * coefficientPolynomial cs).coeff (k+1) = _
          rw [Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero k), zero_add,
            Polynomial.coeff_X_mul]
          exact ih k

theorem coefficientPolynomial_coefficientData (p : ℤ[X]) :
    coefficientPolynomial (coefficientData p) = p := by
  ext k
  rw [coeff_coefficientPolynomial]
  by_cases hk : k < p.natDegree + 1
  · simp [coefficientData, hk]
  · have hzero := Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (by omega : p.natDegree < k)
    simp [coefficientData, hk, hzero]

theorem value_horner_coefficientData (t : ℕ) (p : ℤ[X]) :
    value (horner t (coefficientData p)) = p.eval (t : ℤ) := by
  rw [value_horner, coefficientPolynomial_coefficientData]

end CoxeterQuiver.IntegerPair
