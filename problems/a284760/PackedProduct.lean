import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace OMA.A284760

open Finset Polynomial

/-- If the lower coefficients fit in the base, evaluation at the base
stores coefficient k in digit k. Higher coefficients are unrestricted. -/
theorem packed_digit_eq_coeff (q : ℕ[X]) (base k : ℕ) (hb : 0 < base)
    (hcoeff : ∀ i ≤ k, q.coeff i < base) :
    q.eval base / base ^ k % base = q.coeff k := by
  induction k generalizing q with
  | zero =>
    have he : q.eval base = q.coeff 0 + base * (divX q).eval base := by
      conv_lhs => rw [← X_mul_divX_add q]
      simp [add_comm]
    rw [pow_zero, Nat.div_one, he, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hcoeff 0 (Nat.le_refl _))]
  | succ k ih =>
    have he : q.eval base / base = (divX q).eval base := by
      have h := congrArg (eval base) (X_mul_divX_add q)
      simp only [eval_add, eval_mul, eval_X, eval_C] at h
      rw [← h, add_comm, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (hcoeff 0 (Nat.zero_le _)), zero_add]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, he, ih, coeff_divX]
    intro i hi
    rw [coeff_divX]
    exact hcoeff _ (Nat.succ_le_succ hi)

/-- Multiplying two evaluations gives convolution coefficients as digits.
The bound counts at most k+1 terms in every coefficient through k. -/
theorem packed_product_digit_eq_coeff (a b : ℕ[X]) (base bound k : ℕ)
    (hbase : (k + 1) * bound ^ 2 < base)
    (ha : ∀ i, a.coeff i ≤ bound) (hb : ∀ i, b.coeff i ≤ bound) :
    a.eval base * b.eval base / base ^ k % base = (a * b).coeff k := by
  rw [← eval_mul]
  apply packed_digit_eq_coeff _ _ _ (by omega)
  intro n hn
  rw [coeff_mul]
  calc
    _ ≤ ∑ _ ∈ antidiagonal n, bound ^ 2 := by
      apply sum_le_sum
      intro i _
      rw [pow_two]
      exact Nat.mul_le_mul (ha i.1) (hb i.2)
    _ = (n + 1) * bound ^ 2 := by simp
    _ ≤ (k + 1) * bound ^ 2 := Nat.mul_le_mul_right _ (Nat.succ_le_succ hn)
    _ < base := hbase

private theorem packed_ofFn_eval (n base : ℕ) (f : Fin n → ℕ) :
    Nat.ofDigits base (List.ofFn f) = (ofFn n f).eval base := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, ih, ofFn_eq_sum_monomial f,
      eval_finsetSum, Fin.sum_univ_succ, ofFn_eq_sum_monomial (fun i : Fin n => f i.succ),
      eval_finsetSum, mul_sum]
    simp only [eval_monomial, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    congr 1
    exact sum_congr rfl fun _ _ => by ac_rfl

/-- Multiply finite vectors by packing their natural representatives.
The caller computes the packed product once and reads any bounded digit. -/
def packCoefficients (q n base : ℕ) (f : Fin n → ZMod q) : ℕ :=
  Nat.ofDigits base (List.ofFn fun i => (f i).val)

/-- Two separately computed coefficient blocks combine by a base shift. -/
theorem packCoefficients_split (q n m base : ℕ) (f : Fin (n + m) → ZMod q) :
    packCoefficients q (n + m) base f =
      packCoefficients q n base (fun i => f (Fin.castAdd m i)) +
        base ^ n * packCoefficients q m base (fun i => f (Fin.natAdd n i)) := by
  have hf : (fun i : Fin (n + m) => (f i).val) =
      Fin.append (fun i => (f (Fin.castAdd m i)).val)
        (fun i => (f (Fin.natAdd n i)).val) := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.append_left]
    · intro j
      rw [Fin.append_right]
  unfold packCoefficients
  rw [hf, List.ofFn_fin_append, Nat.ofDigits_append, List.length_ofFn]


/-- Pack a window of a coefficient sequence, starting at an absolute index. -/
def packCoefficientWindow (q base : ℕ) (f : ℕ → ZMod q) (start n : ℕ) : ℕ :=
  packCoefficients q n base (fun i => f (start + i.val))

theorem packCoefficientWindow_add (q base : ℕ) (f : ℕ → ZMod q) (start n m : ℕ) :
    packCoefficientWindow q base f start (n + m) =
      packCoefficientWindow q base f start n +
        base ^ n * packCoefficientWindow q base f (start + n) m := by
  simp [packCoefficientWindow, packCoefficients_split, Nat.add_assoc]


theorem packed_modular_product_coeff (q n m base k : ℕ) [NeZero q]
    (a : Fin n → ZMod q) (b : Fin m → ZMod q)
    (hbase : (k + 1) * (q - 1) ^ 2 < base) :
    ((packCoefficients q n base a * packCoefficients q m base b / base ^ k % base : ℕ) :
      ZMod q) = ((ofFn n a) * (ofFn m b)).coeff k := by
  let p : ℕ[X] := ofFn n (fun i => (a i).val)
  let r : ℕ[X] := ofFn m (fun i => (b i).val)
  let cast : ℕ →+* ZMod q := Nat.castRingHom _
  have hbnd {l : ℕ} (f : Fin l → ZMod q) (i : ℕ) :
      (ofFn l (fun j => (f j).val)).coeff i ≤ q - 1 := by
    by_cases h : i < l
    · rw [ofFn_coeff_eq_val_of_lt _ h]
      exact Nat.le_pred_of_lt (ZMod.val_lt _)
    · rw [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt h)]
      exact Nat.zero_le _
  have hmap {l : ℕ} (f : Fin l → ZMod q) :
      (ofFn l (fun j => (f j).val)).map cast = ofFn l f := by
    ext i
    rw [coeff_map]
    by_cases h : i < l
    · rw [ofFn_coeff_eq_val_of_lt _ h, ofFn_coeff_eq_val_of_lt _ h]
      exact ZMod.natCast_zmod_val _
    · rw [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt h),
        ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt h), map_zero]
  unfold packCoefficients
  rw [packed_ofFn_eval, packed_ofFn_eval]
  change ((p.eval base * r.eval base / base ^ k % base : ℕ) : ZMod q) = _
  rw [packed_product_digit_eq_coeff p r base (q - 1) k hbase (hbnd a) (hbnd b)]
  change cast ((p * r).coeff k) = _
  rw [← coeff_map, Polynomial.map_mul, hmap a, hmap b]

/-- Record the positions of digits that are zero modulo q, consuming one digit
at a time from the little-endian packed integer. -/
def zeroDigitRows (q base : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | count + 1, start, packed =>
    let tail := zeroDigitRows q base count (start + 1) (packed / base)
    if packed % base % q == 0 then start :: tail else tail

theorem mem_zeroDigitRows_iff (q base count start packed j : ℕ) :
    j ∈ zeroDigitRows q base count start packed ↔
      start ≤ j ∧ j < start + count ∧ packed / base ^ (j - start) % base % q = 0 := by
  induction count generalizing start packed with
  | zero => simp [zeroDigitRows]; omega
  | succ count ih =>
    have htail :
        j ∈ zeroDigitRows q base count (start + 1) (packed / base) ↔
          start < j ∧ j < start + (count + 1) ∧
            packed / base ^ (j - start) % base % q = 0 := by
      rw [ih]
      by_cases hj : start < j
      · rw [Nat.div_div_eq_div_mul, ← pow_succ',
          show j - (start + 1) + 1 = j - start by omega]
        omega
      · have : ¬ start + 1 ≤ j := by omega
        simp [hj, this]
    by_cases hj : j = start
    · subst j
      simp only [zeroDigitRows]
      split <;> simp_all [Nat.div_one]
    · simp only [zeroDigitRows]
      split <;> simp only [List.mem_cons, hj, false_or, htail] <;> omega

/-- Split a scan into independently checkable blocks. -/
theorem zeroDigitRows_add (q base n m start packed : ℕ) :
    zeroDigitRows q base (n + m) start packed =
      zeroDigitRows q base n start packed ++
        zeroDigitRows q base m (start + n) (packed / base ^ n) := by
  induction n generalizing start packed with
  | zero => simp [zeroDigitRows]
  | succ n ih =>
    rw [show n + 1 + m = n + m + 1 by omega]
    simp only [zeroDigitRows, ih, Nat.div_div_eq_div_mul, ← pow_succ',
      show start + 1 + n = start + (n + 1) by omega]
    split <;> rfl

end OMA.A284760
