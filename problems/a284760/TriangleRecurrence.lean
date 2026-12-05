import SquareScreen
namespace OMA.A284760

private def triangleRowsAux {R S : Type*} [Monoid R] [Monoid S]
    (u : R) (g : S) (w : S → R) : ℕ → S → R → R → List R
  | 0, _, _, _ => []
  | n + 1, x, value, step =>
    (w x * value) :: triangleRowsAux u g w n (x * g) (value * step) (step * u)

/-- Generate weighted triangular powers by updating the value, stride, and weight input. -/
private def triangleRows {R S : Type*} [Monoid R] [Monoid S]
    (u : R) (g : S) (w : S → R) (n : ℕ) : List R :=
  triangleRowsAux u g w n 1 1 1

private theorem triangleRowsAux_eq {R S : Type*} [Monoid R] [Monoid S]
    (u : R) (g : S) (w : S → R) (n i : ℕ) :
    triangleRowsAux u g w n (g ^ i) (u ^ (i.choose 2)) (u ^ i) =
      List.ofFn (fun j : Fin n => w (g ^ (i + j.val)) * u ^ ((i + j.val).choose 2)) := by
  induction n generalizing i with
  | zero => simp [triangleRowsAux]
  | succ n ih =>
    rw [triangleRowsAux, ← pow_add, ← pow_succ, ← pow_succ,
      ← show (i + 1).choose 2 = i.choose 2 + i by
        rw [show (2 : ℕ) = 1 + 1 by decide, Nat.choose_succ_succ', Nat.choose_one_right, add_comm],
      ih, List.ofFn_succ]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    congr 1
    congr 1
    funext j
    rw [show i + 1 + j.val = i + (j.val + 1) by omega]

private theorem triangleRows_eq {R S : Type*} [Monoid R] [Monoid S]
    (u : R) (g : S) (w : S → R) (n : ℕ) :
    triangleRows u g w n = List.ofFn (fun i : Fin n => w (g ^ i.val) * u ^ (i.val.choose 2)) := by
  simpa [triangleRows] using triangleRowsAux_eq u g w n 0

private theorem ofFn_reverse {R : Type*} (n : ℕ) (f : Fin n → R) :
    (List.ofFn f).reverse = List.ofFn (fun i => f i.rev) := by
  apply List.ext_getElem
  · simp
  · intro i hleft hright
    simp [List.getElem_reverse, Fin.rev, Nat.sub_sub, Nat.add_comm]

/-- Use sequential modular multiplications for the chirp factors and generator powers. -/
def recurrenceSquareRows (p m g : ℕ) (hg : g.Coprime (p ^ 2)) : List ℕ :=
  let q := p ^ 2
  let base := primeSquareBase p m
  let u := npowBinRec (2 * p) (ZMod.unitOfCoprime g hg)
  let r := 3 * (p - 1)
  let w : ZMod p → ZMod q := fun y =>
    let x := y.val
    npowBinRec r (x : ZMod q) + npowBinRec r ((p - x : ℕ) : ZMod q)
  let a := Nat.ofDigits base ((triangleRows (↑u⁻¹ : ZMod q) (g : ZMod p) w m).reverse.map ZMod.val)
  let b := Nat.ofDigits base ((triangleRows (u : ZMod q) (1 : ZMod q) (fun _ => 1) (2 * m - 1)).map ZMod.val)
  zeroDigitRows q base m 0 (a * b / npowBinRec (m - 1) base)

theorem recurrenceSquareRows_eq (p m g : ℕ) (hg : g.Coprime (p ^ 2)) :
    recurrenceSquareRows p m g hg = primeSquareRows p m g hg := by
  simp only [recurrenceSquareRows, triangleRows_eq, ofFn_reverse, List.map_ofFn,
    primeSquareRows, primeSquarePacked, packCoefficientWindow, packCoefficients,
    primeSquareLeft, primeSquareRight, Fin.val_rev, Nat.zero_add, npowBinRec_eq_pow,
    Nat.choose_two_right, one_mul, Function.comp_def]

end OMA.A284760
