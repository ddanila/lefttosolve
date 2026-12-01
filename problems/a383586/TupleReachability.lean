namespace OMA.S_oeis_a383586

def canEmptyFour : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, b, c, e => decide (a = 0) || decide (b = 0) || decide (c = 0) || decide (e = 0)
  | 1, a, b, c, e =>
    (a == 0) || (b == 0) || (c == 0) || (e == 0) ||
    (a == b) || (a == c) || (a == e) || (b == c) || (b == e) || (c == e)
  | d + 2, a, b, c, e =>
    (decide (a = 0)) || (decide (b = 0)) || (decide (c = 0)) || (decide (e = 0)) ||
    (decide (a ≤ b) && canEmptyFour (d + 1) (2 * a) (b - a) c e) ||
    (decide (a ≤ c) && canEmptyFour (d + 1) (2 * a) b (c - a) e) ||
    (decide (a ≤ e) && canEmptyFour (d + 1) (2 * a) b c (e - a)) ||
    (decide (b ≤ a) && canEmptyFour (d + 1) (a - b) (2 * b) c e) ||
    (decide (b ≤ c) && canEmptyFour (d + 1) a (2 * b) (c - b) e) ||
    (decide (b ≤ e) && canEmptyFour (d + 1) a (2 * b) c (e - b)) ||
    (decide (c ≤ a) && canEmptyFour (d + 1) (a - c) b (2 * c) e) ||
    (decide (c ≤ b) && canEmptyFour (d + 1) a (b - c) (2 * c) e) ||
    (decide (c ≤ e) && canEmptyFour (d + 1) a b (2 * c) (e - c)) ||
    (decide (e ≤ a) && canEmptyFour (d + 1) (a - e) b c (2 * e)) ||
    (decide (e ≤ b) && canEmptyFour (d + 1) a (b - e) c (2 * e)) ||
    (decide (e ≤ c) && canEmptyFour (d + 1) a b (c - e) (2 * e))

private theorem update01 (a b c e : ℕ) :
    Function.update (Function.update (![a, b, c, e] : State) 0 (2 * a)) 1 (b - a) =
      ![2 * a, b - a, c, e] := by
  funext k
  fin_cases k <;> simp

private theorem update02 (a b c e : ℕ) :
    Function.update (Function.update (![a, b, c, e] : State) 0 (2 * a)) 2 (c - a) =
      ![2 * a, b, c - a, e] := by
  funext k
  fin_cases k <;> simp

private theorem update03 (a b c e : ℕ) :
    Function.update (Function.update (![a, b, c, e] : State) 0 (2 * a)) 3 (e - a) =
      ![2 * a, b, c, e - a] := by
  funext k
  fin_cases k <;> simp

private theorem update10 (a b c e : ℕ) :
    Function.update (Function.update (![a, b, c, e] : State) 1 (2 * b)) 0 (a - b) =
      ![a - b, 2 * b, c, e] := by
  funext k
  fin_cases k <;> simp

private theorem update12 (a b c e : ℕ) :
    Function.update (Function.update (![a, b, c, e] : State) 1 (2 * b)) 2 (c - b) =
      ![a, 2 * b, c - b, e] := by
  funext k
  fin_cases k <;> simp

private theorem update13 (a b c e : ℕ) :
    Function.update (Function.update (![a, b, c, e] : State) 1 (2 * b)) 3 (e - b) =
      ![a, 2 * b, c, e - b] := by
  funext k
  fin_cases k <;> simp

private theorem update20 (a b c e : ℕ) :
    Function.update (Function.update (![a, b, c, e] : State) 2 (2 * c)) 0 (a - c) =
      ![a - c, b, 2 * c, e] := by
  funext k
  fin_cases k <;> simp

private theorem update21 (a b c e : ℕ) :
    Function.update (Function.update (![a, b, c, e] : State) 2 (2 * c)) 1 (b - c) =
      ![a, b - c, 2 * c, e] := by
  funext k
  fin_cases k <;> simp

private theorem update23 (a b c e : ℕ) :
    Function.update (Function.update (![a, b, c, e] : State) 2 (2 * c)) 3 (e - c) =
      ![a, b, 2 * c, e - c] := by
  funext k
  fin_cases k <;> simp

private theorem update30 (a b c e : ℕ) :
    Function.update (Function.update (![a, b, c, e] : State) 3 (2 * e)) 0 (a - e) =
      ![a - e, b, c, 2 * e] := by
  funext k
  fin_cases k <;> simp

private theorem update31 (a b c e : ℕ) :
    Function.update (Function.update (![a, b, c, e] : State) 3 (2 * e)) 1 (b - e) =
      ![a, b - e, c, 2 * e] := by
  funext k
  fin_cases k <;> simp

private theorem update32 (a b c e : ℕ) :
    Function.update (Function.update (![a, b, c, e] : State) 3 (2 * e)) 2 (c - e) =
      ![a, b, c - e, 2 * e] := by
  funext k
  fin_cases k <;> simp

theorem canEmptyFour_spec (d a b c e : ℕ) :
    canEmptyFour d a b c e = canEmptyCheckFast d ![a, b, c, e] := by
  induction d generalizing a b c e with
  | zero =>
    simp [canEmptyFour, canEmptyCheckFast, Fin.exists_fin_succ, Bool.or_assoc]
  | succ d ih =>
    cases d with
    | zero => rfl
    | succ d =>
      simp [canEmptyFour, canEmptyCheckFast, Fin.exists_fin_succ, List.finRange_succ,
        ih, Bool.or_assoc,
        update01, update02, update03, update10, update12, update13, update20, update21, update23, update30, update31, update32]
      rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthSevenTupleSample : canEmptyFour 7 164 167 228 622 = false := by decide +kernel

end OMA.S_oeis_a383586
