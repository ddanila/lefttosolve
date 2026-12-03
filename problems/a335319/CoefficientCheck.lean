import Mathlib

open scoped BigOperators Polynomial
open Polynomial

namespace A335319

def TruncRep (a : List ℤ) (p : ℤ[X]) : Prop :=
  ∀ n < 81, a[n]?.getD 0 = p.coeff n

def truncMonomial (k : ℕ) : List ℤ :=
  List.ofFn fun i : Fin 81 => if i.val = k then 1 else 0

def truncAdd (a b : List ℤ) : List ℤ :=
  List.ofFn fun i : Fin 81 => a[i.val]?.getD 0 + b[i.val]?.getD 0

def truncSub (a b : List ℤ) : List ℤ :=
  List.ofFn fun i : Fin 81 => a[i.val]?.getD 0 - b[i.val]?.getD 0

def truncMul (a b : List ℤ) : List ℤ :=
  List.ofFn fun i : Fin 81 => ∑ j ∈ Finset.HasAntidiagonal.antidiagonal i.val,
    let c := b[j.2]?.getD 0
    if c = 0 then 0 else a[j.1]?.getD 0 * c

theorem truncMonomial_rep (k : ℕ) : TruncRep (truncMonomial k) (X^k) := by
  intro n hn
  simp only [truncMonomial, List.getElem?_ofFn, dif_pos hn, Option.getD_some, coeff_X_pow]

theorem truncAdd_rep {a b : List ℤ} {p q : ℤ[X]} (ha : TruncRep a p) (hb : TruncRep b q) :
    TruncRep (truncAdd a b) (p+q) := by
  intro n hn
  simp only [truncAdd, List.getElem?_ofFn, dif_pos hn, Option.getD_some, coeff_add, ha n hn, hb n hn]

theorem truncSub_rep {a b : List ℤ} {p q : ℤ[X]} (ha : TruncRep a p) (hb : TruncRep b q) :
    TruncRep (truncSub a b) (p-q) := by
  intro n hn
  simp only [truncSub, List.getElem?_ofFn, dif_pos hn, Option.getD_some, coeff_sub, ha n hn, hb n hn]

theorem truncMul_rep {a b : List ℤ} {p q : ℤ[X]} (ha : TruncRep a p) (hb : TruncRep b q) :
    TruncRep (truncMul a b) (p*q) := by
  intro n hn
  simp only [truncMul, List.getElem?_ofFn, dif_pos hn, Option.getD_some, coeff_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
  rw [hb _ (by omega)]
  split_ifs with h
  · simp [h]
  · rw [ha _ (by omega)]

def truncPow (a : List ℤ) (k : ℕ) : List ℤ :=
  if h : k = 0 then truncMonomial 0 else
    let half := truncPow a (k / 2)
    let square := truncMul half half
    if k % 2 = 0 then square else truncMul square a
termination_by k
decreasing_by omega

theorem truncPow_rep {a : List ℤ} {p : ℤ[X]} (ha : TruncRep a p) (k : ℕ) :
    TruncRep (truncPow a k) (p^k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [truncPow]
    split_ifs with hk hm
    · simpa [hk] using truncMonomial_rep 0
    · have h := ih (k/2) (by omega)
      have hs : k/2 + k/2 = k := by omega
      simpa only [← pow_add, hs] using truncMul_rep h h
    · have h := ih (k/2) (by omega)
      have hs : k/2 + k/2 + 1 = k := by omega
      simpa only [← pow_add, ← pow_succ, hs] using truncMul_rep (truncMul_rep h h) ha

def truncFactor (i : ℕ) : List ℤ :=
  truncSub (truncMonomial 0) (truncMonomial i)

theorem truncFactor_rep (i : ℕ) : TruncRep (truncFactor i) (1-X^i) := by
  exact truncSub_rep (by simpa using truncMonomial_rep 0) (truncMonomial_rep i)

def truncFactorPow (i k : ℕ) : List ℤ :=
  if i = 0 then
    if k = 0 then truncMonomial 0 else List.ofFn fun _ : Fin 81 => 0
  else
    List.ofFn fun n : Fin 81 =>
      if i ∣ n.val then (-1 : ℤ)^k * (-1 : ℤ)^(k - n.val/i) * (k.choose (n.val/i) : ℤ)
      else 0

theorem truncFactorPow_rep (i k : ℕ) :
    TruncRep (truncFactorPow i k) ((1-X^i : ℤ[X])^k) := by
  intro n hn
  by_cases hi : i = 0
  · subst i
    by_cases hk : k = 0
    · simpa [truncFactorPow, hk] using truncMonomial_rep 0 n hn
    · simp only [truncFactorPow, if_true, if_neg hk, List.getElem?_ofFn, dif_pos hn,
        Option.getD_some, pow_zero, sub_self, zero_pow hk, coeff_zero]
  · have he : (1-X^i : ℤ[X])^k = expand ℤ i ((1-X : ℤ[X])^k) := by
      simp only [map_pow, map_sub, map_one, expand_X]
    rw [he, coeff_expand (Nat.pos_of_ne_zero hi)]
    simp only [truncFactorPow, if_neg hi, List.getElem?_ofFn, dif_pos hn, Option.getD_some]
    split_ifs
    · have h : (1-X : ℤ[X]) = -(X + C (-1)) := by simp; ring
      have hc : (-1 : ℤ[X]) = C (-1) := by simp
      conv_rhs => rw [h, neg_pow, hc, ← C_pow, coeff_C_mul, coeff_X_add_C_pow]
      ring
    · rfl

def truncProd (w : ℕ → ℕ) : ℕ → List ℤ
  | 0 => truncMonomial 0
  | k+1 => truncMul (truncProd w k) (truncFactorPow k (w k))

theorem truncProd_rep (w : ℕ → ℕ) (k : ℕ) :
    TruncRep (truncProd w k) (∏ i ∈ Finset.range k, (1-X^i : ℤ[X])^w i) := by
  induction k with
  | zero => simpa [truncProd] using truncMonomial_rep 0
  | succ k ih =>
    rw [truncProd, Finset.prod_range_succ]
    exact truncMul_rep ih (truncFactorPow_rep k (w k))

def h1Exponents : List ℤ :=
  [0,0,1,1,1,1,0,0,-1,-1,-1,0,0,1,1,0,0,-1,-1,-1,0,1,2,2,1,-1,-3,-3,-3,0,
    3,5,5,2,-2,-7,-8,-6,1,8,14,13,4,-8,-21,-24,-17,3,25,40,37,12,-25,-60,-68,
    -44,15,80,120,105,26,-87,-188,-209,-125,56,253,368,310,60,-289,-584,-630,
    -345,223,826,1146,920,111,-990,-1870]

def h1Exponent (i : ℕ) : ℤ := h1Exponents[i]?.getD 0

def h1Positive (i : ℕ) : ℕ := (h1Exponent i).toNat

def h1Negative (i : ℕ) : ℕ := (-h1Exponent i).toNat

noncomputable def localIntDen : ℤ[X] := (1-X)^2 * (1+X)

def truncDen : List ℤ :=
  truncMul (truncPow (truncFactor 1) 2) (truncAdd (truncMonomial 0) (truncMonomial 1))

theorem truncDen_rep : TruncRep truncDen localIntDen := by
  apply truncMul_rep (truncPow_rep (by simpa using truncFactor_rep 1) 2)
  simpa using truncAdd_rep (truncMonomial_rep 0) (truncMonomial_rep 1)


-- Evaluate short blocks against literal coefficients to bound kernel memory.

def truncAdvance (w : ℕ → ℕ) (i : ℕ) (a : List ℤ) : ℕ → List ℤ
  | 0 => a
  | k+1 => truncMul (truncAdvance w i a k) (truncFactorPow (i+k) (w (i+k)))

theorem truncAdvance_eq (w : ℕ → ℕ) (i k : ℕ) :
    truncAdvance w i (truncProd w i) k = truncProd w (i+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [truncAdvance, ih, Nat.add_succ, truncProd]

private def coeffPositive3 : List ℤ := [1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive3_eq : truncProd h1Positive 3 = coeffPositive3 := by
  change truncProd h1Positive (0+3) = coeffPositive3
  rw [← truncAdvance_eq]
  decide +kernel

private def coeffPositive6 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive6_eq : truncProd h1Positive 6 = coeffPositive6 := by
  change truncProd h1Positive (3+3) = coeffPositive6
  rw [← truncAdvance_eq]
  rw [coeffPositive3_eq]
  decide +kernel

private def coeffPositive9 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive9_eq : truncProd h1Positive 9 = coeffPositive9 := by
  change truncProd h1Positive (6+3) = coeffPositive9
  rw [← truncAdvance_eq]
  rw [coeffPositive6_eq]
  decide +kernel

private def coeffPositive12 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive12_eq : truncProd h1Positive 12 = coeffPositive12 := by
  change truncProd h1Positive (9+3) = coeffPositive12
  rw [← truncAdvance_eq]
  rw [coeffPositive9_eq]
  decide +kernel

private def coeffPositive15 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -3, -1, 1, 2, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive15_eq : truncProd h1Positive 15 = coeffPositive15 := by
  change truncProd h1Positive (12+3) = coeffPositive15
  rw [← truncAdvance_eq]
  rw [coeffPositive12_eq]
  decide +kernel

private def coeffPositive18 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -3, -1, 1, 2, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive18_eq : truncProd h1Positive 18 = coeffPositive18 := by
  change truncProd h1Positive (15+3) = coeffPositive18
  rw [← truncAdvance_eq]
  rw [coeffPositive15_eq]
  decide +kernel

private def coeffPositive21 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -3, -1, 1, 2, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive21_eq : truncProd h1Positive 21 = coeffPositive21 := by
  change truncProd h1Positive (18+3) = coeffPositive21
  rw [← truncAdvance_eq]
  rw [coeffPositive18_eq]
  decide +kernel

private def coeffPositive24 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 5, 7, 5, 1, -5, -8, -7, -2, 3, 6, 7, 5, 1, -5, -9, -10, -5, 4, 11, 15, 10, 0, -12, -18, -14, -4, 9, 17, 17, 8, -3, -13, -17, -14, -4, 9, 19, 21, 12, -5, -20, -25, -20, -2, 16, 25, 22, 8, -8, -21, -22, -14, 0, 14, 22, 21, 8]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive24_eq : truncProd h1Positive 24 = coeffPositive24 := by
  change truncProd h1Positive (21+3) = coeffPositive24
  rw [← truncAdvance_eq]
  rw [coeffPositive21_eq]
  decide +kernel

private def coeffPositive27 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -8, -4, 2, 6, 8, 6, 2, -4, -9, -11, -7, 2, 10, 16, 13, 4, -9, -18, -19, -11, 4, 16, 22, 16, 4, -11, -20, -20, -11, 4, 18, 26, 21, 5, -15, -29, -31, -17, 6, 25, 34, 26, 6, -17, -31, -31, -17, 6, 25, 34, 25]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive27_eq : truncProd h1Positive 27 = coeffPositive27 := by
  change truncProd h1Positive (24+3) = coeffPositive27
  rw [← truncAdvance_eq]
  rw [coeffPositive24_eq]
  decide +kernel

private def coeffPositive30 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -8, -4, 2, 6, 8, 6, 2, -4, -9, -11, -7, 2, 10, 16, 13, 4, -9, -18, -19, -11, 4, 16, 22, 16, 4, -11, -20, -20, -11, 4, 18, 26, 21, 5, -15, -29, -31, -17, 6, 25, 34, 26, 6, -17, -31, -31, -17, 6, 25, 34, 25]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive30_eq : truncProd h1Positive 30 = coeffPositive30 := by
  change truncProd h1Positive (27+3) = coeffPositive30
  rw [← truncAdvance_eq]
  rw [coeffPositive27_eq]
  decide +kernel

private def coeffPositive33 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 14, 21, 16, 4, -15, -27, -26, -9, 10, 23, 29, 23, 6, -20, -39, -42, -23, 13, 48, 66, 51, 7, -52, -93, -91, -39, 38, 105, 133, 97, 4, -112, -182, -164, -59, 91, 213, 237, 137, -32, -193, -275, -245, -89, 136, 325, 374, 234]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive33_eq : truncProd h1Positive 33 = coeffPositive33 := by
  change truncProd h1Positive (30+3) = coeffPositive33
  rw [← truncAdvance_eq]
  rw [coeffPositive30_eq]
  decide +kernel

private def coeffPositive36 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -27, -28, -13, 8, 23, 31, 25, 8, -18, -39, -44, -27, 9, 46, 68, 57, 15, -46, -93, -99, -53, 26, 101, 141, 113, 26, -94, -182, -191, -101, 58, 204, 266, 191, 21, -173, -294, -291, -148, 89, 312, 413, 312]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive36_eq : truncProd h1Positive 36 = coeffPositive36 := by
  change truncProd h1Positive (33+3) = coeffPositive36
  rw [← truncAdvance_eq]
  rw [coeffPositive33_eq]
  decide +kernel

private def coeffPositive39 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -28, -12, 9, 24, 31, 24, 6, -19, -39, -43, -26, 10, 47, 68, 56, 13, -48, -94, -98, -50, 30, 104, 141, 109, 19, -100, -184, -187, -93, 69, 213, 266, 179, 0, -191, -300, -278, -121, 117, 325, 405, 289]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive39_eq : truncProd h1Positive 39 = coeffPositive39 := by
  change truncProd h1Positive (36+3) = coeffPositive39
  rw [← truncAdvance_eq]
  rw [coeffPositive36_eq]
  decide +kernel

private def coeffPositive42 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 46, 66, 51, 11, -49, -88, -83, -31, 32, 82, 103, 83, 18, -78, -151, -160, -82, 55, 191, 260, 203, 26, -212, -382, -378, -167, 163, 465, 596, 448, 21, -527, -894, -851, -335, 445, 1138, 1369, 916]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive42_eq : truncProd h1Positive 42 = coeffPositive42 := by
  change truncProd h1Positive (39+3) = coeffPositive42
  rw [← truncAdvance_eq]
  rw [coeffPositive39_eq]
  decide +kernel

private def coeffPositive45 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 42, 66, 55, 15, -45, -88, -87, -39, 28, 82, 107, 87, 22, -74, -151, -164, -90, 47, 187, 264, 215, 42, -200, -382, -394, -195, 139, 457, 612, 480, 65, -491, -894, -899, -419, 373, 1114, 1421, 1028]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive45_eq : truncProd h1Positive 45 = coeffPositive45 := by
  change truncProd h1Positive (42+3) = coeffPositive45
  rw [← truncAdvance_eq]
  rw [coeffPositive42_eq]
  decide +kernel

private def coeffPositive48 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 42, 66, 55, 15, -45, -91, -87, -36, 31, 85, 107, 84, 16, -77, -151, -161, -87, 50, 190, 264, 212, 36, -206, -385, -391, -186, 151, 466, 612, 468, 44, -509, -900, -887, -395, 406, 1141, 1421, 992]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive48_eq : truncProd h1Positive 48 = coeffPositive48 := by
  change truncProd h1Positive (45+3) = coeffPositive48
  rw [← truncAdvance_eq]
  rw [coeffPositive45_eq]
  decide +kernel

private def coeffPositive51 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 42, 66, 55, 15, -45, -91, -112, -76, 19, 150, 209, 161, 28, -167, -293, -275, -99, 115, 292, 366, 289, 48, -296, -552, -570, -275, 229, 723, 958, 736, 55, -844, -1478, -1436, -597, 692, 1884, 2382, 1759]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive51_eq : truncProd h1Positive 51 = coeffPositive51 := by
  change truncProd h1Positive (48+3) = coeffPositive51
  rw [← truncAdvance_eq]
  rw [coeffPositive48_eq]
  decide +kernel

private def coeffPositive54 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 42, 66, 55, 15, -45, -91, -112, -76, 19, 138, 209, 173, 40, -155, -293, -287, -123, 103, 292, 378, 301, 60, -284, -552, -582, -299, 205, 711, 970, 772, 103, -808, -1478, -1484, -681, 620, 1860, 2430, 1855]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive54_eq : truncProd h1Positive 54 = coeffPositive54 := by
  change truncProd h1Positive (51+3) = coeffPositive54
  rw [← truncAdvance_eq]
  rw [coeffPositive51_eq]
  decide +kernel

private def coeffPositive57 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 42, 66, 55, 15, -45, -91, -112, -76, 19, 138, 209, 173, 40, -155, -308, -287, -108, 118, 307, 378, 286, 30, -299, -552, -567, -284, 220, 726, 970, 757, 73, -838, -1493, -1469, -636, 680, 1905, 2430, 1795]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive57_eq : truncProd h1Positive 57 = coeffPositive57 := by
  change truncProd h1Positive (54+3) = coeffPositive57
  rw [← truncAdvance_eq]
  rw [coeffPositive54_eq]
  decide +kernel

private def coeffPositive60 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 42, 66, 55, 15, -45, -91, -112, -76, 19, 138, 209, 173, 40, -155, -308, -367, -228, 93, 507, 683, 511, 55, -579, -977, -897, -309, 420, 1031, 1275, 982, 98, -1118, -1998, -1999, -886, 935, 2690, 3465, 2575]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive60_eq : truncProd h1Positive 60 = coeffPositive60 := by
  change truncProd h1Positive (57+3) = coeffPositive60
  rw [← truncAdvance_eq]
  rw [coeffPositive57_eq]
  decide +kernel

private def coeffPositive63 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 42, 66, 55, 15, -45, -91, -112, -76, 19, 138, 209, 173, 40, -155, -308, -367, -228, 93, 481, 683, 537, 81, -553, -977, -923, -361, 394, 1031, 1301, 1008, 124, -1092, -1998, -2025, -938, 883, 2664, 3491, 2653]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive63_eq : truncProd h1Positive 63 = coeffPositive63 := by
  change truncProd h1Positive (60+3) = coeffPositive63
  rw [← truncAdvance_eq]
  rw [coeffPositive60_eq]
  decide +kernel

private def coeffPositive66 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 42, 66, 55, 15, -45, -91, -112, -76, 19, 138, 209, 173, 40, -155, -308, -367, -228, 93, 481, 683, 537, 81, -553, -1033, -923, -305, 450, 1087, 1301, 952, 12, -1148, -1998, -1969, -882, 939, 2720, 3491, 2597]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive66_eq : truncProd h1Positive 66 = coeffPositive66 := by
  change truncProd h1Positive (63+3) = coeffPositive66
  rw [← truncAdvance_eq]
  rw [coeffPositive63_eq]
  decide +kernel

private def coeffPositive69 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 42, 66, 55, 15, -45, -91, -112, -76, 19, 138, 209, 173, 40, -155, -308, -367, -228, 93, 481, 683, 537, 81, -553, -1033, -1176, -673, 393, 1708, 2232, 1630, 69, -2022, -3297, -2957, -939, 1560, 3651, 4422, 3275]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive69_eq : truncProd h1Positive 69 = coeffPositive69 := by
  change truncProd h1Positive (66+3) = coeffPositive69
  rw [← truncAdvance_eq]
  rw [coeffPositive66_eq]
  decide +kernel

private def coeffPositive72 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 42, 66, 55, 15, -45, -91, -112, -76, 19, 138, 209, 173, 40, -155, -308, -367, -228, 93, 481, 683, 537, 81, -553, -1033, -1176, -673, 393, 1648, 2232, 1690, 129, -1962, -3297, -3017, -1059, 1500, 3651, 4482, 3335]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive72_eq : truncProd h1Positive 72 = coeffPositive72 := by
  change truncProd h1Positive (69+3) = coeffPositive72
  rw [← truncAdvance_eq]
  rw [coeffPositive69_eq]
  decide +kernel

private def coeffPositive75 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 42, 66, 55, 15, -45, -91, -112, -76, 19, 138, 209, 173, 40, -155, -308, -367, -228, 93, 481, 683, 537, 81, -553, -1033, -1176, -673, 393, 1648, 2232, 1690, 129, -1962, -3520, -3017, -836, 1723, 3874, 4482, 3112]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive75_eq : truncProd h1Positive 75 = coeffPositive75 := by
  change truncProd h1Positive (72+3) = coeffPositive75
  rw [← truncAdvance_eq]
  rw [coeffPositive72_eq]
  decide +kernel

private def coeffPositive78 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 42, 66, 55, 15, -45, -91, -112, -76, 19, 138, 209, 173, 40, -155, -308, -367, -228, 93, 481, 683, 537, 81, -553, -1033, -1176, -673, 393, 1648, 2232, 1690, 129, -1962, -3520, -3843, -1982, 1629, 5846, 7374, 5178]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive78_eq : truncProd h1Positive 78 = coeffPositive78 := by
  change truncProd h1Positive (75+3) = coeffPositive78
  rw [← truncAdvance_eq]
  rw [coeffPositive75_eq]
  decide +kernel

private def coeffPositive81 : List ℤ := [1, 0, -1, -1, -1, 0, 1, 2, 1, 0, -1, -1, -1, -1, 0, 1, 2, 2, 1, -1, -3, -4, -3, 0, 4, 7, 6, 2, -4, -8, -11, -9, 0, 12, 21, 18, 6, -13, -28, -36, -26, 4, 42, 66, 55, 15, -45, -91, -112, -76, 19, 138, 209, 173, 40, -155, -308, -367, -228, 93, 481, 683, 537, 81, -553, -1033, -1176, -673, 393, 1648, 2232, 1690, 129, -1962, -3520, -3843, -1982, 1629, 5735, 7374, 5289]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffPositive81_eq : truncProd h1Positive 81 = coeffPositive81 := by
  change truncProd h1Positive (78+3) = coeffPositive81
  rw [← truncAdvance_eq]
  rw [coeffPositive78_eq]
  decide +kernel

private def coeffNegative3 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative3_eq : truncProd h1Negative 3 = coeffNegative3 := by
  change truncProd h1Negative (0+3) = coeffNegative3
  rw [← truncAdvance_eq]
  decide +kernel

private def coeffNegative6 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative6_eq : truncProd h1Negative 6 = coeffNegative6 := by
  change truncProd h1Negative (3+3) = coeffNegative6
  rw [← truncAdvance_eq]
  rw [coeffNegative3_eq]
  decide +kernel

private def coeffNegative9 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative9_eq : truncProd h1Negative 9 = coeffNegative9 := by
  change truncProd h1Negative (6+3) = coeffNegative9
  rw [← truncAdvance_eq]
  rw [coeffNegative6_eq]
  decide +kernel

private def coeffNegative12 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative12_eq : truncProd h1Negative 12 = coeffNegative12 := by
  change truncProd h1Negative (9+3) = coeffNegative12
  rw [← truncAdvance_eq]
  rw [coeffNegative9_eq]
  decide +kernel

private def coeffNegative15 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative15_eq : truncProd h1Negative 15 = coeffNegative15 := by
  change truncProd h1Negative (12+3) = coeffNegative15
  rw [← truncAdvance_eq]
  rw [coeffNegative12_eq]
  decide +kernel

private def coeffNegative18 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative18_eq : truncProd h1Negative 18 = coeffNegative18 := by
  change truncProd h1Negative (15+3) = coeffNegative18
  rw [← truncAdvance_eq]
  rw [coeffNegative15_eq]
  decide +kernel

private def coeffNegative21 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 1, 0, 0, 0, 0, -1, -1, -2, -1, -1, 0, 0, 0, 0, -1, -1, -2, -1, -1, 0, 0, 0, 0, 1, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative21_eq : truncProd h1Negative 21 = coeffNegative21 := by
  change truncProd h1Negative (18+3) = coeffNegative21
  rw [← truncAdvance_eq]
  rw [coeffNegative18_eq]
  decide +kernel

private def coeffNegative24 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 1, 0, 0, 0, 0, -1, -1, -2, -1, -1, 0, 0, 0, 0, -1, -1, -2, -1, -1, 0, 0, 0, 0, 1, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative24_eq : truncProd h1Negative 24 = coeffNegative24 := by
  change truncProd h1Negative (21+3) = coeffNegative24
  rw [← truncAdvance_eq]
  rw [coeffNegative21_eq]
  decide +kernel

private def coeffNegative27 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, 2, 1, 0, 0, 0, 1, 3, 3, 1, -1, -1, 0, 0, 0, 0, -1, -1, -2, -1, -1, 0, 0, -1, -2, -4, -6, -5, -1, 1, 0, 0, -2, -2, -1, 4, 4, 3, 0, 0, 0, 1, 4, 5, 6, 3, 2, 0, 0, 3, 5, 6, 4, 1]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative27_eq : truncProd h1Negative 27 = coeffNegative27 := by
  change truncProd h1Negative (24+3) = coeffNegative27
  rw [← truncAdvance_eq]
  rw [coeffNegative24_eq]
  decide +kernel

private def coeffNegative30 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 3, 6, 7, 5, 2, 0, 0, 0, 0, -1, -1, -2, -1, -1, 0, 0, -1, -2, -4, -3, -5, -4, -5, -3, 0, -2, -5, -13, -17, -20, -12, -6, 0, 0, 1, 4, 8, 12, 12, 11, 6, 3, 3, 8, 15, 22, 28]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative30_eq : truncProd h1Negative 30 = coeffNegative30 := by
  change truncProd h1Negative (27+3) = coeffNegative30
  rw [← truncAdvance_eq]
  rw [coeffNegative27_eq]
  decide +kernel

private def coeffNegative33 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 3, 6, 7, 5, 2, 0, 0, 0, 0, -1, -1, -2, -1, -1, 0, 0, -1, -2, -4, -3, -5, -4, -5, -3, 0, -2, -5, -13, -17, -20, -12, -6, 0, 0, 1, 4, 8, 12, 12, 11, 6, 3, 3, 8, 15, 22, 28]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative33_eq : truncProd h1Negative 33 = coeffNegative33 := by
  change truncProd h1Negative (30+3) = coeffNegative33
  rw [← truncAdvance_eq]
  rw [coeffNegative30_eq]
  decide +kernel

private def coeffNegative36 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, 7, 5, 2, 0, 0, 0, 2, 8, 8, 5, -1, -1, 0, 0, -1, -2, -4, -3, -5, -4, -5, -3, 0, -2, -3, -4, -8, -15, -19, -6, 0, -2, -11, -15, -27, -47, -27, -3, 6, 3, 2, -5, -12, -2, 23]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative36_eq : truncProd h1Negative 36 = coeffNegative36 := by
  change truncProd h1Negative (33+3) = coeffNegative36
  rw [← truncAdvance_eq]
  rw [coeffNegative33_eq]
  decide +kernel

private def coeffNegative39 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 8, 16, 19, 13, 5, 0, 0, -1, -2, -4, -3, -5, -4, -5, -3, 0, -2, -3, -4, 0, -1, -5, -8, -6, -2, -11, -23, -41, -45, -49, -37, -25, -9, 2, -5, -28, -78, -117]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative39_eq : truncProd h1Negative 39 = coeffNegative39 := by
  change truncProd h1Negative (36+3) = coeffNegative39
  rw [← truncAdvance_eq]
  rw [coeffNegative36_eq]
  decide +kernel

private def coeffNegative42 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 8, 16, 19, 13, 5, 0, 0, -1, -2, -4, -3, -5, -4, -5, -3, 0, -2, -3, -4, 0, -1, -5, -8, -6, -2, -11, -23, -41, -45, -49, -37, -25, -9, 2, -5, -28, -78, -117]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative42_eq : truncProd h1Negative 42 = coeffNegative42 := by
  change truncProd h1Negative (39+3) = coeffNegative42
  rw [← truncAdvance_eq]
  rw [coeffNegative39_eq]
  decide +kernel

private def coeffNegative45 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 0, -5, 19, 13, 5, 0, 0, -1, 6, 25, 26, 16, -4, -5, -3, 0, -2, -3, -4, 0, -1, -5, -8, -6, -2, -11, -15, -12, -16, -36, -58, -25, -9, -6, -34, -41, -49, -88]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative45_eq : truncProd h1Negative 45 = coeffNegative45 := by
  change truncProd h1Negative (42+3) = coeffNegative45
  rw [← truncAdvance_eq]
  rw [coeffNegative42_eq]
  decide +kernel

private def coeffNegative48 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 0, -5, -5, -4, 5, 0, 0, -1, 6, 25, 50, 57, 37, 12, -3, 0, -2, -3, -4, 0, -1, -5, -8, -6, -2, -11, -15, -12, 8, 5, -17, -32, -26, -6, -34, -65, -90, -81]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative48_eq : truncProd h1Negative 48 = coeffNegative48 := by
  change truncProd h1Negative (45+3) = coeffNegative48
  rw [← truncAdvance_eq]
  rw [coeffNegative45_eq]
  decide +kernel

private def coeffNegative51 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 0, -5, -5, -4, 5, 0, 0, -1, 6, 25, 50, 57, 37, 12, -3, 0, -2, -3, -4, 0, -1, -5, -8, -6, -2, -11, -15, -12, 8, 5, -17, -32, -26, -6, -34, -65, -90, -81]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative51_eq : truncProd h1Negative 51 = coeffNegative51 := by
  change truncProd h1Negative (48+3) = coeffNegative51
  rw [← truncAdvance_eq]
  rw [coeffNegative48_eq]
  decide +kernel

private def coeffNegative54 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 0, -5, -5, -4, 5, 0, 0, -1, 6, 0, -10, 57, 37, 12, -3, 0, -2, 22, 81, 85, 59, -5, -8, -6, -2, -11, -15, -12, 8, 5, -17, -32, -26, -6, -34, -40, -5, 4]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative54_eq : truncProd h1Negative 54 = coeffNegative54 := by
  change truncProd h1Negative (51+3) = coeffNegative54
  rw [← truncAdvance_eq]
  rw [coeffNegative51_eq]
  decide +kernel

private def coeffNegative57 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 0, -5, -5, -4, 5, 0, 0, -1, 6, 0, -10, -11, -7, 12, -3, 0, -2, 22, 81, 153, 171, 107, 36, -6, -2, -11, -15, -12, 8, 5, -17, -32, -26, -6, -34, -40, -5, 72]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative57_eq : truncProd h1Negative 57 = coeffNegative57 := by
  change truncProd h1Negative (54+3) = coeffNegative57
  rw [← truncAdvance_eq]
  rw [coeffNegative54_eq]
  decide +kernel

private def coeffNegative60 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 0, -5, -5, -4, 5, 0, 0, -1, 6, 0, -10, -11, -7, 12, -3, 0, -2, 22, 81, 153, 171, 107, 36, -6, -2, -11, -15, -12, 8, 5, -17, -32, -26, -6, -34, -40, -5, 72]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative60_eq : truncProd h1Negative 60 = coeffNegative60 := by
  change truncProd h1Negative (57+3) = coeffNegative60
  rw [← truncAdvance_eq]
  rw [coeffNegative57_eq]
  decide +kernel

private def coeffNegative63 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 0, -5, -5, -4, 5, 0, 0, -1, 6, 0, -10, -11, -7, 12, -3, 0, -2, 22, -6, -35, 171, 107, 36, -6, -2, -11, 72, 263, 283, 193, -17, -32, -26, -6, -34, -40, -5, 72]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative63_eq : truncProd h1Negative 63 = coeffNegative63 := by
  change truncProd h1Negative (60+3) = coeffNegative63
  rw [← truncAdvance_eq]
  rw [coeffNegative60_eq]
  decide +kernel

private def coeffNegative66 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 0, -5, -5, -4, 5, 0, 0, -1, 6, 0, -10, -11, -7, 12, -3, 0, -2, 22, -6, -35, -38, -18, 36, -6, -2, -11, 72, 263, 492, 527, 317, 93, -26, -6, -34, -40, -5, 72]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative66_eq : truncProd h1Negative 66 = coeffNegative66 := by
  change truncProd h1Negative (63+3) = coeffNegative66
  rw [← truncAdvance_eq]
  rw [coeffNegative63_eq]
  decide +kernel

private def coeffNegative69 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 0, -5, -5, -4, 5, 0, 0, -1, 6, 0, -10, -11, -7, 12, -3, 0, -2, 22, -6, -35, -38, -18, 36, -6, -2, -11, 72, 263, 492, 527, 317, 93, -26, -6, -34, -40, -5, 72]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative69_eq : truncProd h1Negative 69 = coeffNegative69 := by
  change truncProd h1Negative (66+3) = coeffNegative69
  rw [← truncAdvance_eq]
  rw [coeffNegative66_eq]
  decide +kernel

private def coeffNegative72 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 0, -5, -5, -4, 5, 0, 0, -1, 6, 0, -10, -11, -7, 12, -3, 0, -2, 22, -6, -35, -38, -18, 36, -6, -2, -11, 72, -26, -92, 527, 317, 93, -26, -6, -34, 249, 868, 945]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative72_eq : truncProd h1Negative 72 = coeffNegative72 := by
  change truncProd h1Negative (69+3) = coeffNegative72
  rw [← truncAdvance_eq]
  rw [coeffNegative69_eq]
  decide +kernel

private def coeffNegative75 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 0, -5, -5, -4, 5, 0, 0, -1, 6, 0, -10, -11, -7, 12, -3, 0, -2, 22, -6, -35, -38, -18, 36, -6, -2, -11, 72, -26, -92, -103, -28, 93, -26, -6, -34, 249, 868, 1575]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative75_eq : truncProd h1Negative 75 = coeffNegative75 := by
  change truncProd h1Negative (72+3) = coeffNegative75
  rw [← truncAdvance_eq]
  rw [coeffNegative72_eq]
  decide +kernel

private def coeffNegative78 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 0, -5, -5, -4, 5, 0, 0, -1, 6, 0, -10, -11, -7, 12, -3, 0, -2, 22, -6, -35, -38, -18, 36, -6, -2, -11, 72, -26, -92, -103, -28, 93, -26, -6, -34, 249, 868, 1575]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative78_eq : truncProd h1Negative 78 = coeffNegative78 := by
  change truncProd h1Negative (75+3) = coeffNegative78
  rw [← truncAdvance_eq]
  rw [coeffNegative75_eq]
  decide +kernel

private def coeffNegative81 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 1, 1, -1, -1, -1, 2, 0, 0, 0, 2, 0, -5, -5, -4, 5, 0, 0, -1, 6, 0, -10, -11, -7, 12, -3, 0, -2, 22, -6, -35, -38, -18, 36, -6, -2, -11, 72, -26, -92, -103, -28, 93, -26, -6, -34, 249, -122, -295]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coeffNegative81_eq : truncProd h1Negative 81 = coeffNegative81 := by
  change truncProd h1Negative (78+3) = coeffNegative81
  rw [← truncAdvance_eq]
  rw [coeffNegative78_eq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem h1_coefficients_checked :
    truncMul (truncAdd truncDen (truncMonomial 2)) (truncProd h1Positive 81) =
      truncMul truncDen (truncProd h1Negative 81) := by
  rw [coeffPositive81_eq, coeffNegative81_eq]
  decide +kernel

end A335319

namespace A335319

theorem h1_int_vanish (i : ℕ) (hi : i < 81) :
    (((localIntDen + X^2) * ∏ j ∈ Finset.range 81, (1-X^j : ℤ[X])^h1Positive j) -
      localIntDen * ∏ j ∈ Finset.range 81, (1-X^j : ℤ[X])^h1Negative j).coeff i = 0 := by
  have ha := truncMul_rep (truncAdd_rep truncDen_rep (truncMonomial_rep 2))
    (truncProd_rep h1Positive 81) i hi
  have hb := truncMul_rep truncDen_rep (truncProd_rep h1Negative 81) i hi
  rw [h1_coefficients_checked] at ha
  rw [coeff_sub, ← ha, hb, sub_self]

theorem h1_real_vanish (i : ℕ) (hi : i < 81) :
    (((localPolyDen + X^2) * localPolyProd (Finset.range 81) h1Positive) -
      localPolyDen * localPolyProd (Finset.range 81) h1Negative).coeff i = 0 := by
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  have h := congrArg f (h1_int_vanish i hi)
  rw [← Polynomial.coeff_map] at h
  simpa only [localPolyDen, localIntDen, localPolyProd, Polynomial.map_prod, Polynomial.map_mul,
    Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_one,
    Polynomial.map_X, map_zero] using h

theorem h1_weight_rat :
    (∑ i ∈ Finset.range 81, ((h1Positive i + h1Negative i : ℕ) : ℚ) * (1/4 : ℚ)^i) ≤ 1/10 := by
  decide +kernel

theorem h1_weight_real :
    (∑ i ∈ Finset.range 81, ((h1Positive i + h1Negative i : ℕ) : ℝ) * (1/4 : ℝ)^i) ≤ 1/10 := by
  have h := Rat.cast_mono (K := ℝ) h1_weight_rat
  simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat] using h

theorem h1_weight_positive :
    (∑ i ∈ Finset.range 81, (h1Positive i : ℝ) * (1/4 : ℝ)^i) ≤ 1/10 :=
  (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (h1Positive i) (h1Negative i))
      (by positivity)).trans h1_weight_real

theorem h1_weight_negative :
    (∑ i ∈ Finset.range 81, (h1Negative i : ℝ) * (1/4 : ℝ)^i) ≤ 1/10 :=
  (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left (h1Negative i) (h1Positive i))
      (by positivity)).trans h1_weight_real

end A335319
