import OMAReductions.R_mo_151173_R1

/-! The mask and finite convolution certificate method are adapted from
PartitionNine.seed106 in https://github.com/lefttosolve2/open-math-agents/pull/112141.
We test the next coefficient with the fresh sign removed. -/
namespace PartitionObstruction
open PowerSeries OMA.S_mo_151173 OMA.R_mo_151173_R1.PartitionNine

def seed (k j : ℕ) : ℤ :=
  let masks : Array ℕ := #[46029439630534487897943779170531,6560803062808576,13358858240,19623936,922965,59989,6229,469,1973]
  if 0 < j ∧ ((masks[k-1]?).getD 0).testBit (j-1) then -1 else 1

def old (k j : ℕ) : ℤ := if k*j = 107 then 0 else seed k j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem obstruction : coeff 107 (∏ k ∈ Finset.Icc 1 9, signedFactor k (old k)) = 16 := by
  let a := old
  let base := Array.ofFn fun i : Fin 108 => if i.val = 0 then (1 : ℤ) else 0
  let step (k : ℕ) (prev : Array ℤ) : Array ℤ := Array.ofFn fun i : Fin 108 =>
    ∑ d ∈ Finset.range (i.val+1), if k ∣ d then a k (d/k) * (prev[i.val-d]?).getD 0 else 0
  have hcorrect (ks : List ℕ) (i : ℕ) (hi : i < 108) :
      ((ks.foldr step base)[i]?).getD 0 =
        coeff i ((ks.map fun k => signedFactor k (a k)).prod) := by
    induction ks generalizing i with
    | nil => simp [base,hi,coeff_one]
    | cons k ks ih =>
      simp only [List.foldr_cons, step,Array.getElem?_ofFn,hi,dif_pos,Option.getD_some,
        List.map_cons,List.prod_cons,coeff_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply Finset.sum_congr rfl
      intro d hd
      simp only [signedFactor,coeff_mk]
      rw [ih (i-d) (by omega)]
      split <;> simp [signedFactor]
  let parts : List ℕ := [1,2,3,4,5,6,7,8,9]
  let history : Array (Array ℤ) := #[
    #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, -1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, -1, -1, -1, -1, -1, -1, 0, 0, 1, 1, 1, 1, 1, 1, -1, 0, -1, -1, -1, -1, -1, -1, 1, 1, -1, 1, 1, 1, 1, 1, -1, -1, -2, 1, -1, -1, -1, -1, 1, 1, 2, 0, -1, 1, 1, 1, -1, -1, 0, 0, -2, 1, -1, -1, 1, 1, 2, -2, 2, 0, -1, 1, -1, -1, 0, 0, 0, 0],
    #[1, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 1, 1, 2, 1, 1, 0, 0, -1, -1, -2, -2, -2, -1, -1, 1, 1, 2, 2, 3, 2, 2, 0, 0, -2, -2, -3, -3, -3, -1, -1, 1, 1, 3, 3, 4, 2, 2, 0, 0, -2, -4, -4, -3, -3, -1, -1, 1, 3, 5, 6, 2, 2, 2, 0, -2, -4, -5, -5, -6, -1, -1, 1, 3, 6, 4, 7, 5, 3, -2, -2, -5, -5, -8, -6, -3, 0, -2, 4, 4, 9, 7, 6, 2, 0, 0, 0, -8, -8, -7, -5, -2, 2, 0, 4],
    #[1, 0, 0, 0, 0, 0, -1, -1, -1, -1, 0, 0, 1, 1, 2, 2, 2, 1, 0, -1, -2, -3, -3, -3, -2, -1, 1, 2, 4, 4, 4, 3, 2, 0, -2, -4, -4, -5, -4, -3, -1, 1, 3, 4, 5, 4, 4, 2, 1, -2, -3, -4, -4, -4, -3, -2, 0, 1, 3, 3, 4, 3, 3, 3, -1, -1, -2, -3, -3, -5, 0, -2, -2, 2, 2, 4, 1, 4, 2, 1, 1, -3, -1, -4, -3, -2, -3, 1, 2, 4, -1, 2, 3, 2, -1, -4, -1, -2, 1, 2, -1, 2, 2, 3, 1, 0, -3, -4],
    #[1, 0, 0, 0, 0, -1, -1, -1, -1, -1, 1, 1, 2, 2, 3, 1, 1, -1, -2, -4, -3, -4, -2, -1, 2, 2, 5, 4, 5, 2, 2, -2, -2, -5, -4, -6, -2, -3, 1, 1, 5, 3, 6, 3, 4, -1, 1, -4, -2, -6, -2, -5, 0, -2, 3, 0, 5, 1, 5, 0, 4, -2, 2, -2, -1, -5, 0, -5, -1, -4, 5, -2, 3, 3, 6, 1, 3, 1, -1, -5, 2, -8, -4, -5, 0, -2, 3, 5, 7, 6, 5, 1, 0, -5, -7, -11, -4, -4, 2, 7, 6, 8, 8, 5, -2, -4, -7, -10],
    #[1, 0, 0, 0, 1, -1, -1, -1, 0, -2, 0, 0, 2, 0, 3, 1, 3, -1, 1, -3, 0, -5, -1, -4, 2, -3, 4, 0, 7, -1, 6, -2, 5, -6, 2, -8, 3, -9, 3, -7, 8, -6, 9, -4, 12, -7, 10, -8, 10, -13, 8, -13, 8, -15, 11, -13, 13, -12, 18, -11, 19, -12, 18, -15, 16, -21, 12, -22, 11, -25, 19, -18, 18, -14, 33, -11, 25, -11, 26, -24, 13, -31, 6, -37, 9, -29, 21, -10, 34, -1, 40, -3, 28, -18, 9, -38, 0, -36, -1, -27, 14, -8, 27, 4, 30, 4, 26, -4],
    #[1, 0, 0, 1, 1, -1, 0, 0, -1, -2, 0, -1, 0, 0, 2, 1, 3, 1, 2, 0, 1, -3, -1, -3, -1, -4, 1, -1, 3, 0, 5, 1, 5, -1, 3, -3, 2, -6, 0, -5, 2, -6, 4, -2, 6, -3, 8, -2, 7, -5, 6, -6, 3, -9, 5, -10, 4, -7, 8, -7, 12, -4, 11, -3, 12, -10, 9, -10, 1, -18, 9, -17, 2, -7, 18, -7, 22, 5, 21, -4, 18, -20, 2, -25, -9, -35, 6, -17, 13, 3, 41, 6, 39, 5, 21, -23, 5, -43, -12, -42, -5, -32, 23, -9, 40, 11, 53, 4],
    #[1, 0, 1, 1, 2, 0, 2, 0, 1, -2, 1, -3, 1, -3, 3, -2, 6, -1, 8, -1, 9, -4, 8, -7, 7, -11, 8, -12, 11, -12, 16, -11, 21, -12, 24, -15, 26, -21, 26, -26, 28, -32, 32, -34, 38, -37, 46, -39, 53, -44, 59, -50, 62, -59, 67, -69, 71, -76, 79, -83, 91, -87, 102, -90, 114, -100, 123, -110, 124, -128, 131, -145, 135, -154, 151, -157, 175, -154, 198, -154, 214, -176, 214, -203, 201, -242, 203, -257, 218, -252, 265, -236, 308, -227, 329, -250, 328, -303, 300, -349, 289, -389, 310, -382, 360, -361, 423, -337],
    #[1, -1, 0, 1, 1, -1, 1, 1, 0, 0, 1, 0, -1, 0, 1, -1, -1, 0, 0, -1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, -1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, -1, -1, -1, 1, 0, -1, 0, 0, 1, 0, 1, -1, -1, 1, 1, 1, 1, 0, 1, 1, 0, -1, -1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, -1, 0, 0, 0, 0, 1, 0, 16]]
  let row (i : ℕ) := (history[i]?).getD (#[] : Array ℤ)
  have hbase : base = row 0 := by decide +kernel
  have e1 : step 9 (row 0) = row 1 := by decide +kernel
  have e2 : step 8 (row 1) = row 2 := by decide +kernel
  have e3 : step 7 (row 2) = row 3 := by decide +kernel
  have e4 : step 6 (row 3) = row 4 := by decide +kernel
  have e5 : step 5 (row 4) = row 5 := by decide +kernel
  have e6 : step 4 (row 5) = row 6 := by decide +kernel
  have e7 : step 3 (row 6) = row 7 := by decide +kernel
  have e8 : step 2 (row 7) = row 8 := by decide +kernel
  have e9 : step 1 (row 8) = row 9 := by decide +kernel
  have result : parts.foldr step base = row 9 := by
    change step 1 (step 2 (step 3 (step 4 (step 5 (step 6 (step 7 (step 8 (step 9 base)))))))) = _
    rw [hbase,e1,e2,e3,e4,e5,e6,e7,e8,e9]
  rw [show Finset.Icc 1 9 = parts.toFinset by decide, List.prod_toFinset _ (by decide : parts.Nodup)]
  change coeff 107 ((parts.map fun k => signedFactor k (a k)).prod) = _
  rw [← hcorrect parts 107 (by decide), result]
  decide +kernel

/-- Any signing flat at degree 107 must revise at least one earlier entry. -/
theorem must_revise (a : ℕ → ℕ → ℤ)
    (hs : ∀ k j, a k j = 1 ∨ a k j = -1) (hz : ∀ k, a k 0 = 1)
    (hf : |coeff 107 (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k))| ≤ 1) :
    ∃ k ∈ Finset.Icc 1 9, ∃ j, k*j < 107 ∧ a k j ≠ seed k j := by
  by_contra! same
  have bound := necessary_drift (by decide : 0 < 107) a hs hz hf
  have he : coeff 107 (∏ k ∈ Finset.Icc 1 9,
      signedFactor k fun j => if k*j = 107 then 0 else a k j) =
      coeff 107 (∏ k ∈ Finset.Icc 1 9, signedFactor k (old k)) := by
    apply product_prefix _ _ 107 le_rfl
    intro k hk i hi
    simp only [signedFactor, coeff_mk, old]
    by_cases h : k ∣ i
    · simp only [if_pos h, Nat.mul_div_cancel' h]
      by_cases e : i = 107
      · simp [e]
      rw [same k hk (i/k) (by rw [Nat.mul_div_cancel' h]; omega)]
    · simp [h]
  rw [he, obstruction, show ((Finset.Icc 1 9).filter (· ∣ 107)).card = 1 by decide] at bound
  norm_num at bound

#print axioms must_revise
end PartitionObstruction
