import OMAStatements.S_mo_382503

open Finset PowerSeries Matrix
open OMA.S_mo_382503
noncomputable section

private theorem rescale_zero_weight (G : PowerSeries ℂ) :
    rescale 0 G = C (coeff 0 G) := by
  ext n
  cases n <;> simp [coeff_C]

private theorem content_zero_weight (G : PowerSeries ℂ) (h : coeff 0 G = 0)
    (k : ℕ) (ks : List ℕ) (hk : 0 < k) : content G 0 (k :: ks) = 0 := by
  rw [content, Finset.prod_eq_zero (i := 0)]
  · simp
  · simpa using hk
  · simpa [rescale_zero_weight] using h

private theorem numerator_coefficient (g d : ℕ) (q : ℂ) :
    (numerator g q).coeff d = if g = 0 ∧ d = 2 then q ^ 2 else 0 := by
  by_cases hg : g = 0 <;> by_cases hd : d = 2 <;>
    simp [numerator, hg, hd, -map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]

private theorem numerator_differentiable (g : ℕ) (q : ℂ) :
    Differentiable ℂ (fun z : ℂ => (numerator g q).eval z) := by
  exact Polynomial.differentiable (numerator g q)

private theorem rows_nonempty {n : ℕ} (p : Nat.Partition n) (hn : n ≠ 0) :
    rows p ≠ [] := by
  intro h
  have hp : p.parts = 0 := by
    have hsort := congrArg (fun l : List ℕ => (l : Multiset ℕ)) h
    simpa [rows] using hsort
  exact hn (by simpa [hp] using p.parts_sum.symm)

private theorem partition_content_zero (G : PowerSeries ℂ) (h : coeff 0 G = 0)
    {n : ℕ} (hn : n ≠ 0) (p : Nat.Partition n) : content G 0 (rows p) = 0 := by
  cases hrows : rows p with
  | nil => exact False.elim (rows_nonempty p hn hrows)
  | cons k ks =>
    apply content_zero_weight G h k ks
    have hm : k ∈ rows p := by simp [hrows]
    have hpart : k ∈ p.parts := by simpa [rows] using hm
    exact p.parts_pos hpart

private theorem model_positive_zero (G : PowerSeries ℂ) (h : coeff 0 G = 0)
    {d : ℕ} (hd : d ≠ 0) (x y : List (Laurent ℂ)) : model G d d x y = 0 := by
  simp [model, partition_content_zero G h hd, embed]

private theorem counter_first : expSlices (K := ℂ) counterInput 1 1 [1] [1] = 0 := by
  simp [expSlices, convolutionPower, mulSlice, counterInput, Finset.sum_range_succ]

private theorem counter_second : expSlices (K := ℂ) counterInput 2 2 [1] [1] =
    parameter := by
  simp [expSlices, convolutionPower, mulSlice, counterInput, Finset.sum_range_succ, embed]
