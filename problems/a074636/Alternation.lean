import Mathlib

namespace Alternation

def step (k x : ℤ) := x - k.fdiv x

private theorem floor_bounds (k x : ℤ) (hx : 0 < x) :
    (x - step k x)*x ≤ k ∧ k < (x - step k x + 1)*x := by
  simp only [step, sub_sub_cancel, Int.fdiv_eq_ediv_of_nonneg k hx.le]
  exact ⟨(Int.le_ediv_iff_mul_le hx).mp le_rfl,
    (Int.ediv_lt_iff_lt_mul hx).mp (by omega)⟩

private theorem neg_bounds (k x : ℤ) (hx : x < 0) :
    (x - step k x + 1)*x < k ∧ k ≤ (x - step k x)*x := by
  have h := floor_bounds (-k) (-x) (by omega)
  simp only [step, sub_sub_cancel, Int.neg_fdiv_neg] at *
  constructor <;> linarith

def Flip (x y : ℤ) := (0 < x ∧ y < 0) ∨ (x < 0 ∧ 0 < y)

/-- One sign change suffices. No assumption on the sign of z. -/
theorem growth {k x y z : ℤ} (hy : y = step k x) (hz : z = step (k+1) y)
    (flip : Flip x y) : 2 * |x+y| ≤ |y+z| ∧ (0 < x → 1 ≤ |y+z|) := by
  rcases flip with ⟨hx, h⟩ | ⟨hx, h⟩
  · have a := floor_bounds k x hx
    have b := neg_bounds (k+1) y h
    rw [← hy] at a
    rw [← hz] at b
    by_cases c : 0 ≤ x+y
    · have strong : 2*(x+y) < y+z := by
        by_contra! hn
        nlinarith [mul_nonneg hx.le c, mul_nonpos_of_nonpos_of_nonneg h.le
          (sub_nonneg.mpr hn)]
      rw [abs_of_nonneg c, abs_of_pos (by omega : 0 < y+z)]
      omega
    · have low : y+z ≤ 2*(x+y) := by
        by_contra! hn
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hx.le (show x+y+1 ≤ 0 by omega),
          mul_nonpos_of_nonpos_of_nonneg h.le (show 0 ≤ y+z-1-2*(x+y) by omega)]
      rw [abs_of_neg (by omega : x+y < 0), abs_of_neg (by omega : y+z < 0)]
      omega
  · have a := neg_bounds k x hx
    have b := floor_bounds (k+1) y h
    rw [← hy] at a
    rw [← hz] at b
    refine ⟨?_, by omega⟩
    rcases lt_trichotomy (x+y) 0 with c | c | c
    · have low : y+z ≤ 2*(x+y) := by
        by_contra! hn
        nlinarith [mul_nonneg_of_nonpos_of_nonpos hx.le (show x+y+1 ≤ 0 by omega),
          mul_nonneg h.le (show 0 ≤ y+z-1-2*(x+y) by omega)]
      rw [abs_of_neg c, abs_of_neg (by omega : y+z < 0)]
      omega
    · simp [c, abs_nonneg]
    · have high : 2*(x+y) ≤ y+z := by
        by_contra! hn
        nlinarith [mul_nonneg (show 0 ≤ -x-1 by omega) (show 0 ≤ x+y-1 by omega),
          mul_nonneg h.le (show 0 ≤ 2*(x+y)-1-(y+z) by omega)]
      rw [abs_of_pos c, abs_of_pos (by omega : 0 < y+z)]
      omega

theorem radius {k x y : ℤ} (hy : y = step k x) (flip : Flip x y) :
    x^2 ≤ k := by
  rcases flip with ⟨hx,h⟩ | ⟨hx,h⟩
  · have a := floor_bounds k x hx
    rw [← hy] at a
    nlinarith
  · have a := neg_bounds k x hx
    rw [← hy] at a
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hx.le (show 1-y ≤ 0 by omega)]

def Orbit (k : ℕ) (x : ℕ → ℤ) : Prop :=
  ∀ i : ℕ, x (i+1) = step (k+i) (x i)

private theorem consecutive {k : ℕ} {x : ℕ → ℤ} (orbit : Orbit k x) (i : ℕ)
    (h : Flip (x i) (x (i+1))) :
    2 * |x i + x (i+1)| ≤ |x (i+1) + x (i+2)| ∧
    (0 < x i → 1 ≤ |x (i+1) + x (i+2)|) := by
  exact growth (orbit i) (by simpa [add_assoc] using orbit (i+1)) h

/-- After two flips, even an initial tie has disappeared. -/
theorem amplify {k : ℕ} {x : ℕ → ℤ} (orbit : Orbit k x) (j : ℕ)
    (h : ∀ i ≤ j+1, Flip (x i) (x (i+1))) :
    (2:ℤ)^j ≤ |x (j+2) + x (j+3)| := by
  induction j with
  | zero =>
    have u := consecutive orbit 0 (h 0 (by omega))
    have v := consecutive orbit 1 (h 1 (by omega))
    have hx := h 0 (by omega)
    unfold Flip at hx
    norm_num at u v hx ⊢
    omega
  | succ j ih =>
    have a := ih (fun i hi => h i (by omega))
    have b := (consecutive orbit (j+2) (h (j+2) (by omega))).1
    rw [pow_succ]
    rw [mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left a (by decide : (0:ℤ) ≤ 2)) b

theorem limit {k : ℕ} {x : ℕ → ℤ} (orbit : Orbit k x) (j : ℕ)
    (h : ∀ i ≤ j+3, Flip (x i) (x (i+1))) : 4^j ≤ k+j+3 := by
  have a := amplify orbit j (fun i hi => h i (by omega))
  have b := radius (orbit (j+2)) (h (j+2) (by omega))
  have c := radius (orbit (j+3)) (h (j+3) (by omega))
  have f := h (j+2) (by omega)
  have bd : |x (j+2) + x (j+3)| ≤ |x (j+2)| ∨
            |x (j+2) + x (j+3)| ≤ |x (j+3)| := by
    change Flip (x (j+2)) (x (j+3)) at f
    unfold Flip at f
    simp only [abs_eq_max_neg]
    omega
  have goal : ((2:ℤ)^j)^2 ≤ (k:ℤ)+j+3 := by
    push_cast at b c
    rcases bd with d | d
    · have e := pow_le_pow_left₀ (by positivity) (a.trans d) 2
      rw [sq_abs] at e
      omega
    · have e := pow_le_pow_left₀ (by positivity) (a.trans d) 2
      rw [sq_abs] at e
      omega
  rw [← pow_mul, mul_comm, pow_mul] at goal
  exact_mod_cast goal

theorem break_run {k : ℕ} {x : ℕ → ℤ} (hk : 0 < k) (orbit : Orbit k x) :
    ∃ i ≤ Nat.log 4 k + 5, ¬ Flip (x i) (x (i+1)) := by
  by_contra! h
  have bound := limit orbit (Nat.log 4 k + 2) h
  rw [pow_succ] at bound
  have low := Nat.lt_pow_succ_log_self (by decide : 1 < 4) k
  have short := Nat.log_lt_self 4 hk.ne'
  omega

private theorem same_sign {k x y : ℤ} (hk : 0 < k) (hy : y = step k x)
    (hx : x ≠ 0) (hn : y ≠ 0) (h : ¬ Flip x y) :
    k < x^2 ∧ |y| ≤ |x| ∧ (|x| ≤ k → |y| < |x|) := by
  unfold Flip at h
  rcases lt_or_gt_of_ne hx with neg | pos
  · have neg' : y < 0 := by omega
    have a := neg_bounds k x neg
    rw [← hy] at a
    have rise : x < y := by
      by_contra! hle
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) neg.le]
    rw [abs_of_neg neg, abs_of_neg neg']
    exact ⟨by nlinarith, by omega, by omega⟩
  · have pos' : 0 < y := by omega
    have a := floor_bounds k x pos
    rw [← hy] at a
    rw [abs_of_pos pos, abs_of_pos pos']
    have dec : y ≤ x := by
      by_contra! hlt
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (show x-y+1 ≤ 0 by omega) pos.le]
    exact ⟨by nlinarith, dec, fun hle => by
      by_contra! hge
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hge) pos.le]⟩

/-- A nonzero orbit cannot remain on one side of zero. -/
theorem crossing {k : ℕ} {x : ℕ → ℤ} (hk : 0 < k) (orbit : Orbit k x)
    (survives : ∀ i, x i ≠ 0) : ∃ i, Flip (x i) (x (i+1)) := by
  classical
  by_contra! h
  have fall (i : ℕ) := same_sign (by omega : 0 < (k:ℤ)+i)
    (orbit i) (survives i) (survives (i+1)) (h i)
  have mono : Antitone (fun i => |x i|) := antitone_nat_of_succ_le fun i => (fall i).2.1
  have ex : ∃ m : ℕ, ∃ i, (x i).natAbs = m := ⟨_, 0, rfl⟩
  obtain ⟨i, hi⟩ := Nat.find_spec ex
  let j := i + Nat.find ex
  have small : |x j| ≤ |x i| := mono (by unfold j; omega)
  have least := Nat.find_min' ex (show ∃ r, (x r).natAbs = (x (j+1)).natAbs from ⟨_, rfl⟩)
  have ai : |x i| = (Nat.find ex : ℤ) := by rw [← hi, Int.natCast_natAbs]
  have aj : (Nat.find ex : ℤ) ≤ |x (j+1)| := by rw [← Int.natCast_natAbs]; exact_mod_cast least
  have strict := (fall j).2.2 (by unfold j at *; omega)
  omega

/-- Every surviving tail enters both regions. A return to the outer
region takes at most log base 4 of the start time plus five steps. -/
theorem excursions {k : ℕ} {x : ℕ → ℤ} (hk : 0 < k) (orbit : Orbit k x)
    (survives : ∀ i, x i ≠ 0) :
    (∃ i, x i ^ 2 ≤ (k:ℤ)+i) ∧ (∃ i ≤ Nat.log 4 k + 5, (k:ℤ)+i < x i ^ 2) := by
  obtain ⟨i, flip⟩ := crossing hk orbit survives
  obtain ⟨j, hj, same⟩ := break_run hk orbit
  exact ⟨⟨i, radius (orbit i) flip⟩, j, hj,
    (same_sign (by omega : 0 < (k:ℤ)+j) (orbit j) (survives j) (survives (j+1)) same).1⟩

private theorem cost {k y z : ℤ} (hy : y ≠ 0) (hz : z = step k y) :
    k ≤ |y| * (|y| + |z| + 1) := by
  rcases lt_or_gt_of_ne hy with neg | pos
  · have a := neg_bounds k y neg
    rw [← hz] at a
    rw [abs_of_neg neg]
    nlinarith [le_abs_self z]
  · have a := floor_bounds k y pos
    rw [← hz] at a
    rw [abs_of_pos pos]
    nlinarith [neg_le_abs z]

private theorem jump {k x y z : ℤ} (hk : 576 ≤ k) (hx : x ≠ 0) (hy : y ≠ 0)
    (a : y = step k x) (b : z = step (k+1) y) (same : ¬ Flip x y)
    (small : 2*x^2 ≤ 3*k) : 3*(k+2) < 2*z^2 := by
  have above := (same_sign (by omega) a hx hy same).1
  have big : 24 ≤ |x| := by
    by_contra! h
    nlinarith [sq_abs x, abs_nonneg x]
  have drop : 8*|y| ≤ 3*|x| := by
    unfold Flip at same
    by_contra! bad
    rcases lt_or_gt_of_ne hx with neg | pos
    · have h := neg_bounds k x neg
      rw [← a] at h
      rw [abs_of_neg neg] at big
      rw [abs_of_neg neg, abs_of_neg (by omega : y < 0)] at bad
      nlinarith
    · have h := floor_bounds k x pos
      rw [← a] at h
      rw [abs_of_pos pos] at big
      rw [abs_of_pos pos, abs_of_pos (by omega : 0 < y)] at bad
      nlinarith
  by_contra! h
  have cap : 4*|z| ≤ 5*|x| := by
    by_contra! bad
    nlinarith [sq_abs x, sq_abs z, abs_nonneg z]
  have upper := mul_le_mul drop
    (show 24*(|y|+|z|+1) ≤ 40*|x| by omega)
    (by have := abs_nonneg y; have := abs_nonneg z; omega) (by omega)
  nlinarith only [upper, sq_abs x, small, cost hy b]

theorem large_excursion {k : ℕ} {x : ℕ → ℤ} (hk : 576 ≤ k) (orbit : Orbit k x)
    (survives : ∀ i ≤ Nat.log 4 k + 6, x i ≠ 0) :
    ∃ i ≤ Nat.log 4 k + 7, 3*((k:ℤ)+i) < 2*x i ^ 2 := by
  obtain ⟨j,hj,same⟩ := break_run (by omega : 0 < k) orbit
  by_cases small : 2*x j ^ 2 ≤ 3*((k:ℤ)+j)
  · refine ⟨j+2, by omega, ?_⟩
    push_cast
    rw [← add_assoc]
    exact jump (by omega) (survives j (by omega)) (survives (j+1) (by omega)) (orbit j)
      (by simpa [add_assoc] using orbit (j+1)) same small
  exact ⟨j, by omega, by omega⟩

/-- On a flip, the floor error costs at most one unit of outgoing magnitude. -/
private theorem flip_cost {t x y : ℤ} (hy : y = step t x) (h : Flip x y) :
    |x| * (|x| + |y| - 1) ≤ t := by
  rcases h with ⟨hx, h⟩ | ⟨hx, h⟩
  · have a := floor_bounds t x hx
    rw [← hy] at a
    rw [abs_of_pos hx, abs_of_neg h]
    nlinarith
  · have a := neg_bounds t x hx
    rw [← hy] at a
    rw [abs_of_neg hx, abs_of_pos h]
    nlinarith

/-- Leaving the outer band from inside requires a visit to the inner band. -/
theorem launch {t x y : ℤ} (ht : 576 ≤ t) (hy : y = step t x)
    (inside : 2*x^2 ≤ 3*t) (outside : 3*(t+1) < 2*y^2) : 3*x^2 ≤ t := by
  by_contra! h
  have large : 28 ≤ |y| := by
    nlinarith [sq_abs y, abs_nonneg y]
  by_cases flip : Flip x y
  · have cost := flip_cost hy flip
    have low : |y|-1 < 2*|x| := by
      by_contra! bad
      nlinarith [sq_abs x, mul_le_mul_of_nonneg_left bad (abs_nonneg x)]
    have prod := mul_le_mul_of_nonneg_right low.le (show 0 ≤ |y|-1 by omega)
    nlinarith only [prod, cost, sq_abs x, sq_abs y, h, large, outside,
      mul_nonneg (show 0 ≤ |y|-28 by omega) (abs_nonneg y)]
  · have dec := (same_sign (by omega) hy (by rintro rfl; norm_num at h; omega)
      (by rintro rfl; norm_num at outside; omega) flip).2.1
    nlinarith [sq_abs x, sq_abs y, abs_nonneg y]

/-- Starting in the outer band, one reaches the inner band in logarithmic time.
This includes a zero, should the iteration terminate in the window. -/
theorem inner_visit {k : ℕ} {x : ℕ → ℤ} (hk : 576 ≤ k) (orbit : Orbit k x)
    (start : 2*x 0^2 ≤ 3*(k:ℤ)) :
    ∃ i ≤ Nat.log 4 k + 6, 3*x i^2 ≤ (k:ℤ)+i := by
  by_contra! h
  have survives (i : ℕ) (hi : i ≤ Nat.log 4 k + 6) : x i ≠ 0 := by
    have hh := h i hi
    intro he
    rw [he] at hh
    nlinarith
  obtain ⟨i, hi, outside⟩ := large_excursion hk orbit survives
  apply outside.not_ge
  clear outside
  induction i with
  | zero => simpa using start
  | succ i ih =>
    by_contra! bad
    push_cast at bad
    rw [← add_assoc] at bad
    exact (h i (by omega)).not_ge (launch (by omega) (orbit i) (ih (by omega)) bad)

theorem envelope_step {t x : ℤ} (ht : 0 < t) (hx : x ≠ 0) (hy : step t x ≠ 0) :
    |step t x| ≤ max t |x| := by
  by_cases flip : Flip x (step t x)
  · apply le_max_of_le_left
    have pos : 1 ≤ |x| := by have := abs_pos.mpr hx; omega
    have cost := flip_cost rfl flip
    nlinarith [abs_nonneg (step t x)]
  · exact le_max_of_le_right (same_sign ht rfl hx hy flip).2.1

/-- Until the trajectory returns to the band, its magnitude drops by
at least one per step provided the initial magnitude is at most k. -/
theorem descent {k : ℕ} {x : ℕ → ℤ} (hk : 0 < k) (orbit : Orbit k x)
    (start : |x 0| ≤ k) (j : ℕ)
    (large : ∀ i ≤ j, (k:ℤ)+i < x i ^ 2) : |x j| + j ≤ k := by
  induction j with
  | zero => simpa
  | succ j ih =>
    have prev := ih (fun i hi => large i (by omega))
    have nz (i : ℕ) (hi : i ≤ j+1) : x i ≠ 0 := by
      have := large i hi
      rintro he
      rw [he] at this
      nlinarith
    have no : ¬ Flip (x j) (x (j+1)) :=
      fun h => (large j (by omega)).not_ge (radius (orbit j) h)
    have := (same_sign (by omega : 0 < (k:ℤ)+j) (orbit j)
      (nz _ (by omega)) (nz _ (by omega)) no).2.2 (by omega)
    omega

end Alternation
