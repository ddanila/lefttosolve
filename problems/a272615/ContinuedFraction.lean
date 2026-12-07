import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic

namespace A272615Reduction

private theorem approximationError (τ μ ε M : ℝ) (p q m n : ℤ)
    (hq : 0 ≤ (q : ℝ)) (hm : |(m : ℝ)| ≤ M)
    (near : |(m : ℝ) * τ - n - μ| ≤ ε) :
    |(q : ℝ) * μ - ((m * p - n * q : ℤ) : ℝ)| ≤
      q * ε + M * |(q : ℝ) * τ - p| := by
  have identity :
      (q : ℝ) * μ - ((m * p - n * q : ℤ) : ℝ) =
        (m : ℝ) * ((q : ℝ) * τ - p) - (q : ℝ) * ((m : ℝ) * τ - n - μ) := by
    push_cast
    ring
  rw [identity]
  calc
    |(m : ℝ) * ((q : ℝ) * τ - p) - (q : ℝ) * ((m : ℝ) * τ - n - μ)| ≤
        |(m : ℝ) * ((q : ℝ) * τ - p)| + |(q : ℝ) * ((m : ℝ) * τ - n - μ)| := by
      exact abs_sub _ _
    _ ≤ q * ε + M * |(q : ℝ) * τ - p| := by
      simp only [abs_mul, abs_of_nonneg hq]
      have h1 := mul_le_mul_of_nonneg_right hm (abs_nonneg ((q : ℝ) * τ - p))
      have h2 := mul_le_mul_of_nonneg_left near hq
      linarith

/-- A certified lower bound on distance to the integers excludes the proposed approximation. -/
theorem inhomogeneous_exclusion (τ μ ε M : ℝ) (p q m n : ℤ)
    (hq : 0 ≤ (q : ℝ)) (hm : |(m : ℝ)| ≤ M)
    (distance : ∀ z : ℤ, q * ε + M * |(q : ℝ) * τ - p| < |(q : ℝ) * μ - z|)
    (near : |(m : ℝ) * τ - n - μ| ≤ ε) : False :=
  (not_lt_of_ge (approximationError τ μ ε M p q m n hq hm near)) (distance (m * p - n * q))

/-- The homogeneous reduction uses the nonzero integer determinant of the approximation. -/
theorem homogeneous_exclusion (τ ε M : ℝ) (p q m n : ℤ)
    (hq : 0 < (q : ℝ)) (coprime : IsCoprime q p)
    (hsmall : m.natAbs < q.natAbs) (hm : |(m : ℝ)| ≤ M)
    (hne : (m : ℝ) * τ - n ≠ 0)
    (budget : q * ε + M * |(q : ℝ) * τ - p| < 1)
    (near : |(m : ℝ) * τ - n| ≤ ε) : False := by
  have determinant : m * p - n * q ≠ 0 := by
    intro hz
    have qdvd : q ∣ m * p := ⟨n, by linarith [sub_eq_zero.mp hz]⟩
    have mzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (coprime.dvd_of_dvd_mul_right qdvd) hsmall
    have hn : n = 0 := by
      have qne : q ≠ 0 := by exact_mod_cast hq.ne'
      rw [mzero, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hz
      exact hz.resolve_right qne
    exact hne (by simp [mzero, hn])
  have lower : (1 : ℝ) ≤ |((m * p - n * q : ℤ) : ℝ)| := by
    have integerLower : 1 ≤ |m * p - n * q| := Int.one_le_abs determinant
    exact_mod_cast integerLower
  have upper := approximationError τ 0 ε M p q m n hq.le hm (by simpa using near)
  simp only [mul_zero, zero_sub, abs_neg] at upper
  linarith

/-- The upper error bound for the logarithm of a unit perturbed by at most one half. -/
theorem log_error {x E : ℝ} (h : |x - 1| ≤ E) (small : E ≤ 1 / 2) :
    |Real.log x| ≤ 2 * E := by
  have hx : |1 - x| ≤ E := by simpa only [abs_sub_comm] using h
  have hx' : |1 - x| < 1 := lt_of_le_of_lt (hx.trans small) (by norm_num)
  have series := Real.abs_log_sub_add_sum_range_le hx' 0
  have id : 1 - (1 - x) = x := by ring
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, id, pow_one] at series
  refine series.trans ((div_le_iff₀ (by linarith)).2 ?_)
  have nonnegE : 0 ≤ E := (abs_nonneg _).trans hx
  have hmul := mul_nonneg nonnegE (show 0 ≤ 1 - 2*|1 - x| by linarith)
  nlinarith

/-- Turn the atanh series bound into an interval for the log of a positive rational input. -/
theorem log_series_error (r : ℝ) (hr : 0 < r) (N : ℕ) :
    let t := (r - 1) / (r + 1)
    |1 / 2 * Real.log r -
      ∑ i ∈ Finset.range N, t ^ (2 * i + 1) / (2 * i + 1)| ≤
      |t| ^ (2 * N + 1) / (1 - t ^ 2) := by
  dsimp only
  let t := (r - 1) / (r + 1)
  have positive : 0 < r + 1 := by linarith
  have ht : |t| < 1 := abs_lt.mpr ⟨
    (lt_div_iff₀ positive).mpr (by linarith),
    (div_lt_iff₀ positive).mpr (by linarith)⟩
  have id : (1 + t) / (1 - t) = r := by
    apply (div_eq_iff (by have := (abs_lt.mp ht).2; linarith)).2
    dsimp [t]
    field_simp
    ring
  simpa only [id] using Real.sum_range_sub_log_div_le ht N

/-- The numerical inversion used after three applications of the logarithmic-form bound. -/
theorem numerical_matveev_bound {x : ℝ} (hx : 1 ≤ x)
    (bound : x ≤ 20 * (10 : ℝ)^45 * (1 + Real.log x)^3) : x < (10 : ℝ)^55 := by
  by_contra h
  let B : ℝ := 10 ^ 55
  have Bpos : 0 < B := by positivity
  have hxB : B ≤ x := le_of_not_gt h
  let y := x / B
  have hy : 1 ≤ y := (le_div_iff₀ Bpos).2 (by simpa using hxB)
  have hypos : 0 < y := lt_of_lt_of_le zero_lt_one hy
  let z := y ^ (1 / 3 : ℝ)
  have hz : 1 ≤ z := Real.one_le_rpow hy (by norm_num)
  have hzpos : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hz3 : z ^ (3 : ℕ) = y := by
    change (y ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = y
    rw [← Real.rpow_mul_natCast hypos.le]
    norm_num
  have hyB : y * B = x := div_mul_cancel₀ x Bpos.ne'
  have logx : Real.log x = Real.log y + Real.log B := by
    rw [← hyB, Real.log_mul hypos.ne' Bpos.ne']
  have logB : Real.log B ≤ 220 := by
    have logTwo := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    have logTen : Real.log 10 ≤ 4 := by
      calc
        Real.log 10 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
        _ = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
        _ ≤ 4 := by linarith
    dsimp [B]
    rw [Real.log_pow]
    norm_num
    linarith
  have logy : Real.log y ≤ 3 * (z - 1) := by
    have estimate := Real.log_le_sub_one_of_pos hzpos
    change Real.log (y ^ (1 / 3 : ℝ)) ≤ z - 1 at estimate
    rw [Real.log_rpow hypos] at estimate
    linarith
  have hlin : 1 + Real.log x ≤ 224 * z := by linarith
  have hnonneg : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx]
  have constant : 20 * (10 : ℝ)^45 * 224^3 < B := by dsimp [B]; norm_num
  have strict : x < x := calc
    x ≤ 20 * (10 : ℝ)^45 * (1 + Real.log x)^3 := bound
    _ ≤ 20 * (10 : ℝ)^45 * (224 * z)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg hlin 3) (by positivity)
    _ = (20 * (10 : ℝ)^45 * 224^3) * z^3 := by ring
    _ < B * z^3 := mul_lt_mul_of_pos_right constant (by positivity)
    _ = x := by rw [hz3, mul_comm, hyB]
  exact (lt_irrefl x) strict

private def logParameter (r : ℚ) : ℚ := (r - 1) / (r + 1)

private def logMidpoint (r : ℚ) (N : ℕ) : ℚ :=
  2 * ∑ i ∈ Finset.range N, logParameter r ^ (2 * i + 1) / (2 * i + 1)

private def logRadius (r : ℚ) (N : ℕ) : ℚ :=
  2 * (|logParameter r| ^ (2 * N + 1) / (1 - logParameter r ^ 2))

/-- The log of a positive rational is enclosed by an explicit rational interval. -/
theorem rational_log_enclosure (r : ℚ) (hr : 0 < r) (N : ℕ) :
    |Real.log (r : ℝ) - (logMidpoint r N : ℝ)| ≤ (logRadius r N : ℝ) := by
  have enclosure := log_series_error (r : ℝ) (by exact_mod_cast hr) N
  dsimp only at enclosure
  unfold logMidpoint logRadius logParameter
  push_cast
  let series : ℝ := ∑ i ∈ Finset.range N, (((r : ℝ) - 1) / ((r : ℝ) + 1)) ^ (2 * i + 1) / (2 * (i : ℝ) + 1)
  have rearrange : Real.log (r : ℝ) - 2 * series =
      2 * (1 / 2 * Real.log (r : ℝ) - series) := by ring
  change |Real.log (r : ℝ) - 2 * series| ≤ _
  rw [rearrange, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  exact mul_le_mul_of_nonneg_left enclosure (by norm_num)

private def pFirst : ℤ := 827232061640599279770525532352662471887029442208382475374
private def qFirst : ℤ := 1311131797094601850712130147270750110060699852627579273903
private def rationalError (p q : ℤ) (N : ℕ) : ℚ :=
  |(q : ℚ) * logMidpoint 2 N - (p : ℚ) * logMidpoint 3 N| +
    (q : ℚ) * logRadius 2 N + (p : ℚ) * logRadius 3 N

private theorem approximation_of_rational_check (p q : ℤ) (N : ℕ) (error : ℚ)
    (hp : (0 : ℝ) ≤ p) (hq : (0 : ℝ) ≤ q)
    (checked : rationalError p q N < error) :
    |(q : ℝ) * (Real.log 2 / Real.log 3) - p| < (error : ℝ) := by
  have h2 := rational_log_enclosure 2 (by norm_num) N
  have h3 := rational_log_enclosure 3 (by norm_num) N
  norm_num only [Rat.cast_ofNat] at h2 h3
  have certificate : (rationalError p q N : ℝ) < (error : ℝ) :=
    (Rat.cast_lt (K := ℝ)).mpr checked
  have logThree : 1 ≤ Real.log 3 := by
    have estimate := Real.le_log_one_add_of_nonneg (x := 2) (by norm_num)
    norm_num at estimate
    exact estimate
  have numerator :
      |(q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3| ≤ (rationalError p q N : ℝ) := by
    let x := (q : ℝ) * (Real.log 2 - logMidpoint 2 N)
    let y := (p : ℝ) * (Real.log 3 - logMidpoint 3 N)
    let z := (q : ℝ) * logMidpoint 2 N - (p : ℝ) * logMidpoint 3 N
    have split : (q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3 = x - y + z := by
      dsimp [x, y, z]
      ring
    rw [split]
    calc
      |x - y + z| ≤ |x - y| + |z| := abs_add_le _ _
      _ ≤ |x| + |y| + |z| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ (rationalError p q N : ℝ) := by
        dsimp [x, y, z, rationalError]
        push_cast
        rw [abs_mul, abs_mul, abs_of_nonneg hq, abs_of_nonneg hp]
        have e2 := mul_le_mul_of_nonneg_left h2 hq
        have e3 := mul_le_mul_of_nonneg_left h3 hp
        linarith
  have threePos : 0 < Real.log 3 := lt_of_lt_of_le zero_lt_one logThree
  have divide : (q : ℝ) * (Real.log 2 / Real.log 3) - p =
      ((q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3) / Real.log 3 := by
    field_simp [threePos.ne']
  rw [divide, abs_div, abs_of_pos threePos]
  exact ((div_le_iff₀ threePos).2 (by
    calc
      |(q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3| ≤ (rationalError p q N : ℝ) := numerator
      _ ≤ (rationalError p q N : ℝ) * Real.log 3 :=
        le_mul_of_one_le_right (abs_nonneg _ |>.trans numerator) logThree)).trans_lt certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem firstRationalCheck : rationalError pFirst qFirst 220 < (1 : ℚ) / 10^57 := by
  decide +kernel

/-- Certified error for the first convergent used in the arithmetic proof. -/
theorem first_approximation :
    |(qFirst : ℝ) * (Real.log 2 / Real.log 3) - pFirst| < (1 : ℝ) / 10^57 := by
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using
    approximation_of_rational_check pFirst qFirst 220 _ (by norm_num [pFirst])
      (by norm_num [qFirst]) firstRationalCheck

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem smallRationalCheck : rationalError 15601 24727 24 < (1 : ℚ) / 50000 := by
  decide +kernel

/-- Certified error for the dominant-term convergent in the second pass. -/
theorem small_approximation :
    |(24727 : ℝ) * (Real.log 2 / Real.log 3) - 15601| < (1 : ℝ) / 50000 := by
  simpa only [Int.cast_ofNat, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    approximation_of_rational_check 15601 24727 24 _ (by norm_num) (by norm_num) smallRationalCheck

private def pSmallCorrection : ℤ := 6189245291
private def qSmallCorrection : ℤ := 9809721694

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem smallCorrectionRationalCheck :
    rationalError pSmallCorrection qSmallCorrection 40 < (1 : ℚ) / 10^10 := by
  decide +kernel

/-- Certified approximation for the second pass with one absorbed correction. -/
theorem small_correction_approximation :
    |(qSmallCorrection : ℝ) * (Real.log 2 / Real.log 3) - pSmallCorrection| <
      (1 : ℝ) / 10^10 := by
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using
    approximation_of_rational_check pSmallCorrection qSmallCorrection 40 _
      (by norm_num [pSmallCorrection]) (by norm_num [qSmallCorrection])
      smallCorrectionRationalCheck

/-- The first continued-fraction pair excludes a small nonzero homogeneous form. -/
theorem first_homogeneous_exclusion (m n : ℤ)
    (hsmall : m.natAbs < qFirst.natAbs) (hm : |(m : ℝ)| ≤ 10^56)
    (hne : (m : ℝ) * (Real.log 2 / Real.log 3) - n ≠ 0)
    (hnear : |(m : ℝ) * (Real.log 2 / Real.log 3) - n| ≤ (1 : ℝ) / 10^63) :
    False := by
  apply homogeneous_exclusion _ _ (10^56) pFirst qFirst m n
    (by norm_num [qFirst]) _ hsmall hm hne _ hnear
  · exact Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)
  · calc
      _ ≤ (qFirst : ℝ) * (1 / 10^63) + 10^56 * (1 / 10^57) := by
        gcongr
        exact first_approximation.le
      _ < 1 := by norm_num [qFirst]

#print axioms inhomogeneous_exclusion
#print axioms homogeneous_exclusion
#print axioms log_error
#print axioms log_series_error
#print axioms numerical_matveev_bound
#print axioms first_approximation
#print axioms small_approximation
#print axioms first_homogeneous_exclusion

/-- Turn the ratio error after absorbing corrections into a bound on the log form. -/
theorem log_form_of_near_ratio (a A : ℕ) {r G cutoff error : ℝ} (hr : 0 < r)
    (hG : cutoff ≤ G) (tiny : 18 * Real.exp (-cutoff) ≤ error) (herror : error ≤ 1)
    (close : |(2 : ℝ)^a / (3 : ℝ)^A / r - 1| ≤ 9 * Real.exp (-G)) :
    |(a : ℝ) * (Real.log 2 / Real.log 3) - A - Real.log r / Real.log 3| ≤ error := by
  have close' : |(2 : ℝ)^a / (3 : ℝ)^A / r - 1| ≤ 9 * Real.exp (-cutoff) := by
    refine close.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    linarith
  have small : 9 * Real.exp (-cutoff) ≤ 1 / 2 := by linarith
  have hlog := log_error close' small
  rw [Real.log_div (by positivity) hr.ne', Real.log_div (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at hlog
  have hthree : 1 ≤ Real.log 3 := by
    have h := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
    norm_num at h ⊢
    linarith
  have hpos : 0 < Real.log 3 := by linarith
  have divide : (a : ℝ) * (Real.log 2 / Real.log 3) - A - Real.log r / Real.log 3 =
      ((a : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 - Real.log r) / Real.log 3 := by
    field_simp [hpos.ne']
  rw [divide, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  refine hlog.trans ?_
  calc
    _ ≤ error := by linarith
    _ ≤ _ := le_mul_of_one_le_right ((by positivity : 0 ≤ 18 * Real.exp (-cutoff)).trans tiny) hthree

private theorem exp_gap_bound (cutoff : ℕ) (error : ℝ)
    (bound : 18 < error * ((27 : ℝ) / 10)^cutoff) :
    18 * Real.exp (-(cutoff : ℝ)) < error := by
  have he : (27 : ℝ) / 10 < Real.exp 1 :=
    (by norm_num : (27 : ℝ) / 10 < 2.7182818283).trans Real.exp_one_gt_d9
  have hpow : ((27 : ℝ) / 10)^cutoff ≤ (Real.exp 1)^cutoff := by gcongr
  have hexp : Real.exp cutoff = (Real.exp 1)^cutoff := by simp [← Real.exp_nat_mul]
  have herror : 0 ≤ error := by
    exact le_of_lt (pos_of_mul_pos_left (lt_trans (by norm_num) bound) (by positivity))
  rw [Real.exp_neg, hexp, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  exact bound.trans_le (mul_le_mul_of_nonneg_left hpow herror)

/-- The first size gap is below 150 when the coarse exponent bound holds. -/
theorem first_gap_lt (a A : ℕ) (G : ℝ) (ha : a < 10^55)
    (hne : (a : ℝ) * (Real.log 2 / Real.log 3) - A ≠ 0)
    (close : |(2 : ℝ)^a / (3 : ℝ)^A - 1| ≤ 9 * Real.exp (-G)) : G < 150 := by
  by_contra! hG
  have tiny : 18 * Real.exp (-150) < (1 : ℝ) / 10^63 := by
    simpa only [Nat.cast_ofNat] using exp_gap_bound 150 (1 / 10^63) (by norm_num)
  have hnear := log_form_of_near_ratio a A (r := 1) (by norm_num) hG tiny.le
    (by norm_num) (by simpa using close)
  simp only [Real.log_one, zero_div, sub_zero] at hnear
  have haReal : (a : ℝ) ≤ 10^56 := by exact_mod_cast ha.le.trans (by decide : (10 : ℕ)^55 ≤ 10^56)
  apply first_homogeneous_exclusion (a : ℤ) (A : ℤ)
  · simpa using ha.trans (by decide : (10 : ℕ)^55 < qFirst.natAbs)
  · simpa [abs_of_nonneg (show 0 ≤ (a : ℝ) by positivity)] using haReal
  · simpa using hne
  · simpa using hnear

/-- The second pass bounds its first size gap by 20. -/
theorem small_gap_lt (a A : ℕ) (G : ℝ) (ha : a < 700)
    (hne : (a : ℝ) * (Real.log 2 / Real.log 3) - A ≠ 0)
    (close : |(2 : ℝ)^a / (3 : ℝ)^A - 1| ≤ 9 * Real.exp (-G)) : G < 20 := by
  by_contra! hG
  have tiny : 18 * Real.exp (-20) < (1 : ℝ) / 10^7 := by
    simpa only [Nat.cast_ofNat] using exp_gap_bound 20 (1 / 10^7) (by norm_num)
  have hnear := log_form_of_near_ratio a A (r := 1) (by norm_num) hG tiny.le
    (by norm_num) (by simpa using close)
  simp only [Real.log_one, zero_div, sub_zero] at hnear
  have haReal : (a : ℝ) ≤ 2000 := by exact_mod_cast ha.le.trans (by decide : 700 ≤ 2000)
  apply homogeneous_exclusion _ (1 / 10^7) 2000 15601 24727 (a : ℤ) (A : ℤ)
    (by norm_num) (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel))
  · simpa using ha.trans (by decide : 700 < 24727)
  · simpa [abs_of_nonneg (show 0 ≤ (a : ℝ) by positivity)] using haReal
  · simpa using hne
  · calc
      _ ≤ (24727 : ℝ) * (1 / 10^7) + 2000 * (1 / 50000) := by
        push_cast
        gcongr
        exact small_approximation.le
      _ < 1 := by norm_num
  · simpa using hnear

/-- Enclose a scaled logarithm between two consecutive integers with clearance. -/
theorem distance_of_adjacent_bounds {x gap : ℝ} (k : ℤ)
    (lower : gap < x - k) (upper : gap < (k : ℝ) + 1 - x) (z : ℤ) :
    gap < |x - z| := by
  by_cases hz : z ≤ k
  · have hcast : (z : ℝ) ≤ k := by exact_mod_cast hz
    exact (show gap < x - z by linarith).trans_le (le_abs_self _)
  · have hcast : (k : ℝ) + 1 ≤ z := by exact_mod_cast (show k + 1 ≤ z by omega)
    exact (show gap < -(x - z) by linarith).trans_le (neg_le_abs _)

/-- The scaled distance budget for the 38-gap test is below one hundred-thousandth. -/
theorem small_correction_budget :
    (qSmallCorrection : ℝ) * (18 * Real.exp (-38)) +
        2000 * |(qSmallCorrection : ℝ) * (Real.log 2 / Real.log 3) - pSmallCorrection| <
      (1 : ℝ) / 100000 := by
  have hexp : 18 * Real.exp (-38) < (1 : ℝ) / (11 * 10^14) := by
    simpa only [Nat.cast_ofNat] using exp_gap_bound 38 (1 / (11 * 10^14)) (by norm_num)
  calc
    _ ≤ (qSmallCorrection : ℝ) * (1 / (11 * 10^14)) + 2000 * (1 / 10^10) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hexp.le (by norm_num [qSmallCorrection]))
        (mul_le_mul_of_nonneg_left small_correction_approximation.le (by norm_num))
    _ < _ := by norm_num [qSmallCorrection]

private def lowerLog (r : ℚ) (N : ℕ) : ℚ := logMidpoint r N - logRadius r N
private def upperLog (r : ℚ) (N : ℕ) : ℚ := logMidpoint r N + logRadius r N

private theorem distance_of_scaled_intervals (x y : ℝ) (hy : 0 < y)
    (loX hiX loY hiY : ℚ)
    (xl : (loX : ℝ) ≤ x) (xh : x ≤ (hiX : ℝ))
    (yl : (loY : ℝ) ≤ y) (yh : y ≤ (hiY : ℝ))
    (k : ℕ) (q : ℤ) (hq : 0 ≤ q) (gap : ℚ) (small : 0 ≤ gap ∧ gap ≤ 1)
    (lower : ((k : ℚ) + gap) * hiY < (q : ℚ) * loX)
    (upper : (q : ℚ) * hiX < ((k : ℚ) + 1 - gap) * loY)
    (z : ℤ) : (gap : ℝ) < |(q : ℝ) * (x / y) - z| := by
  have lower' := (Rat.cast_lt (K := ℝ)).mpr lower
  have upper' := (Rat.cast_lt (K := ℝ)).mpr upper
  push_cast [Rat.cast_ofNat] at lower' upper'
  have hg0 : (0 : ℝ) ≤ gap := by exact_mod_cast small.1
  have hg1 : (gap : ℝ) ≤ 1 := by exact_mod_cast small.2
  have hk : 0 ≤ (k : ℝ) := by positivity
  have hq' : 0 ≤ (q : ℝ) := by exact_mod_cast hq
  apply distance_of_adjacent_bounds (k : ℤ) _ _ z
  · have hleft := mul_le_mul_of_nonneg_left yh (show 0 ≤ (k : ℝ) + gap by linarith)
    have hright := mul_le_mul_of_nonneg_left xl hq'
    have h := (lt_div_iff₀ hy).2 ((hleft.trans_lt lower').trans_le hright)
    push_cast
    rw [← mul_div_assoc]
    linarith
  · have hleft := mul_le_mul_of_nonneg_left xh hq'
    have hright := mul_le_mul_of_nonneg_left yl (show 0 ≤ (k : ℝ) + 1 - gap by linarith)
    have h := (div_lt_iff₀ hy).2 ((hleft.trans_lt upper').trans_le hright)
    push_cast
    rw [← mul_div_assoc]
    linarith

/-- Rational log intervals certify clearance from the two adjacent integers. -/
theorem distance_of_log_intervals (r : ℚ) (hr : 0 < r) (N k : ℕ) (q : ℤ)
    (hq : 0 ≤ q) (gap : ℚ) (small : 0 ≤ gap ∧ gap ≤ 1)
    (lower : ((k : ℚ) + gap) * upperLog 3 N < (q : ℚ) * lowerLog r N)
    (upper : (q : ℚ) * upperLog r N < ((k : ℚ) + 1 - gap) * lowerLog 3 N)
    (z : ℤ) :
    (gap : ℝ) < |(q : ℝ) * (Real.log (r : ℝ) / Real.log 3) - z| := by
  have hrInterval := abs_le.mp (rational_log_enclosure r hr N)
  have h3Interval := abs_le.mp (rational_log_enclosure 3 (by norm_num) N)
  norm_num only [Rat.cast_ofNat] at h3Interval
  apply distance_of_scaled_intervals _ _ (Real.log_pos (by norm_num))
    (lowerLog r N) (upperLog r N) (lowerLog 3 N) (upperLog 3 N)
    _ _ _ _ k q hq gap small lower upper z
  · push_cast [lowerLog]
    linarith [hrInterval.1]
  · push_cast [upperLog]
    linarith [hrInterval.2]
  · push_cast [lowerLog]
    linarith [h3Interval.1]
  · push_cast [upperLog]
    linarith [h3Interval.2]

def leftCorrection (d : ℕ) : ℚ := 2 / (1 - 1 / 2^d)
def rightCorrection (g : ℕ) : ℚ := 2 - 1 / 3^g

private def scaledLogFloor (r : ℚ) (q : ℤ) (N : ℕ) : ℕ :=
  (((q : ℚ) * logMidpoint r N) / logMidpoint 3 N).floor.toNat

private def intervalCertificate (r : ℚ) (q : ℤ) (N : ℕ) (gap : ℚ) : Prop :=
  let k := scaledLogFloor r q N
  0 < r ∧
  ((k : ℚ) + gap) * upperLog 3 N < (q : ℚ) * lowerLog r N ∧
  (q : ℚ) * upperLog r N < ((k : ℚ) + 1 - gap) * lowerLog 3 N

private instance (r : ℚ) (q : ℤ) (N : ℕ) (gap : ℚ) :
    Decidable (intervalCertificate r q N gap) := by
  unfold intervalCertificate
  infer_instance

private theorem distance_of_interval_certificate (r : ℚ) (q : ℤ) (hq : 0 ≤ q)
    (N : ℕ) (gap : ℚ) (small : 0 ≤ gap ∧ gap ≤ 1) (checked : intervalCertificate r q N gap)
    (z : ℤ) :
    (gap : ℝ) < |(q : ℝ) * (Real.log (r : ℝ) / Real.log 3) - z| :=
  distance_of_log_intervals r checked.1 N (scaledLogFloor r q N) q hq gap small
    checked.2.1 checked.2.2 z

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem leftCertificates :
    ∀ i : Fin 28, intervalCertificate (leftCorrection (i.val + 3)) qSmallCorrection 32 (1 / 100000) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rightCertificates :
    ∀ i : Fin 19, intervalCertificate (rightCorrection (i.val + 1)) qSmallCorrection 32 (1 / 100000) := by
  decide +kernel

private theorem exclude_small_correction (r : ℚ)
    (checked : intervalCertificate r qSmallCorrection 32 (1 / 100000))
    (m n : ℤ) (hm : |(m : ℝ)| ≤ 2000)
    (near : |(m : ℝ) * (Real.log 2 / Real.log 3) - n - Real.log (r : ℝ) / Real.log 3| ≤
      18 * Real.exp (-38)) : False := by
  apply inhomogeneous_exclusion _ _ _ _ pSmallCorrection qSmallCorrection m n
    (by norm_num [qSmallCorrection]) hm _ near
  intro z
  refine small_correction_budget.trans ?_
  have h := distance_of_interval_certificate r qSmallCorrection
    (by norm_num [qSmallCorrection]) 32 (1 / 100000) (by norm_num) checked z
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h

/-- All 28 nonhomogeneous left corrections in the cutoff-38 test. -/
theorem exclude_small_left_correction (i : Fin 28) (m n : ℤ) (hm : |(m : ℝ)| ≤ 2000)
    (near : |(m : ℝ) * (Real.log 2 / Real.log 3) - n -
      Real.log (leftCorrection (i.val + 3) : ℝ) / Real.log 3| ≤ 18 * Real.exp (-38)) : False :=
  exclude_small_correction _ (leftCertificates i) m n hm near

/-- All 19 nonhomogeneous right corrections in the cutoff-38 test. -/
theorem exclude_small_right_correction (i : Fin 19) (m n : ℤ) (hm : |(m : ℝ)| ≤ 2000)
    (near : |(m : ℝ) * (Real.log 2 / Real.log 3) - n -
      Real.log (rightCorrection (i.val + 1) : ℝ) / Real.log 3| ≤ 18 * Real.exp (-38)) : False :=
  exclude_small_correction _ (rightCertificates i) m n hm near

private theorem exclude_small_homogeneous_correction (r : ℚ) (m n e f : ℤ)
    (hm : |(m : ℝ)| ≤ 700) (he : |(e : ℝ)| ≤ 4)
    (shift : Real.log (r : ℝ) / Real.log 3 = (e : ℝ) * (Real.log 2 / Real.log 3) + f)
    (hne : (m : ℝ) * (Real.log 2 / Real.log 3) - n - Real.log (r : ℝ) / Real.log 3 ≠ 0)
    (near : |(m : ℝ) * (Real.log 2 / Real.log 3) - n - Real.log (r : ℝ) / Real.log 3| ≤
      18 * Real.exp (-38)) : False := by
  have heq : (m : ℝ) * (Real.log 2 / Real.log 3) - n - Real.log (r : ℝ) / Real.log 3 =
      ((m - e : ℤ) : ℝ) * (Real.log 2 / Real.log 3) - ((n + f : ℤ) : ℝ) := by
    rw [shift]
    push_cast
    ring
  rw [heq] at hne near
  have hshifted : |((m - e : ℤ) : ℝ)| ≤ 2000 := by
    push_cast
    linarith [abs_sub (m : ℝ) (e : ℝ)]
  apply homogeneous_exclusion _ _ _ pSmallCorrection qSmallCorrection (m - e) (n + f)
    (by norm_num [qSmallCorrection])
    (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)) _ hshifted hne _ near
  · have hb : (m - e).natAbs ≤ 2000 := by
      have hi : |m - e| ≤ (2000 : ℤ) := by exact_mod_cast hshifted
      rw [← Int.natCast_natAbs] at hi
      exact_mod_cast hi
    exact hb.trans_lt (by decide)
  · exact small_correction_budget.trans (by norm_num)

private theorem homogeneous_small_shifts :
    Real.log (4 : ℝ) / Real.log 3 = (2 : ℝ) * (Real.log 2 / Real.log 3) ∧
    Real.log ((8 : ℝ) / 3) / Real.log 3 = (3 : ℝ) * (Real.log 2 / Real.log 3) - 1 := by
  have h3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  constructor
  · rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    push_cast
    ring
  · rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2^3 by norm_num, Real.log_pow]
    push_cast
    field_simp [h3]

/-- Exclude all 50 ratios of the second pass with one absorbed correction. -/
theorem exclude_small_one_correction (r : ℚ) (m n : ℤ) (hm : |(m : ℝ)| ≤ 700)
    (ratios : (∃ d : ℕ, 1 ≤ d ∧ d ≤ 30 ∧ r = leftCorrection d) ∨
      (∃ g : ℕ, g ≤ 19 ∧ r = rightCorrection g))
    (hne : (m : ℝ) * (Real.log 2 / Real.log 3) - n - Real.log (r : ℝ) / Real.log 3 ≠ 0)
    (near : |(m : ℝ) * (Real.log 2 / Real.log 3) - n - Real.log (r : ℝ) / Real.log 3| ≤
      18 * Real.exp (-38)) : False := by
  have hm' : |(m : ℝ)| ≤ 2000 := hm.trans (by norm_num)
  rcases ratios with ⟨d, hd, hd', rfl⟩ | ⟨g, hg, rfl⟩
  · by_cases h : d = 1
    · subst d
      have hr : leftCorrection 1 = 4 := by norm_num [leftCorrection]
      rw [hr] at hne near
      apply exclude_small_homogeneous_correction 4 m n 2 0 hm (by norm_num) _ hne near
      simpa using homogeneous_small_shifts.1
    · by_cases h' : d = 2
      · subst d
        have hr : leftCorrection 2 = 8 / 3 := by norm_num [leftCorrection]
        rw [hr] at hne near
        apply exclude_small_homogeneous_correction (8 / 3) m n 3 (-1) hm (by norm_num) _ hne near
        simpa [sub_eq_add_neg] using homogeneous_small_shifts.2
      · let i : Fin 28 := ⟨d - 3, by omega⟩
        have hi : i.val + 3 = d := by dsimp [i]; omega
        exact exclude_small_left_correction i m n hm' (by rwa [hi])
  · by_cases h : g = 0
    · subst g
      have hr : rightCorrection 0 = 1 := by norm_num [rightCorrection]
      rw [hr] at hne near
      exact exclude_small_homogeneous_correction 1 m n 0 0 hm (by norm_num) (by simp) hne near
    · let i : Fin 19 := ⟨g - 1, by omega⟩
      have hi : i.val + 1 = g := by dsimp [i]; omega
      exact exclude_small_right_correction i m n hm' (by rwa [hi])

private def pSmallTwoCorrections : ℤ := 130441933147714940
private def qSmallTwoCorrections : ℤ := 206745572560704147

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem smallTwoCorrectionsRationalCheck :
    rationalError pSmallTwoCorrections qSmallTwoCorrections 72 < (1 : ℚ) / 10^17 := by
  decide +kernel

private theorem small_two_corrections_budget :
    (qSmallTwoCorrections : ℝ) * (18 * Real.exp (-55)) +
        2000 * |(qSmallTwoCorrections : ℝ) * (Real.log 2 / Real.log 3) - pSmallTwoCorrections| <
      (1 : ℝ) / 100000 := by
  have hexp : 18 * Real.exp (-55) < (1 : ℝ) / (28 * 10^21) := by
    simpa only [Nat.cast_ofNat] using exp_gap_bound 55 (1 / (28 * 10^21)) (by norm_num)
  have approx : |(qSmallTwoCorrections : ℝ) * (Real.log 2 / Real.log 3) - pSmallTwoCorrections| <
      (1 : ℝ) / 10^17 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using
      approximation_of_rational_check pSmallTwoCorrections qSmallTwoCorrections 72 _
        (by norm_num [pSmallTwoCorrections]) (by norm_num [qSmallTwoCorrections])
        smallTwoCorrectionsRationalCheck
  calc
    _ ≤ (qSmallTwoCorrections : ℝ) * (1 / (28 * 10^21)) + 2000 * (1 / 10^17) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hexp.le (by norm_num [qSmallTwoCorrections]))
        (mul_le_mul_of_nonneg_left approx.le (by norm_num))
    _ < _ := by norm_num [qSmallTwoCorrections]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rightZeroCertificates :
    ∀ i : Fin 33, intervalCertificate (1 - 1 / 3^(i.val + 3))⁻¹ qSmallTwoCorrections 48 (1 / 100000) := by
  decide +kernel

/-- The nonhomogeneous right-right ratios at cutoff 55 when the first gap is zero. -/
theorem exclude_small_two_right_zero (i : Fin 33) (m n : ℤ) (hm : |(m : ℝ)| ≤ 2000)
    (near : |(m : ℝ) * (Real.log 2 / Real.log 3) - n -
      Real.log ((1 - 1 / 3^(i.val + 3) : ℚ) : ℝ) / Real.log 3| ≤ 18 * Real.exp (-55)) : False := by
  apply inhomogeneous_exclusion _ _ _ _ pSmallTwoCorrections qSmallTwoCorrections m n
    (by norm_num [qSmallTwoCorrections]) hm _ near
  intro z
  refine small_two_corrections_budget.trans ?_
  have h := distance_of_interval_certificate _ qSmallTwoCorrections
    (by norm_num [qSmallTwoCorrections]) 48 (1 / 100000) (by norm_num) (rightZeroCertificates i) (-z)
  rw [Rat.cast_inv, Real.log_inv, neg_div, mul_neg, Int.cast_neg] at h
  have negate (x y : ℝ) : -x - -y = -(x - y) := by ring
  rw [negate, abs_neg] at h
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h

def twoRightCorrections (g h : ℕ) : ℚ := 2 - 1 / 3^g - 1 / 3^h

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem positiveRightCertificates :
    ∀ (h : Fin 35) (g : Fin (h.val + 1)), 2 < h.val + 1 ∨ g.val < h.val →
      intervalCertificate (twoRightCorrections (g.val + 1) (h.val + 1))
        qSmallTwoCorrections 48 (1 / 100000) := by
  intro h
  fin_cases h <;> decide +kernel

/-- All 628 nonhomogeneous right-right ratios at cutoff 55 with positive gaps. -/
theorem exclude_small_two_right_positive (h : Fin 35) (g : Fin (h.val + 1))
    (eligible : 2 < h.val + 1 ∨ g.val < h.val)
    (m n : ℤ) (hm : |(m : ℝ)| ≤ 2000)
    (near : |(m : ℝ) * (Real.log 2 / Real.log 3) - n -
      Real.log (twoRightCorrections (g.val + 1) (h.val + 1) : ℝ) / Real.log 3| ≤
      18 * Real.exp (-55)) : False := by
  apply inhomogeneous_exclusion _ _ _ _ pSmallTwoCorrections qSmallTwoCorrections m n
    (by norm_num [qSmallTwoCorrections]) hm _ near
  intro z
  refine small_two_corrections_budget.trans ?_
  have hdist := distance_of_interval_certificate _ qSmallTwoCorrections
    (by norm_num [qSmallTwoCorrections]) 48 (1 / 100000) (by norm_num)
    (positiveRightCertificates h g eligible) z
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hdist

private theorem log_power_ratio_shift (e f : ℕ) :
    Real.log ((2 : ℝ)^e / (3 : ℝ)^f) / Real.log 3 =
      (e : ℝ) * (Real.log 2 / Real.log 3) - f := by
  have h3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  field_simp [h3]

private theorem exclude_small_power_ratio (r : ℚ) (e f : ℕ) (m n : ℤ)
    (ratio : r = (2 : ℚ)^e / (3 : ℚ)^f) (he : e ≤ 4)
    (hm : |(m : ℝ)| ≤ 700)
    (hne : (m : ℝ) * (Real.log 2 / Real.log 3) - n -
      Real.log (r : ℝ) / Real.log 3 ≠ 0)
    (near : |(m : ℝ) * (Real.log 2 / Real.log 3) - n -
      Real.log (r : ℝ) / Real.log 3| ≤ 18 * Real.exp (-55)) : False := by
  have expOrder : 18 * Real.exp (-55) ≤ 18 * Real.exp (-38) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) (by norm_num)
  refine exclude_small_homogeneous_correction _ m n e (- (f : ℤ)) hm ?_ ?_ hne
    (near.trans expOrder)
  · have he' : (e : ℝ) ≤ 4 := by exact_mod_cast he
    simpa [abs_of_nonneg (show 0 ≤ (e : ℝ) by positivity)] using he'
  · rw [ratio]
    push_cast
    simpa [sub_eq_add_neg] using log_power_ratio_shift e f

/-- All 665 right-right ratios at cutoff 55, including the four homogeneous ratios. -/
theorem exclude_small_two_right (g h : ℕ) (hh : 1 ≤ h) (hh' : h ≤ 35) (hg : g ≤ h)
    (m n : ℤ) (hm : |(m : ℝ)| ≤ 700)
    (hne : (m : ℝ) * (Real.log 2 / Real.log 3) - n -
      Real.log (twoRightCorrections g h : ℝ) / Real.log 3 ≠ 0)
    (near : |(m : ℝ) * (Real.log 2 / Real.log 3) - n -
      Real.log (twoRightCorrections g h : ℝ) / Real.log 3| ≤ 18 * Real.exp (-55)) : False := by
  have hm' : |(m : ℝ)| ≤ 2000 := hm.trans (by norm_num)
  by_cases gZero : g = 0
  · subst g
    by_cases hSmall : h ≤ 2
    · interval_cases h
      · exact exclude_small_power_ratio (twoRightCorrections 0 1) 1 1 m n (by norm_num [twoRightCorrections])
          (by decide) hm hne near
      · exact exclude_small_power_ratio (twoRightCorrections 0 2) 3 2 m n (by norm_num [twoRightCorrections])
          (by decide) hm hne near
    · let i : Fin 33 := ⟨h - 3, by omega⟩
      have hi : i.val + 3 = h := by dsimp [i]; omega
      exact exclude_small_two_right_zero i m n hm' (by
        rw [hi]
        simpa only [twoRightCorrections, pow_zero, div_one, show (2 : ℚ) - 1 = 1 by norm_num]
          using near)
  · by_cases exceptional : h ≤ 2 ∧ g = h
    · obtain ⟨hle, rfl⟩ := exceptional
      interval_cases g
      · exact exclude_small_power_ratio (twoRightCorrections 1 1) 2 1 m n (by norm_num [twoRightCorrections])
          (by decide) hm hne near
      · exact exclude_small_power_ratio (twoRightCorrections 2 2) 4 2 m n (by norm_num [twoRightCorrections])
          (by decide) hm hne near
    · let hi : Fin 35 := ⟨h - 1, by omega⟩
      have hval : hi.val + 1 = h := by dsimp [hi]; omega
      let gi : Fin (hi.val + 1) := ⟨g - 1, by omega⟩
      have gval : gi.val + 1 = g := by dsimp [gi]; omega
      exact exclude_small_two_right_positive hi gi (by omega) m n hm' (by rwa [gval, hval])

def mixedCorrections (d g : ℕ) : ℚ := (2 - 1 / 3^g) / (1 - 1 / 2^d)

private def mixedTerms (d : ℕ) : ℕ := if d = 1 then 56 else 48

private def mixedExceptional (d g : ℕ) : Prop :=
  (d = 1 ∧ g = 0) ∨ (d = 2 ∧ g = 0) ∨ (d = 4 ∧ g = 1)

private instance (d g : ℕ) : Decidable (mixedExceptional d g) := by
  unfold mixedExceptional
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem mixedCertificates :
    ∀ (d : Fin 55) (g : Fin 36), ¬ mixedExceptional (d.val + 1) g.val →
      intervalCertificate (mixedCorrections (d.val + 1) g.val) qSmallTwoCorrections
        (mixedTerms (d.val + 1)) (1 / 100000) := by
  intro d
  fin_cases d <;> decide +kernel

/-- All 1977 nonhomogeneous mixed ratios at cutoff 55. -/
theorem exclude_small_mixed_nonhomogeneous (d : Fin 55) (g : Fin 36)
    (eligible : ¬ mixedExceptional (d.val + 1) g.val) (m n : ℤ)
    (hm : |(m : ℝ)| ≤ 2000)
    (near : |(m : ℝ) * (Real.log 2 / Real.log 3) - n -
      Real.log (mixedCorrections (d.val + 1) g.val : ℝ) / Real.log 3| ≤
      18 * Real.exp (-55)) : False := by
  apply inhomogeneous_exclusion _ _ _ _ pSmallTwoCorrections qSmallTwoCorrections m n
    (by norm_num [qSmallTwoCorrections]) hm _ near
  intro z
  refine small_two_corrections_budget.trans ?_
  have hdist := distance_of_interval_certificate _ qSmallTwoCorrections
    (by norm_num [qSmallTwoCorrections]) _ (1 / 100000) (by norm_num)
    (mixedCertificates d g eligible) z
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hdist

/-- All 1980 mixed ratios at cutoff 55, including the three homogeneous ratios. -/
theorem exclude_small_mixed (d g : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 55) (hg : g ≤ 35)
    (m n : ℤ) (hm : |(m : ℝ)| ≤ 700)
    (hne : (m : ℝ) * (Real.log 2 / Real.log 3) - n -
      Real.log (mixedCorrections d g : ℝ) / Real.log 3 ≠ 0)
    (near : |(m : ℝ) * (Real.log 2 / Real.log 3) - n -
      Real.log (mixedCorrections d g : ℝ) / Real.log 3| ≤ 18 * Real.exp (-55)) : False := by
  by_cases exceptional : mixedExceptional d g
  · rcases exceptional with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact exclude_small_power_ratio (mixedCorrections 1 0) 1 0 m n
        (by norm_num [mixedCorrections]) (by decide) hm hne near
    · exact exclude_small_power_ratio (mixedCorrections 2 0) 2 1 m n
        (by norm_num [mixedCorrections]) (by decide) hm hne near
    · exact exclude_small_power_ratio (mixedCorrections 4 1) 4 2 m n
        (by norm_num [mixedCorrections]) (by decide) hm hne near
  · let di : Fin 55 := ⟨d - 1, by omega⟩
    let gi : Fin 36 := ⟨g, by omega⟩
    have dval : di.val + 1 = d := by dsimp [di]; omega
    exact exclude_small_mixed_nonhomogeneous di gi (by simpa [dval, gi] using exceptional)
      m n (hm.trans (by norm_num)) (by simpa [dval, gi] using near)

/-- The final numerical inequality gives an exponent below 92. -/
theorem exponent_lt_92 (a : ℕ)
    (bound : (a : ℝ) * Real.log 2 < 55 + 6 * Real.log 3 + Real.log 4) : a < 92 := by
  have two := (abs_le.mp (rational_log_enclosure 2 (by norm_num) 12)).1
  have three := (abs_le.mp (rational_log_enclosure 3 (by norm_num) 12)).2
  norm_num only [Rat.cast_ofNat] at two three
  have ht : (69 : ℝ) / 100 < (lowerLog 2 12 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr (by decide +kernel : (69 : ℚ) / 100 < lowerLog 2 12)
  have hh : (upperLog 3 12 : ℝ) < 11 / 10 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr (by decide +kernel : upperLog 3 12 < (11 : ℚ) / 10)
  push_cast [lowerLog] at ht
  push_cast [upperLog] at hh
  have h2 : (69 : ℝ) / 100 < Real.log 2 := by linarith
  have h3 : Real.log 3 < 11 / 10 := by linarith
  rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow] at bound
  push_cast at bound
  by_contra! h
  have h' : (92 : ℝ) ≤ a := by exact_mod_cast h
  have hc := mul_le_mul_of_nonneg_right h' (show 0 ≤ Real.log 2 by linarith)
  linarith

private def pCoarseCorrection : ℤ :=
  705716637013246539842406920323224797314351160860532025872904618233378248279514536
private def qCoarseCorrection : ℤ :=
  1118534405801039684041818121141808740375729038521935342132638344774687965249179413

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem coarseCorrectionRationalCheck :
    rationalError pCoarseCorrection qCoarseCorrection 300 < (1 : ℚ) / 10^81 := by
  decide +kernel

/-- The scaled distance budget for the cutoff-230 first-pass test. -/
theorem coarse_correction_budget :
    (qCoarseCorrection : ℝ) * (18 * Real.exp (-230)) +
        10^56 * |(qCoarseCorrection : ℝ) * (Real.log 2 / Real.log 3) - pCoarseCorrection| <
      (1 : ℝ) / 10000 := by
  have hexp : 18 * Real.exp (-230) < (1 : ℝ) / 10^97 := by
    simpa only [Nat.cast_ofNat] using exp_gap_bound 230 (1 / 10^97) (by norm_num)
  have approx : |(qCoarseCorrection : ℝ) * (Real.log 2 / Real.log 3) - pCoarseCorrection| <
      (1 : ℝ) / 10^81 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using
      approximation_of_rational_check pCoarseCorrection qCoarseCorrection 300 _
        (by norm_num [pCoarseCorrection]) (by norm_num [qCoarseCorrection])
        coarseCorrectionRationalCheck
  calc
    _ ≤ (qCoarseCorrection : ℝ) * (1 / 10^97) + 10^56 * (1 / 10^81) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hexp.le (by norm_num [qCoarseCorrection]))
        (mul_le_mul_of_nonneg_left approx.le (by norm_num))
    _ < _ := by norm_num [qCoarseCorrection]

private def centeredCertificate (r : ℚ) : Prop :=
  let lo := lowerLog 2 160 + lowerLog (r / 2) 44
  let hi := upperLog 2 160 + upperLog (r / 2) 44
  let mid := logMidpoint 2 160 + logMidpoint (r / 2) 44
  let k := (((qCoarseCorrection : ℚ) * mid) / logMidpoint 3 160).floor.toNat
  0 < r ∧
  ((k : ℚ) + 1 / 10000) * upperLog 3 160 < (qCoarseCorrection : ℚ) * lo ∧
  (qCoarseCorrection : ℚ) * hi < ((k : ℚ) + 1 - 1 / 10000) * lowerLog 3 160

private instance (r : ℚ) : Decidable (centeredCertificate r) := by
  unfold centeredCertificate
  infer_instance

private theorem coarse_distance_of_certificate (r : ℚ) (checked : centeredCertificate r)
    (z : ℤ) : (1 : ℝ) / 10000 <
      |(qCoarseCorrection : ℝ) * (Real.log (r : ℝ) / Real.log 3) - z| := by
  have hr := checked.1
  have h2 := abs_le.mp (rational_log_enclosure 2 (by norm_num) 160)
  have h3 := abs_le.mp (rational_log_enclosure 3 (by norm_num) 160)
  have hc := abs_le.mp (rational_log_enclosure (r / 2) (by positivity) 44)
  norm_num only [Rat.cast_ofNat] at h2 h3 hc
  have sumLog : Real.log (r : ℝ) = Real.log 2 + Real.log ((r / 2 : ℚ) : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by exact_mod_cast (show 0 < r / 2 by positivity).ne')]
    congr 1
    push_cast
    ring
  simp only [Rat.cast_div, Rat.cast_ofNat] at hc sumLog
  have h := distance_of_scaled_intervals (Real.log (r : ℝ)) (Real.log 3)
    (Real.log_pos (by norm_num))
    (lowerLog 2 160 + lowerLog (r / 2) 44) (upperLog 2 160 + upperLog (r / 2) 44)
    (lowerLog 3 160) (upperLog 3 160)
    ?_ ?_ ?_ ?_ _ qCoarseCorrection (by norm_num [qCoarseCorrection])
    (1 / 10000) (by norm_num) checked.2.1 checked.2.2 z
  · simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
  · rw [sumLog]
    push_cast [lowerLog]
    linarith [h2.1, hc.1]
  · rw [sumLog]
    push_cast [upperLog]
    linarith [h2.2, hc.2]
  · push_cast [lowerLog]
    linarith [h3.1]
  · push_cast [upperLog]
    linarith [h3.2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem coarseLeftCertificates :
    ∀ (i : Fin 22) (j : Fin 10), centeredCertificate (leftCorrection (10 * i.val + j.val + 3)) := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem coarseRightCertificates :
    ∀ (i : Fin 14) (j : Fin 10), centeredCertificate (rightCorrection (10 * i.val + j.val + 1)) := by
  intro i
  fin_cases i <;> decide +kernel

private theorem exclude_coarse_certified (r : ℚ) (checked : centeredCertificate r)
    (m n : ℤ) (hm : |(m : ℝ)| ≤ 10^56)
    (near : |(m : ℝ) * (Real.log 2 / Real.log 3) - n - Real.log (r : ℝ) / Real.log 3| ≤
      18 * Real.exp (-230)) : False := by
  apply inhomogeneous_exclusion _ _ _ _ pCoarseCorrection qCoarseCorrection m n
    (by norm_num [qCoarseCorrection]) hm _ near
  exact fun z => coarse_correction_budget.trans (coarse_distance_of_certificate r checked z)

private theorem exclude_coarse_power (r : ℚ) (m n e f : ℤ)
    (hm : |(m : ℝ)| ≤ 10^55) (he : |(e : ℝ)| ≤ 3)
    (shift : Real.log (r : ℝ) / Real.log 3 = (e : ℝ) * (Real.log 2 / Real.log 3) + f)
    (hne : (m : ℝ) * (Real.log 2 / Real.log 3) - n - Real.log (r : ℝ) / Real.log 3 ≠ 0)
    (near : |(m : ℝ) * (Real.log 2 / Real.log 3) - n - Real.log (r : ℝ) / Real.log 3| ≤
      18 * Real.exp (-230)) : False := by
  have heq : (m : ℝ) * (Real.log 2 / Real.log 3) - n - Real.log (r : ℝ) / Real.log 3 =
      ((m - e : ℤ) : ℝ) * (Real.log 2 / Real.log 3) - ((n + f : ℤ) : ℝ) := by
    rw [shift]
    push_cast
    ring
  rw [heq] at hne near
  have hshifted : |((m - e : ℤ) : ℝ)| ≤ 10^56 := by
    push_cast
    linarith [abs_sub (m : ℝ) (e : ℝ)]
  apply homogeneous_exclusion _ _ _ pCoarseCorrection qCoarseCorrection (m - e) (n + f)
    (by norm_num [qCoarseCorrection])
    (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)) _ hshifted hne _ near
  · have hi : |m - e| ≤ (10 : ℤ)^56 := by exact_mod_cast hshifted
    rw [← Int.natCast_natAbs] at hi
    have hn : (m - e).natAbs ≤ 10^56 := by exact_mod_cast hi
    exact hn.trans_lt (by decide +kernel)
  · exact coarse_correction_budget.trans (by norm_num)

/-- Exclude all 361 ratios of the first pass with one absorbed correction. -/
theorem exclude_coarse_one_correction (r : ℚ) (m n : ℤ) (hm : |(m : ℝ)| ≤ 10^55)
    (ratios : (∃ d : ℕ, 1 ≤ d ∧ d ≤ 220 ∧ r = leftCorrection d) ∨
      (∃ g : ℕ, g ≤ 140 ∧ r = rightCorrection g))
    (hne : (m : ℝ) * (Real.log 2 / Real.log 3) - n - Real.log (r : ℝ) / Real.log 3 ≠ 0)
    (near : |(m : ℝ) * (Real.log 2 / Real.log 3) - n - Real.log (r : ℝ) / Real.log 3| ≤
      18 * Real.exp (-230)) : False := by
  have hm' : |(m : ℝ)| ≤ 10^56 := hm.trans (by norm_num)
  rcases ratios with ⟨d, hd, hd', rfl⟩ | ⟨g, hg, rfl⟩
  · by_cases h : d = 1
    · subst d
      have hr : leftCorrection 1 = 4 := by norm_num [leftCorrection]
      rw [hr] at hne near
      apply exclude_coarse_power 4 m n 2 0 hm (by norm_num) _ hne near
      simpa using homogeneous_small_shifts.1
    · by_cases h' : d = 2
      · subst d
        have hr : leftCorrection 2 = 8 / 3 := by norm_num [leftCorrection]
        rw [hr] at hne near
        apply exclude_coarse_power (8 / 3) m n 3 (-1) hm (by norm_num) _ hne near
        simpa [sub_eq_add_neg] using homogeneous_small_shifts.2
      · let i : Fin 22 := ⟨(d - 3) / 10, by omega⟩
        let j : Fin 10 := ⟨(d - 3) % 10, by omega⟩
        have index : 10 * i.val + j.val + 3 = d := by dsimp [i, j]; omega
        have cert := coarseLeftCertificates i j
        rw [index] at cert
        exact exclude_coarse_certified _ cert m n hm' near
  · by_cases h : g = 0
    · subst g
      have hr : rightCorrection 0 = 1 := by norm_num [rightCorrection]
      rw [hr] at hne near
      exact exclude_coarse_power 1 m n 0 0 hm (by norm_num) (by simp) hne near
    · let i : Fin 14 := ⟨(g - 1) / 10, by omega⟩
      let j : Fin 10 := ⟨(g - 1) % 10, by omega⟩
      have index : 10 * i.val + j.val + 1 = g := by dsimp [i, j]; omega
      have cert := coarseRightCertificates i j
      rw [index] at cert
      exact exclude_coarse_certified _ cert m n hm' near

#print axioms first_gap_lt
#print axioms small_gap_lt
#print axioms small_correction_budget
#print axioms distance_of_adjacent_bounds
#print axioms exclude_small_left_correction
#print axioms exclude_small_right_correction
#print axioms exclude_small_one_correction
#print axioms exclude_small_two_right_zero
#print axioms exclude_small_two_right_positive
#print axioms exclude_small_two_right

#print axioms exclude_small_mixed
#print axioms exponent_lt_92
#print axioms log_form_of_near_ratio
#print axioms exclude_coarse_one_correction

end A272615Reduction
