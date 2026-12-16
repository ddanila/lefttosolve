import Mathlib

namespace SeventhGap

def approx (r a : ℤ) := 128*r^4 + 448*a*r^3 + 560*a^2*r^2 + 280*a^3*r + 35*a^4
def factor (r a : ℤ) := 896*r^3 + 2912*a*r^2 + 3216*a^2*r + 1225*a^3

lemma identity (r a : ℤ) :
    approx r a ^ 2 = 16384*r*(r+a)^7 + a^5 * factor r a := by
  unfold approx factor
  ring

lemma estimates {r a : ℤ} (hr : 6250000 ≤ r) (ha : 4*|a|^5 ≤ r) :
    125*r^4 ≤ approx r a ∧ 880*r^3 ≤ factor r a ∧ factor r a ≤ 912*r^3 := by
  have pos : 0 < r := by omega
  have tiny : 256 * |a| ≤ r := by
    by_cases h : |a| ≤ 4
    · omega
    have pow : (4 : ℤ)^4 ≤ |a|^4 := by gcongr; omega
    nlinarith [mul_le_mul_of_nonneg_right pow (abs_nonneg a)]
  have := le_abs_self a
  have := neg_le_abs a
  have l : -r ≤ 256*a := by omega
  have u : 256*a ≤ r := by omega
  have sq : 1024*a^2 ≤ r^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr l)]
  have c1 : -(r^3) ≤ 65536*a^3 := by
    nlinarith [mul_le_mul_of_nonneg_right l (sq_nonneg a), mul_le_mul_of_nonneg_left sq pos.le]
  have c2 : 65536*a^3 ≤ r^3 := by
    nlinarith [mul_le_mul_of_nonneg_right u (sq_nonneg a), mul_le_mul_of_nonneg_left sq pos.le]
  unfold approx factor
  have h1 := mul_le_mul_of_nonneg_right l (sq_nonneg r)
  have h2 := mul_le_mul_of_nonneg_right u (sq_nonneg r)
  have h3 := mul_le_mul_of_nonneg_left sq pos.le
  have h4 : 0 ≤ a^2*r := by positivity
  refine ⟨?_,?_,?_⟩
  · have hh : 125*r^3 ≤ 128*r^3 + 448*a*r^2 + 560*a^2*r + 280*a^3 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hh pos.le, show 0 ≤ a^4 by positivity]
  · linarith
  · linarith

lemma spacing {u v : ℤ} (hu : 1 ≤ u) (hv : 0 ≤ v) (hne : u ≠ v) :
    2*u - 1 ≤ |u^2-v^2| := by
  rcases lt_or_gt_of_ne hne with h|h
  · have hh : (u+1)^2 ≤ v^2 := by gcongr; omega
    linarith [neg_le_abs (u^2-v^2)]
  · have hh : v^2 ≤ (u-1)^2 := by gcongr; omega
    linarith [le_abs_self (u^2-v^2)]

/-- This covers both signs of the gap and both sides of the square. -/
theorem quantitative {n a y : ℤ} (hn : 2500 ≤ n) (ha : 4*|a|^5 ≤ n^2) (nz : a ≠ 0) :
    880*n^4 ≤ 16384*|(n^2+a)^7-y^2| := by
  let r := n^2
  have hr : 6250000 ≤ r := by unfold r; nlinarith
  obtain ⟨hb,hl,hh⟩ := estimates hr ha
  have rp : 0 < r := by omega
  have cube : 1 ≤ r^3 := by exact one_le_pow₀ (by omega)
  have fourth : 10 ≤ r^4 := by nlinarith [mul_le_mul_of_nonneg_right cube rp.le]
  have pos : 0 < factor r a := by omega
  have low : 880*r^3 ≤ |a^5 * factor r a| := by
    rw [abs_mul, abs_pow, abs_of_pos pos]
    have h : 1 ≤ |a| := by have := abs_pos.mpr nz; omega
    exact hl.trans (le_mul_of_one_le_left pos.le (one_le_pow₀ h))
  have high : |a^5 * factor r a| ≤ 228*r^4 := by
    rw [abs_mul, abs_pow, abs_of_pos pos]
    nlinarith [mul_le_mul_of_nonneg_right ha pos.le, mul_le_mul_of_nonneg_left hh rp.le]
  by_contra! h
  let v := 128*n*|y|
  have vh : 0 ≤ v := by
    unfold v
    have : 0 ≤ n := by omega
    positivity
  have vv : v^2 = 16384*r*y^2 := by
    unfold v r
    rw [mul_pow, sq_abs]
    ring
  have err : |16384*r*((r+a)^7-y^2)| < 880*r^3 := by
    rw [abs_mul,abs_of_pos (show 0 < 16384*r by positivity)]
    have e : 16384*|(r+a)^7-y^2| < 880*r^2 := by
      unfold r
      rw [← pow_mul]
      exact h
    nlinarith only [mul_lt_mul_of_pos_left e rp]
  have id : approx r a ^ 2 - v^2 = a^5 * factor r a + 16384*r*((r+a)^7-y^2) := by
    rw [identity,vv]
    ring
  by_cases same : approx r a = v
  · rw [same,sub_self] at id
    have e := eq_neg_of_add_eq_zero_left id.symm
    rw [e,abs_neg] at low
    exact err.not_ge low
  have hsp := spacing (by omega : 1 ≤ approx r a) vh same
  rw [id] at hsp
  have hle : 880*r^3 ≤ r^4 := by nlinarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ r^3 by omega),cube]
  have := hsp.trans (abs_add_le _ _)
  omega

theorem rational_square {x y n d : ℤ} (hd : 0 < d) (hn : 2500 ≤ n)
    (bound : 16384*929051699593*d^14 ≤ 880*n^4)
    (near : 4*|d^2*x-n^2|^5 ≤ n^2) (ne : d^2*x ≠ n^2) :
    929051699593 ≤ |x^7-y^2| := by
  have g := bound.trans (quantitative (y := d^7*y) hn near (sub_ne_zero.mpr ne))
  rw [add_sub_cancel,show (d^2*x)^7 - (d^7*y)^2 = d^14*(x^7-y^2) by ring,
      abs_mul,abs_of_pos (show 0 < d^14 by positivity)] at g
  apply le_of_mul_le_mul_left _ (show 0 < 16384*d^14 by positivity)
  linarith only [g]

theorem exclusion {n a y : ℤ} (hn : 2500 ≤ n) (ha : 4*|a|^5 ≤ n^2) (nz : a ≠ 0) :
    929051699593 ≤ |(n^2+a)^7-y^2| := by
  have big : (2500 : ℤ)^4 ≤ n^4 := by gcongr
  linarith only [big, quantitative (y := y) hn ha nz]

def records : List (ℕ × ℕ) :=
  [(2, 7),
   (3, 71),
   (6, 95),
   (8, 448),
   (10, 1756),
   (14, 2215),
   (18, 3983),
   (20, 6271),
   (28, 15231),
   (30, 26775),
   (39, 26870),
   (55, 57475),
   (59, 102703),
   (88, 221916),
   (239, 257963),
   (255, 9053750),
   (257, 9297464),
   (374, 9321703),
   (387, 27188154),
   (477, 48787589),
   (1136, 62396287),
   (1221, 83146412),
   (9104, 152244535),
   (10959, 44475611670),
   (35962, 74378479183),
   (43783, 179884971502),
   (96569, 929051699593)]

lemma record_max : ∀ p ∈ records, p.2 ≤ 929051699593 := by decide

/-- All 27 record bounds hold on the indicated neighborhood of each rational square. -/
theorem record_gap (p : ℕ × ℕ) (hp : p ∈ records) (x y : ℕ) (hy : y^2 < x^7)
    {n d : ℤ} (hd : 0 < d) (hn : 2500 ≤ n)
    (bound : 16384*929051699593*d^14 ≤ 880*n^4)
    (near : 4*|d^2*x-n^2|^5 ≤ n^2) (ne : d^2*x ≠ n^2) :
    p.2 ≤ x^7-y^2 := by
  have g := rational_square (y := y) hd hn bound near ne
  have pos : (y : ℤ)^2 < (x : ℤ)^7 := by exact_mod_cast hy
  rw [abs_of_pos (sub_pos.mpr pos)] at g
  apply (record_max p hp).trans
  have h : 929051699593 + y^2 ≤ x^7 := by exact_mod_cast (le_sub_iff_add_le.mp g)
  omega

/-- A family halfway between consecutive integer squares, up to rounding. -/
theorem pronic {k y : ℤ} (hk : 15000 ≤ k) :
    929051699593 ≤ |(k*(k+1))^7-y^2| := by
  have hn : 30001 ≤ 2*k+1 := by omega
  have e : 2^2*(k*(k+1))-(2*k+1)^2 = -1 := by ring
  apply rational_square (n := 2*k+1) (d := 2) (by decide) (by omega)
  · have h : (30001 : ℤ)^4 ≤ (2*k+1)^4 := by gcongr
    linarith only [h]
  · rw [e]
    norm_num
    nlinarith
  · omega

#print axioms exclusion
#print axioms record_gap
#print axioms pronic
end SeventhGap
