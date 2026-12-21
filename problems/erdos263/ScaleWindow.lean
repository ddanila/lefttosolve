import PrefixTrap

/-! Discrete spacing of the possible normalizations versus growth of relative gaps. -/
namespace ScaleWindow263
open Filter Finset Joint263 DenominatorLift263 PrefixScale263

theorem spacing {d h j v y : ℕ} (vp : 0 < v) (jp : 0 < j) (dh : d ∣ h)
    (dj : d ∣ j) (jd : j ∣ d^2) (same : h*v = j*y) (lt : v < y) :
    1 ≤ (d:ℝ)*((y:ℝ)/v-1) := by
  have hj : j < h := Nat.lt_of_mul_lt_mul_right (by rw [same]; exact Nat.mul_lt_mul_of_pos_left lt jp)
  have dp : 0 < d := Nat.pos_of_dvd_of_pos dj jp
  have size := Nat.le_of_dvd (Nat.sub_pos_of_lt hj) (Nat.dvd_sub dh dj)
  have jle := Nat.le_of_dvd (pow_pos dp 2) jd
  have diff : j+d ≤ h := by omega
  have mul := Nat.mul_le_mul_right v diff
  rw [add_mul,same] at mul
  have ineq : j*v ≤ j*(d*y-d*v) := by
    have r := Nat.mul_le_mul_left d mul
    rw [Nat.mul_sub]
    apply Nat.le_sub_of_add_le
    nlinarith [Nat.mul_le_mul_right v jle]
  have z : v ≤ d*y-d*v := Nat.le_of_mul_le_mul_left ineq jp
  have t : v+d*v ≤ d*y := by omega
  have t' : (v:ℝ)+d*v ≤ d*y := by exact_mod_cast t
  have pos : (0:ℝ)<v := by exact_mod_cast vp
  field_simp
  linarith

theorem collapse {u g v y b c : ℕ → ℕ} {m n d h j : ℕ}
    (mn : m ≤ n) (vp : ∀ i, 0 < v i) (start : v m ≤ y m)
    (a : ∀ i, m ≤ i → i < n → Step (u i) (u (i+1)) (g i) (v i) (v (i+1)) (b i))
    (e : ∀ i, m ≤ i → i < n → Step (u i) (u (i+1)) (g i) (y i) (y (i+1)) (c i))
    (jp : 0 < j) (dh : d ∣ h) (dj : d ∣ j) (jd : j ∣ d^2)
    (same : h*v m = j*y m) (length : 2*d ≤ 2^(n-m))
    (loss : (∑ i ∈ Ico m n, LiftGap263.loss u g v i) ≤ 1) (band : y n < 2*v n) :
    v m = y m := by
  by_contra bad
  have low := spacing (vp m) jp dh dj jd same (start.lt_of_ne bad)
  have hi := LiftGap263.separation mn vp start a e
  have pos : 0 ≤ (y m:ℝ)/v m-1 := sub_nonneg.mpr
    ((one_le_div (by exact_mod_cast vp m : (0:ℝ)<v m)).mpr (by exact_mod_cast start))
  have top : (y n:ℝ)/v n < 2 := (div_lt_iff₀
    (by exact_mod_cast vp n : (0:ℝ)<v n)).mpr (by exact_mod_cast band)
  have l : 2*(d:ℝ) ≤ (2:ℝ)^(n-m) := by exact_mod_cast length
  have t : (d:ℝ) ≤ (2:ℝ)^(n-m)*(1-(∑ i ∈ Ico m n, LiftGap263.loss u g v i)/2) := by
    nlinarith [mul_le_mul_of_nonneg_left loss (show (0:ℝ) ≤ 2^(n-m) by positivity)]
  have := low.trans ((mul_le_mul_of_nonneg_right t pos).trans hi)
  linarith

#print axioms spacing
#print axioms collapse
end ScaleWindow263
