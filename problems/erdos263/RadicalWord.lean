import RadicalGap

/-! Bounds that can be evaluated from a finite prefix, allowing every
possible future within the ratio band. -/
namespace RadicalWord263
open Radical263 RadicalGap263 ReducedSeries263 Seed263 Filter Topology

variable {b X : ℕ → ℕ} {n i : ℕ} (p : path b X n)
include p

lemma improve (ni : n ≤ i) (late : 3 ≤ i) (k : ℕ) :
    7*A i*X i - 4*R X i ≤ (8/(2:ℝ)^k)*X i := by
  induction k generalizing i with
  | zero =>
    have h := data p ni (by omega)
    have u := (enclosure p ni (by omega)).1
    unfold center at u
    rw [pow_zero]
    linarith [mul_le_mul_of_nonneg_right h.band.1 h.xp.le,h.slow.2,h.xp]
  | succ k ih =>
    have h := data p ni (by omega)
    have t := ih (i := i+1) (by omega) (by omega)
    rw [square] at t
    have x := h.xp
    have a := h.big
    have m := (bounds h).1.trans (enclosure p ni (by omega)).1
    have j := mul_le_mul_of_nonneg_right a x.le
    have l := mul_le_mul_of_nonneg_left h.slow.1
      (show 0 ≤ 7*A i^2*X i by positivity)
    have d := mul_le_mul_of_nonneg_left t (show 0 ≤ 8*(X i:ℝ) by positivity)
    have f := mul_le_mul_of_nonneg_left h.slow.2
      (show 0 ≤ (8/(2:ℝ)^k)*X i by positivity)
    rw [pow_succ (2:ℝ) k,← div_div]
    apply le_of_mul_le_mul_left _ (show 0 < 7*A i*X i + 4*R X i by linarith)
    have u := mul_le_mul_of_nonneg_left
      (show 18*(X i:ℝ) ≤ 7*A i*X i + 4*R X i by linarith)
      (show 0 ≤ 8/(2:ℝ)^k by positivity)
    have v := mul_le_mul_of_nonneg_right u x.le
    linarith [equation p ni (by omega)]

theorem band (ni : n ≤ i) (late : 3 ≤ i) :
    7*A i*X i ≤ 4*R X i ∧ 4*R X i ≤ 9*A i*X i := by
  have v := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  have w := ((tendsto_const_nhds (x := (8:ℝ))).div_atTop v).mul_const (X i:ℝ)
  rw [zero_mul] at w
  have h := data p ni (by omega)
  have u := (enclosure p ni (by omega)).2
  unfold center at u
  constructor
  · linarith [ge_of_tendsto w (Eventually.of_forall (improve p ni late))]
  linarith [mul_le_mul_of_nonneg_right h.band.2 h.xp.le]

theorem product (ni : n ≤ i) (late : 3 ≤ i) (k : ℕ) :
    (R X i/(2*A i))^(2^k) = (word X i k:ℝ) * (R X (i+k)/(2*A (i+k))) := by
  induction k generalizing i with
  | zero => simp [word]
  | succ k ih =>
    rw [pow_succ',pow_mul,div_pow,equation p ni (by omega),mul_pow,← square]
    have e : 2*(X i:ℝ)*R X (i+1)/(2^2*A (i+1)) =
        X i*(R X (i+1)/(2*A (i+1))) := by ring
    rw [e,mul_pow,ih (i := i+1) (by omega) (by omega),word,Nat.cast_mul,Nat.cast_pow,
      show i+1+k = i+(k+1) by omega]
    ring

theorem interval (ni : n ≤ i) (late : 3 ≤ i) (k : ℕ) :
    7*(word X i k:ℝ)*X (i+k) ≤ 8*(R X i/(2*A i))^(2^k) ∧
    8*(R X i/(2*A i))^(2^k) ≤ 9*(word X i k:ℝ)*X (i+k) := by
  rw [product p ni late]
  have h := band p (i := i+k) (by omega) (by omega)
  have w : 0 ≤ (word X i k:ℝ) := by positivity
  have a := ap (i+k)
  constructor
  · field_simp
    linarith [mul_le_mul_of_nonneg_left h.1 w]
  field_simp
  linarith [mul_le_mul_of_nonneg_left h.2 w]

theorem noPower (ni : n ≤ i) (late : 3 ≤ i) {k : ℕ}
    (deep : 144*A i^2 < (2:ℝ)^k) (m : ℕ) :
    (word X i k:ℝ) * (X (i+k):ℝ)/2 ≠ (m/(2*A i))^(2^k) := by
  rw [← power]
  intro eq
  have a := ap i
  have c := pos X i k
  have r := (pow_left_inj₀ (by positivity) (by positivity) (by positivity)).mp eq
  field_simp at r
  exact excludes p ni late deep m r

#print axioms band
#print axioms product
#print axioms interval
#print axioms noPower
end RadicalWord263
