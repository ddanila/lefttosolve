import Radical

/-! Integer recovery, including a finite-word version. -/
namespace RadicalGap263
open Radical263 ReducedSeries263 Seed263

variable {b X : ℕ → ℕ} {n i : ℕ} (p : path b X n)
include p

theorem error (ni : n ≤ i) (late : 2 ≤ i) :
    (X i:ℝ) ≤ 24*A i*(R X i - center b X i) ∧
    A i*(R X i - center b X i) ≤ 3*X i := by
  have h := data p ni late
  have r := data p (i := i+1) (by omega) (by omega)
  have f := enclosure p (i := i+1) (by omega) (by omega)
  have g := gap h r
  have x := h.xp
  have e := sub_nonneg.mpr (enclosure p ni late).1
  have u := mul_le_mul_of_nonneg_left f.1 (show 0 ≤ 2*(X i:ℝ) by positivity)
  have v := mul_le_mul_of_nonneg_left f.2 (show 0 ≤ 2*(X i:ℝ) by positivity)
  have m := mul_le_mul_of_nonneg_right
    (show R X i + center b X i ≤ 6*A i*X i by
      linarith [topBound p ni late,(bounds h).2]) e
  have l := mul_le_mul_of_nonneg_right
    (show 2*A i*X i ≤ R X i + center b X i by linarith [(bounds h).1]) e
  constructor
  · apply le_of_mul_le_mul_left _ x
    linarith [equation p ni late,identity h,g.1]
  apply le_of_mul_le_mul_left _ x
  linarith [equation p ni late,identity h,g.2,sq_nonneg (X (i+1):ℝ)]

lemma small (ni : n ≤ i) (late : 3 ≤ i) : 16*(X i:ℝ) < A i := by
  have cap : X i ≤ 2^i := by
    clear late
    induction i,ni using Nat.le_induction with
    | base => exact (p 0).2.1
    | succ i ni ih =>
      have z := ((p i).2.2.2 i ni (by omega)).2.2
      rw [pow_succ]
      omega
  have huge : 16*2^i < (2:ℕ)^2^i := by
    clear ni cap
    rw [show 16 = (2:ℕ)^4 by decide,← pow_add]
    apply Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ))
    induction i,late using Nat.le_induction with
    | base => decide
    | succ i li ih => rw [pow_succ]; omega
  unfold A
  exact_mod_cast (Nat.mul_le_mul_left 16 cap).trans_lt huge

lemma short (ni : n ≤ i) (late : 3 ≤ i) :
    center b X i < R X i ∧ R X i < center b X i + 1 := by
  have h := error p ni (by omega)
  have x := (data p ni (by omega)).xp
  constructor
  · apply lt_of_mul_lt_mul_left _ (ap i).le
    linarith
  apply lt_of_mul_lt_mul_left _ (ap i).le
  linarith [small p ni late]

theorem recover (ni : n ≤ i) (late : 3 ≤ i) :
    ⌊R X i⌋ = 2*(b i:ℤ)*X i-X (i+1) := by
  rw [Int.floor_eq_iff]
  push_cast
  exact ⟨(short p ni late).1.le,(short p ni late).2⟩

theorem second (ni : n ≤ i) (late : 3 ≤ i) :
    ⌊R X i ^ 2⌋ = 2*(X i:ℤ)*(2*(b (i+1):ℤ)*X (i+1)-X (i+2)) := by
  have h := data p ni (by omega)
  have f := error p (i := i+1) (by omega) (by omega)
  have x := h.xp
  have y := (data p (i := i+1) (by omega) (by omega)).xp
  have a := (short p (i := i+1) (by omega) (by omega)).1
  have w := mul_le_mul_of_nonneg_left f.2 x.le
  have j := small p ni late
  have z : 6*(X i:ℝ)*X (i+1) < A (i+1) := by
    rw [square]
    nlinarith [h.slow.2]
  rw [Int.floor_eq_iff,equation p ni (by omega)]
  push_cast
  change 2*(X i:ℝ)*center b X (i+1) ≤ _ ∧ _ < 2*(X i:ℝ)*center b X (i+1)+1
  refine ⟨mul_le_mul_of_nonneg_left a.le (by positivity),?_⟩
  apply lt_of_mul_lt_mul_left _ (ap (i+1)).le
  linarith

theorem finite (ni : n ≤ i) (late : 3 ≤ i) {k : ℕ}
    (deep : 144*A i^2 < (2:ℝ)^k) :
    center b X i < cut X i k ∧ cut X i k < center b X i + 1 := by
  have x := (data p ni (by omega)).xp
  have t := truncate p ni (by omega) k
  have e := (error p ni (by omega)).1
  have a := ap i
  refine ⟨?_,t.1.trans_lt (short p ni late).2⟩
  have l := mul_le_mul_of_nonneg_right deep.le (sub_nonneg.mpr t.1)
  have s := mul_le_mul_of_nonneg_left e (show 0 ≤ 6*A i by positivity)
  by_contra! no
  have q := mul_le_mul_of_nonneg_left no (sq_nonneg (A i))
  have g := mul_pos (sub_pos.mpr deep) (sub_pos.mpr
    (show cut X i k < R X i from no.trans_lt (short p ni late).1))
  linarith

theorem excludes (ni : n ≤ i) (late : 3 ≤ i) {k : ℕ}
    (deep : 144*A i^2 < (2:ℝ)^k) (m : ℕ) :
    cut X i k ≠ (m:ℝ) := by
  have t := finite p ni late deep
  intro eq
  rw [eq] at t
  unfold center at t
  have l : 2*b i*X i < m+X (i+1) := by
    exact_mod_cast (show 2*(b i:ℝ)*X i < m+X (i+1) by linarith [t.1])
  have u : m+X (i+1) < 2*b i*X i+1 := by
    exact_mod_cast (show (m:ℝ)+X (i+1) < 2*(b i:ℝ)*X i+1 by linarith [t.2])
  omega

omit p in
/-- The extra square identity recovers exactly the recurrence. -/
theorem decode (x y z a c : ℤ) (hx : 0 < x) :
    2*x*(2*c*y-z) = (2*a*x-y)^2 + (2*x*z-y^2) ↔
      (a+c)*y = a^2*x+z := by
  constructor
  · intro h
    apply mul_left_cancel₀ (show 4*x ≠ 0 by positivity)
    linarith
  intro h
  linear_combination 4*x*h

#print axioms error
#print axioms recover
#print axioms second
#print axioms finite
#print axioms excludes
#print axioms decode
end RadicalGap263

namespace RadicalGap263

/-- Assuming the next rounding, a two-sided test on
the square with width 2x is equivalent to the integer edge equation. -/
theorem squareTest {x y z a c : ℤ} {r s : ℝ} (hx : 0 < x)
    (link : r^2 = 2*x*s)
    (next : ⌊s⌋ = 2*c*y-z) :
    let q := (2*a*x-y)^2 + (2*x*z-y^2)
    (q ≤ ⌊r^2⌋ ∧ ⌊r^2⌋ < q+2*x) ↔ (a+c)*y = a^2*x+z := by
  let t := 2*x*(2*c*y-z)
  have f := Int.floor_eq_iff.mp next
  have pos : 0 < (x:ℝ) := by exact_mod_cast hx
  have low : t ≤ ⌊r^2⌋ := by
    rw [Int.le_floor,link]
    unfold t
    rw [Int.cast_mul,Int.cast_mul,Int.cast_ofNat]
    exact mul_le_mul_of_nonneg_left f.1 (by positivity)
  have high : ⌊r^2⌋ < t+2*x := by
    rw [Int.floor_lt,link]
    unfold t
    rw [Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_ofNat]
    linarith [mul_lt_mul_of_pos_left f.2 (show 0 < 2*(x:ℝ) by positivity)]
  dsimp only
  constructor
  · intro test
    unfold t at low high
    rcases lt_trichotomy ((a+c)*y) (a^2*x+z) with h|h|h
    · have l := mul_le_mul_of_nonneg_left (show (a+c)*y+1 ≤ a^2*x+z by omega) hx.le
      linarith [test.1]
    · exact h
    have l := mul_le_mul_of_nonneg_left (show a^2*x+z+1 ≤ (a+c)*y by omega) hx.le
    linarith [test.2]
  intro h
  rw [← (decode x y z a c hx).mpr h]
  exact ⟨low,high⟩

#print axioms squareTest
end RadicalGap263
