import ReturnCost

/-! A rational value of the geometric mean must have a large numerator
even after cancellation against an arbitrarily long observation word. -/
namespace WordHeight263
open Filter Topology Radical263 RadicalGap263 ReducedSeries263 Seed263

noncomputable def mean (X : ℕ → ℕ) (i : ℕ) := R X i / (2*A i)

lemma iterate (i k : ℕ) : A (i+k) = A i ^ (2^k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc,square,ih,pow_succ (2:ℕ),pow_mul]

lemma propagate {X : ℕ → ℕ} {a d i k : ℕ} (rep : mean X i * d = a)
    (link : mean X i ^ (2^k) = word X i k * mean X (i+k)) :
    mean X (i+k) * ((word X i k*d^(2^k):ℕ):ℝ) = ((a^(2^k):ℕ):ℝ) := by
  push_cast
  rw [← rep,mul_pow,link]
  ring

variable {b X : ℕ → ℕ} {n i a d : ℕ} (p : path b X n)
include p

lemma basic (ni : n ≤ i) (late : 3 ≤ i) (dp : 0 < d) (rep : mean X i*d = a) :
    A i ≤ 4*(a:ℝ) := by
  have x := (data p ni (by omega)).xp
  have pos := ap i
  have dd : 0 < (d:ℝ) := by exact_mod_cast dp
  have e : R X i*d = 2*A i*a := by
    unfold mean at rep
    rw [div_mul_eq_mul_div,div_eq_iff (by positivity)] at rep
    linarith
  have g := mul_lt_mul_of_pos_right (short p ni late).1 dd
  unfold center at g
  have gap : 2*b i*X i*d < 2*(2^2^i)*a + X (i+1)*d := by
    have r : 2*(b i:ℝ)*X i*d < 2*A i*a + X (i+1)*d := by linarith
    unfold A at r
    exact_mod_cast r
  have one : 2*(b i:ℝ)*X i*d + 1 ≤ 2*A i*a + X (i+1)*d := by
    unfold A
    exact_mod_cast gap
  have l : 1 ≤ (R X i - center b X i)*d := by unfold center; linarith
  have m := mul_le_mul_of_nonneg_left l pos.le
  have u := mul_le_mul_of_nonneg_right (error p ni (by omega)).2 dd.le
  have f := mul_le_mul_of_nonneg_right (RadicalWord263.band p ni late).1 dd.le
  have j : 7*(X i:ℝ)*d ≤ 8*a := by
    apply le_of_mul_le_mul_left _ pos
    linarith
  linarith [show 0 ≤ (a:ℝ) by positivity]

lemma positive (ni : n ≤ i) (late : 3 ≤ i) (k : ℕ) : 0 < word X i k := by
  induction k generalizing i with
  | zero => simp [word]
  | succ k ih =>
    have x : 0 < X i := by exact_mod_cast (data p ni (by omega)).xp
    rw [word]
    exact Nat.mul_pos (pow_pos x _) (ih (by omega) (by omega))

theorem numerator (ni : n ≤ i) (late : 3 ≤ i) (dp : 0 < d) (rep : mean X i*d = a) :
    A i ≤ a := by
  by_contra! less
  have pos := ap i
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ (a:ℝ)/A i) ((div_lt_one pos).mpr less)
  have f := z.comp (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide))
  obtain ⟨k,hk⟩ := (f.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))).exists
  change ((a:ℝ)/A i)^(2^k) < 1/4 at hk
  rw [div_pow,div_lt_div_iff₀ (by positivity) (by norm_num)] at hk
  have r := propagate rep (RadicalWord263.product p ni late k)
  have t := basic p (by omega) (by omega) (Nat.mul_pos (positive p ni late k) (pow_pos dp _)) r
  rw [iterate,Nat.cast_pow] at t
  linarith

theorem cancellation (ni : n ≤ i) (late : 3 ≤ i) (dp : 0 < d) (rep : mean X i*d = a)
    (k : ℕ) {c : ℕ} (left : c ∣ a^(2^k)) (right : c ∣ word X i k*d^(2^k)) :
    c * A i^(2^k) ≤ (a:ℝ)^(2^k) := by
  have r := propagate rep (RadicalWord263.product p ni late k)
  have w := Nat.mul_pos (positive p ni late k) (pow_pos dp (2^k))
  obtain ⟨x,hx⟩ := left
  obtain ⟨y,hy⟩ := right
  rw [hy] at w
  have cp : 0 < (c:ℝ) := by exact_mod_cast Nat.pos_of_mul_pos_right w
  rw [hx,hy,Nat.cast_mul,Nat.cast_mul] at r
  have q : mean X (i+k)*y = x := by
    apply mul_left_cancel₀ cp.ne'
    linarith
  have t := numerator p (by omega) (by omega) (Nat.pos_of_mul_pos_left w) q
  rw [iterate] at t
  have s := mul_le_mul_of_nonneg_left t cp.le
  rw [← Nat.cast_pow, hx, Nat.cast_mul]
  exact s

#print axioms basic
#print axioms numerator
#print axioms cancellation
end WordHeight263
