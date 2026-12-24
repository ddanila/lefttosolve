import RadicalGap
import FirstCost

/-! Clear moving denominators to get one-sided near-integer powers of
one fixed real number. No Diophantine approximation theorem is imported. -/
namespace FixedPower263
open Radical263 ReducedSeries263 Seed263

def weight (X : ℕ → ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => weight X s k ^ 2 * (2*X (s+k))

def nearest (b X : ℕ → ℕ) (s k : ℕ) : ℤ :=
  (weight X s k:ℤ)*(2*(b (s+k):ℤ)*X (s+k)-X (s+k+1))

variable {b X : ℕ → ℕ} {n s : ℕ} (p : path b X n)
include p

theorem clear (ns : n ≤ s) (late : 2 ≤ s) (k : ℕ) :
    R X s ^ (2^k) = weight X s k * R X (s+k) := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [pow_succ,pow_mul,ih,mul_pow,equation p (i := s+k) (by omega) (by omega),weight]
    push_cast
    ring_nf

theorem sandwich (ns : n ≤ s) (late : 2 ≤ s) (k : ℕ) :
    let a := R X s ^ (2^k)
    let e := a - nearest b X s k
    a ≤ 72*(A s ^ (2^k))^2*e ∧ (A s ^ (2^k))^2*e ≤ 3*a := by
  have shift : A s ^ (2^k) = A (s+k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,pow_mul,ih,← square]; rfl
  have h := RadicalGap263.error p (i := s+k) (by omega) (by omega)
  have f := (bounds (data p (i := s+k) (by omega) (by omega))).1.trans
    (enclosure p (by omega) (by omega)).1
  have g := topBound p (i := s+k) (by omega) (by omega)
  have e : (nearest b X s k:ℝ) = weight X s k * center b X (s+k) := by
    unfold nearest center
    push_cast
    rfl
  dsimp only
  rw [clear p ns late,shift,e,← mul_sub]
  have u := (ap (s+k)).le
  have w : 0 ≤ (weight X s k:ℝ) := by positivity
  constructor
  · have z : R X (s+k) ≤ 72*A (s+k)^2*(R X (s+k)-center b X (s+k)) := by
      linarith [mul_le_mul_of_nonneg_left h.1 u]
    linarith [mul_le_mul_of_nonneg_left z w]
  · have z : A (s+k)^2*(R X (s+k)-center b X (s+k)) ≤ 3*R X (s+k) := by
      linarith [mul_le_mul_of_nonneg_left h.2 u]
    linarith [mul_le_mul_of_nonneg_left z w]

theorem normGap (ns : n ≤ s) (late : 5 ≤ s) :
    1 < R X s ∧ R X s ^ 3 < A s ^ 4 := by
  have d := data p ns (by omega)
  have x : 1 ≤ (X s:ℝ) := by exact_mod_cast (show 1 ≤ X s by exact_mod_cast d.xp)
  have low := (bounds d).1.trans (enclosure p ns (by omega)).1
  have a := ap s
  constructor
  · nlinarith [d.big]
  have cap : X s ≤ 2^s := by
    clear late x d low a
    induction s,ns using Nat.le_induction with
    | base => exact (p 0).2.1
    | succ i ni ih =>
      have t := ((p i).2.2.2 i ni (by omega)).2.2
      rw [pow_succ]
      omega
  have e : 5+3*s < 2^s := by
    clear * - late
    induction s,late using Nat.le_induction with
    | base => decide
    | succ s l ih => rw [pow_succ]; omega
  have huge : (3*(X s:ℝ))^3 < A s := by
    have l := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) e
    rw [pow_add,mul_comm 3 s,pow_mul] at l
    have h := Nat.pow_le_pow_left cap 3
    unfold A
    exact_mod_cast (show (3*X s)^3 < (2:ℕ)^2^s by rw [mul_pow]; omega)
  have rp : 0 < R X s := lt_of_lt_of_le (by positivity) low
  calc
    _ ≤ (3*A s*X s)^3 := pow_le_pow_left₀ rp.le (topBound p ns (by omega)) 3
    _ = A s^3*(3*(X s:ℝ))^3 := by ring
    _ < A s^3*A s := mul_lt_mul_of_pos_left huge (by positivity)
    _ = _ := by ring

#print axioms clear

theorem witness (ns : n ≤ s) (late : 5 ≤ s) (k : ℕ) :
    let a := R X s ^ (2^k)
    let e := a - nearest b X s k
    0 < e ∧ e ≤ 3*(R X s / A s^2)^(2^k) := by
  obtain ⟨l,r⟩ := sandwich p ns (by omega) k
  have t := (normGap p ns late).1
  have u := ap s
  dsimp only
  constructor
  · have rp : 0 < R X s := by linarith
    exact pos_of_mul_pos_right (lt_of_lt_of_le (pow_pos rp _) l) (by positivity)
  rw [div_pow, ← mul_div_assoc,le_div_iff₀ (by positivity),← pow_mul,
    mul_comm 2 (2^k),pow_mul,mul_comm]
  exact r

theorem defect (ns : n ≤ s) (late : 2 ≤ s) (k : ℕ) :
    nearest b X s (k+1) = nearest b X s k ^ 2 +
      (weight X s k:ℤ)^2*(2*(X (s+k):ℤ)*X (s+k+2)-(X (s+k+1):ℤ)^2) := by
  have e := identity (data p (i := s+k) (by omega) (by omega))
  unfold center at e
  have c : 2*(X (s+k):ℤ)*(2*(b (s+k+1):ℤ)*X (s+k+1)-X (s+k+2)) =
      (2*(b (s+k):ℤ)*X (s+k)-X (s+k+1))^2 +
      (2*(X (s+k):ℤ)*X (s+k+2)-(X (s+k+1):ℤ)^2) := by exact_mod_cast e
  unfold nearest
  rw [weight,← Nat.add_assoc]
  push_cast
  linear_combination (weight X s k:ℤ)^2*c

theorem positive (ns : n ≤ s) (late : 2 ≤ s) (k : ℕ) :
    nearest b X s k ^ 2 < nearest b X s (k+1) := by
  rw [defect p ns late,lt_add_iff_pos_right]
  have h := data p (i := s+k) (by omega) (by omega)
  have f := (gap h (data p (by omega) (by omega))).1
  have w : 0 < weight X s k := by
    clear f h
    induction k with
    | zero => simp [weight]
    | succ k ih =>
      rw [weight]
      have t : 0 < X (s+k) := ((p (s+k+1)).1.2 (s+k) (by omega) (by omega)).1
      positivity
  apply mul_pos (by positivity)
  exact_mod_cast (show 0 < 2*(X (s+k):ℝ)*X (s+k+2)-(X (s+k+1):ℝ)^2 by
    linarith [sq_pos_of_pos h.xp])

omit p in
theorem necessary (c : ℕ → ℕ) (hc : ∀ i, 0 < c i)
    (lim : Filter.Tendsto (fun i => A i / c i) Filter.atTop (nhds 1))
    (rat : ¬ Irrational (∑' i, (1:ℝ) / c i)) :
    ∃ Y : ℕ → ℕ, ∃ N : ℕ, ∀ i ≥ N, 1 < R Y i ∧ R Y i ^ 3 < A i ^ 4 ∧
      ∀ k : ℕ, 0 < R Y i ^ (2^k) - nearest c Y i k ∧
        R Y i ^ (2^k) - nearest c Y i k ≤ 3*(R Y i / A i^2)^(2^k) := by
  obtain ⟨Y,h⟩ := Frontier263.necessary c hc lim rat
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨Y,N+5,fun i hi => ?_⟩
  have d : path c Y i := fun j => (hN i (by omega) j).1
  exact ⟨(normGap d le_rfl (by omega)).1,(normGap d le_rfl (by omega)).2,
    fun k => witness d le_rfl (by omega) k⟩

#print axioms witness
#print axioms defect
#print axioms positive
#print axioms necessary
#print axioms sandwich
#print axioms normGap
end FixedPower263
