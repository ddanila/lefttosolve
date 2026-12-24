import FiniteTarget

/-! Modular continuation, fixed seed exclusion and a square gap for predecessors. -/
namespace Locked263
open Modulus263 Triples263 Frontier263 WindowGlue263 FiniteTarget263

/-- Keep the output residue even when intermediate divisors are nonunits. -/
def reaches (X : ℕ → ℕ) (n : ℕ) : ℕ → ℤ → ℤ → Prop
  | 0, x, y => x = y
  | k+1, x, y => ∃ w, edge (X n) (X (n+1)) (X (n+2)) x w ∧
      reaches X (n+1) k w y

theorem terminal (X : ℕ → ℕ) (k n p : ℕ) (x y z : ℤ)
    (h : reaches X n k x y) (c : ((modulus X n k * p : ℕ) : ℤ) ∣ z-x) :
    ∃ t, reaches X n k z t ∧ (p : ℤ) ∣ t-y := by
  induction k generalizing n x z with
  | zero =>
    simp only [reaches] at h ⊢
    exact ⟨z,rfl,by simpa [modulus,h] using c⟩
  | succ k ih =>
    obtain ⟨w,e,r⟩ := h
    rw [modulus,mul_assoc,Nat.cast_mul] at c
    obtain ⟨v,f,d⟩ := liftStep _ _ _ _ x w z e c
    obtain ⟨t,a,b⟩ := ih (n+1) w v r d
    exact ⟨t,⟨v,f,a⟩,b⟩

/-- A forbidden residue at the endpoint rules out every longer test with this key. -/
theorem dead {b X : ℕ → ℕ} {n k : ℕ} (h : window b X n k)
    (miss : ∀ t : ℕ, 7*X (n+k+1) ≤ 8*t → 8*t ≤ 9*X (n+k+1) →
      ¬ X (n+k+1) ∣ b (n+k)^2 * X (n+k) + t)
    (d L j : ℕ) (hj : k < j) : ¬ passes n d L j (key b X n) := by
  rintro ⟨c,Y,_,w,e,_⟩
  have eq := agree w h e (i := n+k) (by omega) (by omega) le_rfl
  simp only [key,Prod.mk.injEq] at eq
  have a := (w.1.2 (n+k) (by omega) (by omega)).2.2.2.2.2
  obtain ⟨_,l,u⟩ := w.2.2.2 (n+k+1) (by omega) (by omega)
  rw [eq.1,eq.2.1,eq.2.2] at a
  rw [eq.2.2] at l u
  exact miss _ l u ⟨_,a.symm.trans (mul_comm _ _)⟩

/-- A small positive offset from a square excludes every predecessor
whose height belongs to the same square class. -/
theorem squareGap {a H δ w x y s : ℕ}
    (h : pair a (H^2+δ) w x y) (large : 2 ≤ δ)
    (small : x^2 + 4*w*x*δ ≤ 4*s*H) (sq : w*x = s^2) : False := by
  obtain ⟨wp,xp,ap,_,yp,e⟩ := h
  have l : x ≤ 2*w*a := by
    have := Nat.mul_le_mul_right a (show 1 ≤ 2*w by omega)
    omega
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le l
  have disc : r^2 + 4*w*y = (2*s*H)^2 + x^2 + 4*w*x*δ := by
    linear_combination (norm := ring) 4*H^2*sq + x*hr - 4*w*e - (2*w*a+r)*hr
  have lt : 4*w*y < 4*w*x*δ := by
    rw [mul_assoc (4*w)]
    exact Nat.mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
  have big : 2*s*H < r := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    omega
  have := Nat.pow_le_pow_left (show 2*s*H+1 ≤ r from big) 2
  nlinarith

open ReducedSeries263

lemma decrease {b X : ℕ → ℕ} {i : ℕ}
    (h : pair (b i) (b (i+1)) (X i) (X (i+1)) (X (i+2))) :
    (b (i+1):ℝ)*X (i+1) ≤ (b i:ℝ)^2*X i := by
  obtain ⟨_,p,big,_,lt,eq⟩ := h
  have aux := Nat.mul_le_mul_right (X (i+1)) (show 2 ≤ b i by omega)
  rw [add_mul] at eq
  exact_mod_cast (show b (i+1)*X (i+1) ≤ b i^2*X i by omega)

/-- Each step at or above the floor at least doubles the relative deficit
measured using the reciprocal of b X / A. -/
theorem amplify {b X : ℕ → ℕ} {i : ℕ} {T e : ℝ} (tp : 0 < T)
    (floor : T ≤ X i)
    (h : pair (b i) (b (i+1)) (X i) (X (i+1)) (X (i+2)))
    (start : (1+e)*b i*X i ≤ A i*T) (ep : 0 ≤ e) :
    (1+2*e)*b (i+1)*X (i+1) ≤ A (i+1)*T := by
  have step := decrease h
  rw [square]
  apply le_of_mul_le_mul_right _ tp
  calc
    _ = (1+2*e)*((b (i+1):ℝ)*X (i+1))*T := by ring
    _ ≤ (1+e)^2*((b i:ℝ)^2*X i)*X i := by
      have l : 1+2*e ≤ (1+e)^2 := by nlinarith
      gcongr
    _ = ((1+e)*b i*X i)^2 := by ring
    _ ≤ (A i*T)^2 := by gcongr
    _ = _ := by ring

theorem deadline {b X : ℕ → ℕ} {n k : ℕ} {T e : ℝ}
    (w : Expansion263.follows b X n k) (tp : 0 < T) (ep : 0 ≤ e)
    (start : (1+e)*b n*X n ≤ A n*T) (long : 1 < 7*(2^k*e)) :
    ∃ i, n ≤ i ∧ i ≤ n+k ∧ (X i:ℝ) < T := by
  by_contra! no
  have bound (j : ℕ) (jk : j ≤ k) :
      (1+2^j*e)*b (n+j)*X (n+j) ≤ A (n+j)*T := by
    induction j with
    | zero => simpa using start
    | succ j ih =>
      rw [pow_succ',mul_assoc (2:ℝ) (2^j) e]
      exact amplify (i := n+j) tp (no (n+j) (by omega) (by omega))
        (w.2 (n+j) (by omega) (by omega)) (ih (by omega)) (by positivity)
  have low := (w.1 (n+k) (by omega) le_rfl).1
  have l : A (n+k) < (1+2^k*e)*b (n+k) := by
    nlinarith [ap (n+k), mul_lt_mul_of_pos_right long (show 0 < (b (n+k):ℝ) by linarith [ap (n+k)])]
  exact (bound k le_rfl).not_gt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos l
    (no _ (by omega) le_rfl) (ap _).le (tp.trans_le (no (n+k) (by omega) le_rfl)))

/-- A deadline determined by the starting triple alone. -/
theorem drop {b X : ℕ → ℕ} {n k : ℕ} {T e : ℝ}
    (w : window b X n (k+2)) (tp : 0 < T) (ep : 0 ≤ e)
    (start : (1+e)*(b n:ℝ)^4*(X n:ℝ)^2 ≤ A n^4*T*X (n+1)) (long : 1 < 7*(2^k*e)) :
    ∃ i, n+2 ≤ i ∧ i ≤ n+2+k ∧ (X i:ℝ) < T := by
  have a := w.1.2 n le_rfl (by omega)
  have f := decrease a
  have g := decrease (w.1.2 (n+1) (by omega) (by omega))
  refine deadline (b := b) ⟨fun i l r => w.1.1 i (by omega) (by omega),
    fun i l r => w.1.2 i (by omega) (by omega)⟩ tp ep ?_ long
  have p : 0 < (X (n+1):ℝ) := by exact_mod_cast a.2.1
  apply le_of_mul_le_mul_right _ p
  rw [show n+2 = n+1+1 by rfl,square,square]
  calc
    _ = (1+e)*((b (n+1+1):ℝ)*X (n+1+1))*X (n+1) := by ring
    _ ≤ (1+e)*((b (n+1):ℝ)^2*X (n+1))*X (n+1) := by gcongr
    _ = (1+e)*((b (n+1):ℝ)*X (n+1))^2 := by ring
    _ ≤ (1+e)*((b n:ℝ)^2*X n)^2 := by gcongr
    _ = (1+e)*(b n:ℝ)^4*(X n:ℝ)^2 := by ring
    _ ≤ _ := by convert start using 1; ring

#print axioms terminal
#print axioms decrease
#print axioms drop
#print axioms amplify
#print axioms deadline
#print axioms dead
#print axioms squareGap
end Locked263
