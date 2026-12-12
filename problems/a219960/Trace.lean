import Mathlib

/-! A219960. An obstruction to periodic phases governed by a quadratic unit of norm −1. -/
namespace CeilingTrace

def diff (x : ℕ → ℤ) (i : ℕ) := x (i+1) - x i

def Follows (t : ℤ) (x : ℕ → ℤ) : Prop :=
  ∀ i, diff x (i+2) = diff x i + t * diff x (i+1)

private def R (t a b c : ℤ) := 2*a + (t+1)*b + t*(t+1)*c

private lemma recover (t a b c : ℤ) (ht : 0 < t)
    (r : R t a b c = 0)
    (s : R t c (b+2*t*c) (a+t*b+t^2*c) = 0)
    (u : R t (a+t*b+t^2*c) (b+2*t*c+2*t*(a+t*b+t^2*c))
      (c+t*(b+2*t*c)+t^2*(a+t*b+t^2*c)) = 0) : c = 0 := by
  apply (mul_eq_zero.mp (show 2*t^3*(t^2+3)*c = 0 from ?_)).resolve_left (by positivity)
  unfold R at *
  linear_combination (t+1)*(t^2+t+2)*r + t*(t^4+3*t^2+2*t+2)*s - (t+1)*(t^2-t+2)*u

private def A (x y z : ℕ → ℤ) (i : ℕ) := diff x i * diff y i - diff z i ^ 2
private def B (x y z : ℕ → ℤ) (i : ℕ) :=
  diff x i * diff y (i+1) + diff x (i+1) * diff y i - 2*diff z i*diff z (i+1)

private lemma residual {t : ℤ} {x y z w : ℕ → ℤ}
    (hx : Follows t x) (hy : Follows t y) (hz : Follows t z) (hw : Follows t w)
    (eq : ∀ i, x i * y i + w i = z i ^ 2) (i : ℕ) :
    R t (A x y z i) (B x y z i) (A x y z (i+1)) = 0 := by
  have step {v} (h : Follows t v) :
      v (i+3) = v (i+2) + (v (i+1)-v i) + t*(v (i+2)-v (i+1)) := by
    have e := h i
    unfold diff at e
    linear_combination e
  have f := eq (i+3)
  rw [step hx, step hy, step hz, step hw] at f
  unfold R A B diff
  linear_combination f - (t+1)*eq (i+2) + (t-1)*eq (i+1) + eq i

private lemma matching {t : ℤ} (ht : 0 < t) {x y z w : ℕ → ℤ}
    (hx : Follows t x) (hy : Follows t y) (hz : Follows t z) (hw : Follows t w)
    (eq : ∀ i, x i * y i + w i = z i ^ 2) (i : ℕ) : A x y z (i+1) = 0 := by
  have a (k : ℕ) : A x y z (k+2) =
      A x y z k + t * B x y z k + t^2 * A x y z (k+1) := by
    unfold A B
    rw [hx k, hy k, hz k]
    ring
  have b (k : ℕ) : B x y z (k+1) = B x y z k + 2*t*A x y z (k+1) := by
    unfold A B
    rw [hx k, hy k, hz k]
    ring
  have r := residual hx hy hz hw eq
  apply recover _ _ _ _ ht (r i)
  · simpa only [a i, b i] using r (i+1)
  · simpa only [a (i+1), b (i+1), a i, b i] using r (i+2)

private lemma proportional {t : ℤ} (ht : 0 < t) {x y z w : ℕ → ℤ}
    (hx : Follows t x) (hy : Follows t y) (hz : Follows t z) (hw : Follows t w)
    (eq : ∀ i, x i * y i + w i = z i ^ 2) :
    diff x 1 * diff z 2 = diff x 2 * diff z 1 := by
  have a := matching ht hx hy hz hw eq 0
  have b := matching ht hx hy hz hw eq 1
  have r := residual hx hy hz hw eq 1
  have h : B x y z 1 = 0 := by
    unfold R at r
    rw [a, b] at r
    apply (mul_eq_zero.mp (show (t+1)*B x y z 1 = 0 by linear_combination r)).resolve_left
    omega
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  unfold A at a b
  unfold B at h
  linear_combination diff x 1 * diff x 2 * h - diff x 1 ^ 2 * b - diff x 2 ^ 2 * a

private lemma descent (t : ℤ) (ht : 0 < t) (a b : ℤ) (ha : 0 < a) (hb : 0 < b)
    (eq : b^2 = a*(a+t*b)) : False := by
  have lt : a < b := by
    by_contra! h
    nlinarith [mul_pos (mul_pos ha ht) hb]
  have e : b*(b-t*a) = a^2 := by linear_combination eq
  have hp : 0 < b-t*a := pos_of_mul_pos_right (e.symm ▸ sq_pos_of_pos ha) hb.le
  exact descent t ht (b-t*a) a hp ha (by linear_combination -e)
termination_by b.toNat
decreasing_by omega

private lemma irrational (t : ℤ) (ht : 0 < t) (a b : ℤ) (hb : b ≠ 0)
    (eq : b^2 = a*(a+t*b)) : False := by
  have ha : a ≠ 0 := by
    intro h
    rw [h, zero_mul] at eq
    exact hb (sq_eq_zero_iff.mp eq)
  rcases lt_or_gt_of_ne ha with h|h <;> rcases lt_or_gt_of_ne hb with k|k
  · exact descent t ht (-a) (-b) (by omega) (by omega) (by linear_combination eq)
  · exact descent t ht b (-a) k (by omega) (by linear_combination -eq)
  · exact descent t ht (-b) a (by omega) h (by linear_combination -eq)
  · exact descent t ht a b h k eq

/-- Write c i j for the ceiling root at time i + p*j and d i j for the
deficit from its square. The update gives c*d + d' = (c')².
No common positive-trace, norm −1 recurrence for the phase differences
can sustain a nonzero third increment in phase zero. -/
theorem no_negative_norm (t : ℤ) (ht : 0 < t) (p : ℕ) (c d : ℕ → ℕ → ℤ)
    (hc : ∀ i, Follows t (c i)) (hd : ∀ i, Follows t (d i))
    (update : ∀ i j, c i j * d i j + d (i+1) j = c (i+1) j ^ 2)
    (wrap : ∀ j, c p j = c 0 (j+1)) : diff (c 0) 2 = 0 := by
  by_contra hb
  have nz (i : ℕ) (hi : i ≤ p) : diff (c i) 1 ≠ 0 := by
    intro he
    have propagate (k : ℕ) : diff (c (i+k)) 1 = 0 := by
      induction k with
      | zero => exact he
      | succ k ih =>
        have e := matching ht (hc (i+k)) (hd (i+k)) (hc (i+k+1)) (hd (i+k+1)) (update (i+k)) 0
        unfold A at e
        rw [ih, zero_mul] at e
        exact sq_eq_zero_iff.mp (by linear_combination -e)
    have h := propagate (p-i)
    rw [Nat.add_sub_of_le hi] at h
    unfold diff at h
    rw [wrap, wrap] at h
    exact hb h
  have cross (i : ℕ) (hi : i ≤ p) :
      diff (c 0) 1 * diff (c i) 2 = diff (c 0) 2 * diff (c i) 1 := by
    induction i with
    | zero => ring
    | succ i ih =>
      have h := proportional ht (hc i) (hd i) (hc (i+1)) (hd (i+1)) (update i)
      apply mul_left_cancel₀ (nz i (by omega))
      linear_combination diff (c 0) 1 * h + diff (c (i+1)) 1 * ih (by omega)
  have e := cross p le_rfl
  have shift (j : ℕ) : diff (c p) j = diff (c 0) (j+1) := by simp only [diff, wrap]
  rw [shift, shift, hc 0 1] at e
  exact irrational t ht (diff (c 0) 1) _ hb (by linear_combination -e)

def csqrt (x : ℕ) : ℕ := if Nat.sqrt x * Nat.sqrt x = x then Nat.sqrt x else Nat.sqrt x + 1
def g (x : ℕ) : ℕ := csqrt x * (csqrt x ^ 2 - x)

def roots (n p i j : ℕ) : ℤ := csqrt (g^[i + p*j] n)
def deficits (n p i j : ℕ) : ℤ := roots n p i j ^ 2 - (g^[i + p*j] n : ℕ)

private theorem third (n p : ℕ) (t : ℤ) (ht : 0 < t)
    (hc : ∀ i, Follows t (roots n p i)) (hd : ∀ i, Follows t (deficits n p i))
    : diff (roots n p 0) 2 = 0 := by
  apply no_negative_norm t ht p _ _ hc hd
  · intro i j
    unfold deficits
    rw [show i+1+p*j = (i+p*j)+1 by omega, Function.iterate_succ_apply']
    have bound (x : ℕ) : x ≤ csqrt x ^ 2 := by
      unfold csqrt
      split
      · rw [pow_two]; omega
      · exact (Nat.lt_succ_sqrt' x).le
    unfold roots g
    rw [Nat.cast_mul, Nat.cast_sub (bound _), Nat.cast_pow]
    ring
  · intro j
    simp only [roots, Nat.zero_add, Nat.mul_add, Nat.mul_one, Nat.add_comm p]

theorem orbit_obstruction (n p : ℕ) (hp : 0 < p) (t : ℤ) (ht : 0 < t)
    (hc : ∀ i, Follows t (roots n p i)) (hd : ∀ i, Follows t (deficits n p i)) :
    ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B := by
  have vanish (m : ℕ) : diff (roots n p m) 2 = 0 := by
    have r (i : ℕ) : roots (g^[m] n) p i = roots n p (i+m) := by
      funext j
      simp only [roots, ← Function.iterate_add_apply, show i+p*j+m = i+m+p*j by omega]
    have d (i : ℕ) : deficits (g^[m] n) p i = deficits n p (i+m) := by
      funext j
      simp only [deficits, r, ← Function.iterate_add_apply, show i+p*j+m = i+m+p*j by omega]
    have e := third (g^[m] n) p t ht (fun i => r i ▸ hc _) (fun i => d i ▸ hd _)
    rwa [r, zero_add] at e
  have cyc (m : ℕ) : csqrt (g^[m+p] n) = csqrt (g^[m] n) := by
    have v (k : ℕ) : diff (roots n p m) (k+2) = 0 := by
      simpa only [diff, roots, Nat.mul_add, add_assoc] using vanish (m+p*k)
    have one : diff (roots n p m) 1 = 0 := by
      have e := hc m 1
      rw [v 1, v 0, mul_zero] at e
      omega
    have zero := hc m 0
    rw [v 0, one, mul_zero] at zero
    simpa [diff, roots, sub_eq_zero] using zero.symm
  have same (k : ℕ) : csqrt (g^[k] n) = csqrt (g^[k%p] n) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases h : k < p
      · rw [Nat.mod_eq_of_lt h]
      rw [Nat.mod_eq_sub_mod (by omega : p ≤ k), ← ih (k-p) (by omega)]
      simpa [Nat.sub_add_cancel (by omega : p ≤ k)] using cyc (k-p)
  refine ⟨∑ i ∈ Finset.range p, csqrt (g^[i] n) ^ 2, fun k => ?_⟩
  apply le_trans _ (Finset.single_le_sum (f := fun j => csqrt (g^[j] n) ^ 2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.mod_lt k hp)))
  rw [← same]
  unfold csqrt
  split
  · rw [pow_two]; omega
  · exact (Nat.lt_succ_sqrt' _).le

end CeilingTrace
