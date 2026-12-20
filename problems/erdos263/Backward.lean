import Mathlib

/-! A gap between cancellation-free predecessors of a reduced reciprocal tail. -/
namespace Backward263

set_option maxHeartbeats 800000 in
/-- Descend the positive integer t in the norm equation by a factor
strictly between zero and one whenever t is greater than one. -/
theorem descent (y w h k : ℤ) (hk : k*h = 2) (kh : 0 < k) (hh : 0 < h) (hy : 1 < y) (hw : 0 < w) (small : w < 2*y)
    (t : ℕ) (ht : 0 < t) (z : ℤ)
    (eq : z^2 + (t:ℤ)*h*w = y*(y+h)*(t:ℤ)^2) : w = y := by
  have h2 : h ≤ 2 := by nlinarith
  induction t using Nat.strong_induction_on generalizing z with
  | h t ih =>
    let x := |z|
    have hp : (0:ℤ) < t := by omega
    have xp : 0 ≤ x := abs_nonneg _
    have e : x^2 + (t:ℤ)*h*w = y*(y+h)*(t:ℤ)^2 := by simpa [x] using eq
    by_cases one : t = 1
    · subst t
      norm_num at e
      have : x = y := by
        by_contra ne
        rcases lt_or_gt_of_ne ne with lo | hi
        · have l : x^2 ≤ (y-1)^2 := by nlinarith [show x ≤ y-1 by omega]
          nlinarith [show w ≤ 2*y-1 by omega, mul_le_mul_of_nonneg_left
            (show w ≤ 2*y-1 by omega) hh.le]
        · nlinarith [show y+1 ≤ x by omega]
      rw [this] at e
      nlinarith
    let A := k*y+1
    let Q := y*(y+h)
    let R := A*t-k*x
    have unit : A^2 - k^2*Q = 1 := by
      unfold A Q
      linear_combination -k*y*hk
    have rpos : 0 < R := by
      have hs : (k*x)^2 < (A*t)^2 := by
        have E : (A*t)^2 - (k*x)^2 = (t:ℤ)^2+k^2*t*h*w := by
          unfold Q at unit
          linear_combination (t:ℤ)^2*unit - k^2*e
        have q : 0 < k^2*(t:ℤ)*h*w := by positivity
        nlinarith
      have a : 0 < A := by unfold A; positivity
      unfold R
      nlinarith [mul_pos a hp, mul_nonneg kh.le xp]
    have rlt : R < t := by
      have l : w < y*t := by nlinarith [show (2:ℤ) ≤ t by omega]
      have sq : (y*t)^2 < x^2 := by nlinarith [mul_lt_mul_of_pos_left l (mul_pos hp hh)]
      have : y*t < x := by nlinarith [mul_pos (show 0 < y by omega) hp]
      unfold R A
      nlinarith [mul_lt_mul_of_pos_left this kh]
    let s := (A^2 + k^2*Q)*t - 2*k*A*x - k^2*h*w
    let a := (A^2 + k^2*Q)*x - 2*k*A*Q*t + k*A*h*w
    have id : s*t = R^2 := by
      unfold s R Q
      linear_combination -k^2*e
    have sp : 0 < s := by nlinarith [mul_pos rpos rpos]
    have sl : s < t := by nlinarith [mul_self_lt_mul_self rpos.le rlt]
    have next : a^2+s*h*w = y*(y+h)*s^2 := by
      change a^2+s*h*w = Q*s^2
      change x^2 + (t:ℤ)*h*w = Q*(t:ℤ)^2 at e
      unfold a s
      linear_combination e +
        ((A^2-k^2*Q+1)*(x^2-Q*(t:ℤ)^2) + 2*k*A*h*w*x - 2*k^2*Q*h*w*t + k^2*h^2*w^2 + t*h*w)*unit
    apply ih s.toNat (by omega) (by omega) a
    rwa [Int.toNat_of_nonneg sp.le]

/-- Two possible previous numerators cannot differ by one or two when the next
numerator w lies below twice the smaller previous numerator y. -/
theorem separate (b c y w v h : ℕ) (gap : h = 1 ∨ h = 2) (hy : 1 < y) (hw : 0 < w)
    (small : w < 2*y) (cop : w.Coprime v)
    (left : b^2*(y+h) = v+b*w) (right : c^2*y = v+c*w) (ord : b < c) : False := by
  have l : (b:ℤ)^2*(y+(h:ℤ)) = v+(b:ℤ)*w := by exact_mod_cast left
  have r : (c:ℤ)^2*y = v+(c:ℤ)*w := by exact_mod_cast right
  obtain ⟨k,hk,kh⟩ : ∃ k : ℤ, k*h = 2 ∧ 0 < k := by
    rcases gap with rfl | rfl
    · exact ⟨2,by norm_num,by decide⟩
    · exact ⟨1,by norm_num,by decide⟩
  have eq := descent y w h k hk kh (by omega) (by omega) (by omega) (by omega) (c-b) (by omega)
    ((h:ℤ)*b-y*((c:ℤ)-b)) (by
      rw [Nat.cast_sub ord.le]
      linear_combination (h:ℤ)*l - (h:ℤ)*r)
  have same : w = y := by omega
  subst w
  have d : y ∣ v := by
    apply (Nat.dvd_add_left (dvd_mul_left y c)).mp
    rw [← right]
    exact dvd_mul_left _ _
  have := Nat.le_of_dvd one_pos (show y ∣ 1 by rw [← show y.gcd v = 1 from cop]; exact Nat.dvd_gcd (dvd_refl _) d)
  omega

#print axioms separate
end Backward263
