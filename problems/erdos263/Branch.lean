import Backward

/-! Compare predecessors after clearing any common multiple of their
cancellation factors. -/
namespace Branch263

theorem clear {b r a g w v L k : ℕ} (num : b*r = a+g*w)
    (den : b*a = g*v) (scale : k*g = L) :
    b^2*(k*r) = L*v+b*(L*w) := by
  rw [← scale]
  linear_combination k*b*num + k*den

/-- Here y and y+h are previous numerators after multiplying each by
L/g, where g may be different on the two incoming edges. -/
theorem apart (b c y w v L h : ℕ) (lp : 0 < L)
    (gap : h = 1 ∨ h = 2) (hw : 1 < w)
    (small : L*w < 2*y) (cop : w.Coprime v)
    (left : b^2*(y+h) = L*v+b*(L*w))
    (right : c^2*y = L*v+c*(L*w)) (ord : b < c) : False := by
  have hy : 1 < y := by nlinarith
  have l : (b:ℤ)^2*(y+(h:ℤ)) = ↑(L*v)+(b:ℤ)*↑(L*w) := by exact_mod_cast left
  have r : (c:ℤ)^2*y = ↑(L*v)+(c:ℤ)*↑(L*w) := by exact_mod_cast right
  obtain ⟨k,hk,kh⟩ : ∃ k : ℤ, k*h = 2 ∧ 0 < k := by
    rcases gap with rfl | rfl
    · exact ⟨2,by norm_num,by decide⟩
    · exact ⟨1,by norm_num,by decide⟩
  have positive : 0 < L*w := by positivity
  have eq := Backward263.descent y (L*w : ℕ) h k hk kh (by omega) (by omega)
    (by omega) (by omega) (c-b) (by omega) ((h:ℤ)*b-y*((c:ℤ)-b)) (by
      rw [Nat.cast_sub ord.le]
      linear_combination (h:ℤ)*l - (h:ℤ)*r)
  have same : L*w = y := by omega
  rw [← same] at right
  have e : c^2*w = v+c*w := by
    apply Nat.eq_of_mul_eq_mul_left lp
    linear_combination right
  have d : w ∣ v := by
    apply (Nat.dvd_add_left (dvd_mul_left w c)).mp
    rw [← e]
    exact dvd_mul_left _ _
  have := Nat.le_of_dvd one_pos (show w ∣ 1 by rw [← show w.gcd v = 1 from cop]; exact Nat.dvd_gcd (dvd_refl _) d)
  omega

#print axioms clear
#print axioms apart
end Branch263
