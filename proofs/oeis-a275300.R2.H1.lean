import OMAReductions.R_oeis_a275300_R2

/-!
Eisenstein norm lifting for A275300, following @wzwzwz9394's
desk note #2427663. The sign choice follows from primality of
three applied to a difference of squares. Put the coordinate
of least absolute value in the middle, then choose a nonnegative
outer coordinate using the nonnegative sum.
-/
namespace A275300Lift
open OMA.S_oeis_a275300

private theorem arrange (n w s : ℕ) (a b c : ℤ)
    (e : a^2+b^2+c^2+(w : ℤ)^3 = n) (l : a+b+c = (s : ℤ)^2) :
    ∃ x y z : ℤ, P n x y z w ∧ x+y+z = (s : ℤ)^2 := by
  have mid (x y z : ℤ) (p : |y| ≤ |x|) (q : |y| ≤ |z|)
      (h : x^2+y^2+z^2+(w : ℤ)^3 = n) (k : x+y+z = (s : ℤ)^2) :
      ∃ i j m : ℤ, P n i j m w ∧ i+j+m = (s : ℤ)^2 := by
    have pos := sq_nonneg (s : ℤ)
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx] at p
      exact ⟨x,y,z,⟨h,p,q,s,by rw [k,pow_two]⟩,k⟩
    have hz : 0 ≤ z := by
      rw [abs_of_neg (by omega : x < 0)] at p
      have := le_abs_self y
      omega
    rw [abs_of_nonneg hz] at q
    exact ⟨z,y,x,⟨by linarith,q,p,s,by rw [← pow_two]; linarith⟩,by linarith⟩
  rcases le_total |a| |b| with h | h
  · rcases le_total |a| |c| with g | g
    · exact mid b a c h g (by linarith) (by linarith)
    · exact mid a c b g (g.trans h) (by linarith) (by linarith)
  · rcases le_total |b| |c| with g | g
    · exact mid a b c h g e l
    · exact mid a c b (g.trans h) g (by linarith) (by linarith)

end A275300Lift

theorem OMA.solution : OMA.R_oeis_a275300_R2.H1 := by
  intro n w s u v e
  have build (i j : ℤ)
      (h : 3*(n : ℤ) = 2*(i^2+i*j+j^2)+(s : ℤ)^4+3*(w : ℤ)^3)
      (d : (3 : ℤ) ∣ (s : ℤ)^2-i+j) :
      ∃ x y z : ℤ, OMA.S_oeis_a275300.P n x y z w ∧ x+y+z = (s : ℤ)^2 := by
    obtain ⟨y,hy⟩ := d
    have l : y+i+y+(y-j) = (s : ℤ)^2 := by linarith
    apply A275300Lift.arrange n w s (y+i) y (y-j) _ l
    have h' : (y+i+y+(y-j))^2 = (s : ℤ)^4 := by rw [l]; ring
    linarith
  have d : (3 : ℤ) ∣ ((s : ℤ)^2-u+v)*((s : ℤ)^2+u-v) := by
    exact ⟨(n : ℤ)-(w : ℤ)^3-u^2-v^2, by linarith⟩
  have hp : Prime (3 : ℤ) := by norm_num
  rcases hp.dvd_or_dvd d with h | h
  · exact build u v e h
  · apply build (-u) (-v) (by linarith)
    rw [show (s : ℤ)^2 - -u + -v = (s : ℤ)^2 + u - v by ring]
    exact h
