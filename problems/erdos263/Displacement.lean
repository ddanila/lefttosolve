import Weighted

/-! Integer displacement at future minima and absorbing regions
for the exact centered map. -/
namespace Displacement263
open Budget263 Density263 Joint263 Overshoot263 ReducedSeries263

theorem lattice {b u v g U : ℕ → ℕ} (h : Orbit b u v g U) (hb : ∀ i, 0 < b i)
    {m : ℕ} (low : Low U m) (large : 1 < u m)
    (lo : ∀ i ≥ m, 1/2 ≤ B b i)
    (big : ∀ i ≥ m, rate b (i+1) < b i) :
    (2^2^m)^4*(u m+1) < b m^4*u m := by
  have p : 0 < (U m:ℝ) := by
    exact_mod_cast Nat.pos_of_mul_pos_left (show 0 < u m*U m from h.flow.hp _)
  have f (i : ℕ) : (1:ℝ) ≤ shared b i := by
    exact_mod_cast (show 1 ≤ shared b i from Nat.gcd_pos_of_pos_right _ (hb i))
  have up : 0 < (u m:ℝ) := by exact_mod_cast (show 0 < u m by omega)
  have a : (1:ℝ) ≤ rate b m := by
    apply le_of_mul_le_mul_right _ p
    rw [one_mul,← NearDouble263.scaled h m]
    exact (show (U m:ℝ) ≤ U (m+1) by exact_mod_cast low _ (by omega)).trans
      (le_mul_of_one_le_left (by positivity) (f m))
  have z : rate b m < B b m ^ 4 := by
    have d := Weighted263.bound h hb low lo big 1
    norm_num [Weighted263.weight,Weighted263.factor,mul_div_cancel_right₀ _ p.ne'] at d
    refine lt_of_le_of_lt ?_ d
    rw [← mul_div_assoc]
    apply (le_div_iff₀ p).mpr
    rw [← NearDouble263.scaled h m, sq]
    have t := mul_le_mul_of_nonneg_left (f m) (show (0:ℝ) ≤ shared b m by positivity)
    calc
      _ ≤ ((shared b m:ℝ)*shared b m)*(U (m+1):ℝ) := by
        rw [mul_one] at t
        exact mul_le_mul_of_nonneg_right t (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (by positivity) (f _)) (by positivity)
  have le : u m ≤ g m*u (m+1) := by
    exact_mod_cast (show (u m:ℝ) ≤ g m*(u (m+1):ℝ) by
      rw [h.ru]; exact le_mul_of_one_le_left up.le a)
  have ne : u m ≠ g m*u (m+1) := by
    intro eq
    have dv : u m ∣ v m := by
      have e := (h.move m).2.1
      rw [← eq] at e
      exact (Nat.dvd_add_left (dvd_refl _)).mp (e ▸ dvd_mul_left _ _)
    have e : u m ∣ 1 := (h.data m).1 ▸ Nat.dvd_gcd (dvd_refl _) dv
    exact large.ne (Nat.eq_one_of_dvd_one e).symm
  have inc : (u m:ℝ)+1 ≤ g m*(u (m+1):ℝ) := by
    exact_mod_cast (show u m+1 ≤ g m*u (m+1) from le.lt_of_ne ne)
  rw [h.ru] at inc
  have zz := inc.trans_lt (mul_lt_mul_of_pos_right z up)
  unfold B at zz
  rw [div_pow,div_mul_eq_mul_div] at zz
  have e := (lt_div_iff₀ (pow_pos (ap m) 4)).mp zz
  rw [mul_comm] at e
  unfold A at e
  exact_mod_cast e

theorem lowStep {x a r : ℝ} (xp : 0 < x) (rl : 1/2 ≤ r) (small : 2*(x+1) ≤ a) :
    2*(x*(x+r)/r+1) < a^2 := by
  have rp : 0 < r := by linarith
  have t : x^2/r ≤ 2*x^2 := (div_le_iff₀ rp).mpr (by nlinarith [mul_le_mul_of_nonneg_right rl (sq_nonneg x)])
  rw [show x*(x+r)/r = x^2/r+x by field_simp]
  nlinarith [pow_le_pow_left₀ (by positivity) small 2]

theorem highStep {x a r : ℝ} (xp : 0 < x) (ap : 0 < a) (rp : 0 < r)
    (rh : r ≤ 3/2) (large : 3*a ≤ 2*x) : 3*a^2 < 2*(x*(x+r)/r) := by
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ rp).mpr
  nlinarith [pow_le_pow_left₀ (by positivity) large 2, mul_le_mul_of_nonneg_left rh (sq_nonneg a)]

#print axioms lattice
#print axioms lowStep
#print axioms highStep
end Displacement263
