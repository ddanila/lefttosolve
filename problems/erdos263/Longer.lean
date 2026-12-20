import BarriersJoint

/-! On the same product minima, the reduced recurrence remains lossless
up to a second, longer horizon, even if the LCM has a repeated factor. -/
namespace Longer263
open Filter Topology Finset Budget263 Density263 Joint263 RecordSeries263

private lemma old (b : ℕ → ℕ) (q : ℕ) :
    ∀ᶠ i in atTop, ∀ p ≤ q, p ∣ b i → p ∣ lcmB b i := by
  have one (p : ℕ) : ∀ᶠ i in atTop, p ∣ b i → p ∣ lcmB b i := by
    by_cases h : ∃ j, p ∣ b j
    · obtain ⟨j,hj⟩ := h
      filter_upwards [eventually_gt_atTop j] with i hi
      exact fun _ => hj.trans (Finset.dvd_lcm (f := b) (mem_range.mpr hi))
    exact Eventually.of_forall fun i d => (h ⟨i,d⟩).elim
  induction q with
  | zero =>
    filter_upwards [one 0] with i hi
    intro p hp
    rwa [show p = 0 by omega]
  | succ q ih =>
    filter_upwards [ih,one (q+1)] with i hi he
    intro p hp
    rcases Nat.eq_or_lt_of_le hp with rfl | l
    · exact he
    exact hi p (by omega)

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem repeated :
    ∀ᶠ i in atTop, ∀ p : ℕ, p.Prime → p ∣ g i → p ∣ shared b i := by
  obtain ⟨q,hq,scale⟩ := h.scale
  filter_upwards [old b q] with i hi
  intro p hp pg
  obtain ⟨_,e,f⟩ := h.move i
  have c := Reduced263.cancel (h.data i).1 (h.data (i+1)).1 e f
  have pb := hp.dvd_of_dvd_pow (pg.trans (show g i ∣ b i^2 by
    rw [← c]; exact Nat.gcd_dvd_right _ _))
  have pv : p ∣ v i := (Nat.dvd_add_left (dvd_mul_of_dvd_left pg _)).mp
    (e ▸ dvd_mul_of_dvd_left pb _)
  have z : U i * v i = q*lcmB b i*u i := by
    have zz : (U i:ℝ)*v i = q*(lcmB b i:ℝ)*u i := by
      rw [scale,(h.data i).2.2]
      ring
    exact_mod_cast zz
  have vd : v i ∣ q*lcmB b i := (h.data i).1.symm.dvd_of_dvd_mul_right
    (show v i ∣ q*lcmB b i*u i by rw [← z]; exact dvd_mul_left _ _)
  apply Nat.dvd_gcd _ pb
  rcases hp.dvd_mul.mp (pv.trans vd) with d | d
  · exact hi p (Nat.le_of_dvd hq d) pb
  · exact d

theorem extended :
    ∀ᶠ m in atTop, Low (height u U) m → ∀ (L : ℕ) (R : ℝ),
      (∀ i ∈ Ico m (m+L), rate b i ≤ R) → R^(2*L) < 4 →
      ∀ i ∈ Ico m (m+L), g i = 1 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (repeated h)
  filter_upwards [eventually_ge_atTop N] with m hm
  intro low L R cap small i hi
  by_contra ne
  obtain ⟨p,hp,pg⟩ := Nat.exists_prime_and_dvd ne
  have pf := hN i (hm.trans (mem_Ico.mp hi).1) p hp pg
  have cp := h.flow.cp i
  have d : 4 ≤ cost g b i := Nat.le_trans (show 4 ≤ p*p by nlinarith [hp.two_le])
    (Nat.le_of_dvd cp (mul_dvd_mul pg pf))
  have z := d.trans (Nat.le_of_dvd (prod_pos (fun j _ => h.flow.cp j))
    (dvd_prod_of_mem (cost g b) hi))
  exact small.not_ge (le_trans (by exact_mod_cast z) (Budget263.power h.flow low cap))

#print axioms repeated
#print axioms extended
end Longer263
