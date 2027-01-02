module

public import ReflectedPrimes.Ranks

@[expose] public section

open Filter Asymptotics Finset
open Real (log exp sqrt)
open scoped Topology
noncomputable section
namespace Reflected

theorem scale_mono {b x y : ℝ} (hb : 0 < b) (hx : 0 < x) (h : x ≤ y) :
    scale b x ≤ scale b y :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (Real.log_le_log hx h)) hb.le)

theorem scale_error {e s L R x : ℝ} (he : 0 ≤ e) (hr : 0 < R)
    (hrs : R ≤ s) (h : e * s^4 ≤ x) (h' : x ≤ L * R * s) :
    e * R^2 ≤ L := by
  have hs := hr.trans_le hrs
  apply le_of_mul_le_mul_right _ (mul_pos hr hs)
  calc
    _ = e * (R^3 * s) := by ring
    _ ≤ e * (s^3 * s) := by gcongr
    _ = e * s^4 := by ring
    _ ≤ _ := (h.trans h').trans_eq (mul_assoc _ _ _)

theorem eventually_window : ∃ b : ℝ, 0 < b ∧
    ∀ᶠ n : ℕ in atTop, ∀ R : ℕ, 4096 ≤ R → (R:ℝ) ≤ scale b n →
      Window n (n/R) R := by
  obtain ⟨δ,hd,hδ⟩ := theta_estimate
  obtain ⟨N,hN⟩ := eventually_atTop.mp hδ
  let b := δ/4
  have hb : 0 < b := by dsimp [b]; positivity
  have cast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨b,hb,?_⟩
  filter_upwards [rank_uniform, cast.eventually_ge_atTop N, eventually_ge_atTop 1,
    cast.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    cast.eventually (scale_small (2*b)), cast.eventually (scale_log hb 16 1)]
    with n bound hn np hn' small large
  rw [← scale_sq] at small
  rw [pow_one] at large
  intro R size hr
  have rp : 0 < R := by omega
  have rs : (R:ℝ)^2 ≤ n := (pow_le_pow_left₀ (Nat.cast_nonneg _) hr 2).trans small
  have rs' : R*R ≤ n := by rw [pow_two] at rs; exact_mod_cast rs
  have width := (Nat.le_div_iff_mul_le rp).mpr rs'
  have high : n ≤ 2*(n/R)*R := by
    have := Nat.mod_add_div n R
    have := Nat.mod_lt n rp
    have : R ≤ n/R * R := Nat.le_mul_of_pos_left R (by omega)
    rw [mul_assoc, Nat.mul_comm (n/R) R]
    rw [Nat.mul_comm (n/R) R] at this
    omega
  refine ⟨size,width,Nat.div_mul_le_self n R,high,hn',?_⟩
  intro i hi hj
  obtain ⟨l,u,lb,a,z⟩ := bound i hi hj
  refine ⟨l,u,a,z,?_⟩
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he := hN (p i) (hn.trans lb)
  have aux : scale b n ^ 4 ≤ scale δ (p i) := by
    rw [scale_four, show 4*b = δ by dsimp [b]; ring]
    exact scale_mono hd hn0 lb
  have hu : (n:ℝ) ≤ 2*(↑(n / R):ℝ)*R := by exact_mod_cast high
  refine scale_error (abs_nonneg _) (by exact_mod_cast rp) hr
    ((mul_le_mul_of_nonneg_left aux (abs_nonneg _)).trans he) ?_
  calc
    p i ≤ 8 * n * log n := u
    _ ≤ 8 * (2*(↑(n/R):ℝ)*R) * log n := by gcongr
    _ = (↑(n/R):ℝ)*R * (16 * log n) := by ring
    _ ≤ _ := by gcongr

#print axioms Reflected.eventually_window

end Reflected
