import Orbit

/-! Quadratic endpoint. An integral sequence tracking an exact quadratic up
to o(1) coincides with it eventually. A modulus-four obstruction then applies. -/
namespace Quadratic263
open Filter Topology Orbit263 ReducedSeries263

def P (n : ℕ) : ℤ := (n:ℤ)^2 - n + 2

lemma lock (X : ℕ → ℕ) (c : ℝ)
    (close : Tendsto (fun n => (X n:ℝ) - c*P n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, (X n:ℝ) = c*P n := by
  let W (n : ℕ) : ℤ := X (n+2) - 2*(X (n+1):ℤ) + X n
  have t : Tendsto (fun n => (W n:ℝ)) atTop (𝓝 (2*c)) := by
    have e := (((close.comp (tendsto_add_atTop_nat 2)).sub
      ((close.comp (tendsto_add_atTop_nat 1)).const_mul 2)).add close).add_const (2*c)
    simp only [mul_zero,sub_zero,add_zero,zero_add] at e
    refine e.congr' (Eventually.of_forall fun i => ?_)
    simp only [Function.comp_apply,W,P]
    push_cast
    ring
  obtain ⟨z,hz⟩ := Real.isClosed_range_intCast.mem_of_tendsto t
    (Eventually.of_forall fun n => Set.mem_range_self (W n))
  filter_upwards [Metric.tendsto_nhds.mp close (1/2) (by norm_num)] with n h
  rw [Real.dist_eq,sub_zero,abs_lt] at h
  have upper : (2:ℝ)*X n-z*P n < 1 := by rw [hz]; linarith
  have lower : (-1:ℝ) < 2*X n-z*P n := by rw [hz]; linarith
  have a : (2:ℤ)*X n-z*P n < 1 := by exact_mod_cast upper
  have d : (-1:ℤ) < 2*X n-z*P n := by exact_mod_cast lower
  have eq : (2:ℝ)*X n-z*P n = 0 := by
    exact_mod_cast (show (2:ℤ)*X n-z*P n = 0 by omega)
  rw [hz] at eq
  linarith

theorem irrational_of_shape (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (c : ℝ) (cp : 0 < c)
    (close : Tendsto (fun n => scaledPrefix b n - c*P n) atTop (𝓝 0)) :
    Irrational (∑' n, (1:ℝ) / b n) := by
  by_contra rat
  obtain ⟨q,X,G,R,vp,approx,zero,_,_,_,_,_,recX⟩ := representation b hb lim rat
  have track : Tendsto (fun n => (X n:ℝ) - (q*c)*P n) atTop (𝓝 0) := by
    have t := (close.const_mul (q:ℝ)).add zero
    rw [mul_zero, zero_add] at t
    refine t.congr' (Eventually.of_forall fun i => ?_)
    dsimp only
    rw [approx]
    ring
  obtain ⟨m,hm⟩ := eventually_atTop.1 (lock X _ track)
  let n := 4*m+2
  have e : (b n:ℝ)^2*X n + X (n+2) = (b n+(b (n+1):ℝ))*X (n+1) := by
    exact_mod_cast recX n
  rw [hm n (by unfold n; omega),hm (n+2) (by unfold n; omega),
    hm (n+1) (by unfold n; omega)] at e
  have d : (b n:ℝ)^2*P n + P (n+2) = (b n+(b (n+1):ℝ))*P (n+1) := by
    apply mul_left_cancel₀ (show (q:ℝ)*c ≠ 0 by positivity)
    linear_combination e
  have r : (b n:ℤ)^2*P n + P (n+2) = (b n+(b (n+1):ℤ))*P (n+1) := by
    exact_mod_cast d
  have a : (4:ℤ) ∣ P n := ⟨4*(m:ℤ)^2+3*m+1,by unfold P n; push_cast; ring⟩
  have f : (4:ℤ) ∣ P (n+1) := ⟨4*(m:ℤ)^2+5*m+2,by unfold P n; push_cast; ring⟩
  have bad : (4:ℤ) ∣ P (n+2) := by
    apply (dvd_add_right (dvd_mul_of_dvd_right a ((b n:ℤ)^2))).mp
    rw [r]
    exact dvd_mul_of_dvd_right f _
  have g : P (n+2) = 4*(4*(m:ℤ)^2+7*m+3)+2 := by unfold P n; push_cast; ring
  rw [g] at bad
  omega

#print axioms irrational_of_shape
end Quadratic263
