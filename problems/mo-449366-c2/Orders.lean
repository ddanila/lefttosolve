import Midpoint

/-!
Arbitrary derivative orders with equal finite exponents.
A shift by a quarter-period changes the third harmonic multiplier by
a factor of -3 on differentiation. Its powers cannot lie on a chord
between order zero and order m at any intermediate integer order.
-/
open MeasureTheory Set Real Filter
open scoped ContDiff Topology
noncomputable section
namespace ExactMidpoint
variable {p : ℝ} {j m : ℕ}

def weight (j : ℕ) := (-3:ℝ)^j

theorem shifted (t : ℝ) : deriv (signal t) = fun x => signal (-3*t) (x + π/2) := by
  funext x
  simp only [signal_deriv,signal,mode3,cos_add_pi_div_two,sin_three_mul]
  ring

theorem signal_iter (t : ℝ) (j : ℕ) :
    ∃ c : ℝ, iteratedDeriv j (signal t) = fun x => signal (weight j*t) (x+c) := by
  induction j with
  | zero =>
    exact ⟨0,by simp [weight]⟩
  | succ j ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c+π/2, ?_⟩
    rw [iteratedDeriv_succ, hc, ← iteratedDeriv_one, iteratedDeriv_comp_add_const]
    funext x
    simp only [iteratedDeriv_one,shifted,weight,pow_succ]
    rw [show -3 * ((-3:ℝ)^j*t) = (-3:ℝ)^j*(-3)*t by ring, add_assoc]

theorem signal_moment (p t : ℝ) (j : ℕ) :
    moment p (iteratedDeriv j (signal t)) = coeff p (weight j*t) := by
  obtain ⟨c,hc⟩ := signal_iter t j
  let g (x : ℝ) := |signal (weight j*t) x| ^ p
  have hp : Function.Periodic g (2*π) := fun x => by
    unfold g
    rw [signal_periodic _ x]
  have hs := hp.intervalIntegral_add_eq c 0
  rw [zero_add,add_comm c] at hs
  rw [hc]
  change (∫ x in (0:ℝ)..2*π, g (x+c)) = _
  rw [intervalIntegral.integral_comp_add_right,zero_add]
  exact hs

/-- Chord error of the multipliers for the third harmonic. -/
def gap (j m : ℕ) := ((m-j:ℕ):ℝ) + (j:ℝ)*weight m - m*weight j

/-- All intermediate orders require the same direction of perturbation. -/
theorem signed_gap (hj : 0 < j) (hm : j < m) : 0 < gap j m * weight m := by
  have h : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hl : (0:ℝ) < (m-j:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hm
  have h3 : (1:ℝ) < 3^j := one_lt_pow₀ (by norm_num) hj.ne'
  have hu : 1 + ((m-j:ℕ):ℝ)*2 ≤ (3:ℝ)^(m-j) := by
    simpa only [show (1:ℝ)+2=3 by norm_num] using
      one_add_mul_le_pow (show (-2:ℝ) ≤ 2 by norm_num) (m-j)
  have he : (m:ℝ) = (j:ℝ) + (m-j:ℕ) := by
    rw [Nat.cast_sub hm.le]
    ring
  have hp : (3:ℝ)^m = 3^j*3^(m-j) := by rw [← pow_add,Nat.add_sub_of_le hm.le]
  have hs : (m:ℝ) * 3^j + (m-j:ℕ) < (j:ℝ) * 3^m := by
    rw [he,hp]
    have h4 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (j:ℝ)*3^j)
    have h5 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ((m-j:ℕ):ℝ)*3^j)
    have h6 := mul_lt_mul_of_pos_left h3 hl
    linarith only [h4,h5,h6]
  have hab (i : ℕ) : |weight i| = 3^i := by simp [weight,abs_pow]
  have z := abs_sub (m * weight j) ((m-j:ℕ):ℝ)
  rw [abs_mul,hab,Nat.abs_cast,Nat.abs_cast] at z
  have ha := abs_lt.mp (z.trans_lt hs)
  unfold gap
  rcases le_or_gt 0 (weight m) with hwm|hwm
  · have em : weight m = 3^m := (abs_of_nonneg hwm).symm.trans (hab m)
    rw [em]
    exact mul_pos (by linarith only [ha.2]) (by positivity)
  · have em : -weight m = 3^m := (abs_of_neg hwm).symm.trans (hab m)
    exact mul_pos_of_neg_of_neg (by rw [← em] at ha; linarith only [ha.1]) hwm

theorem off_chord (hj : 0 < j) (hm : j < m) :
    (m:ℝ) * weight j ≠ ((m-j:ℕ):ℝ) + (j:ℝ)*weight m := by
  intro eq
  have h := signed_gap hj hm
  rw [gap, eq, sub_self, zero_mul] at h
  exact lt_irrefl _ h

def defect (p : ℝ) (j m : ℕ) (t : ℝ) :=
  coeff p t^(m-j)*coeff p (weight m*t)^j - coeff p (weight j*t)^m

theorem defect_zero (hm : j < m) (p : ℝ) : defect p j m 0 = 0 := by
  rw [defect, mul_zero, mul_zero, ← pow_add, Nat.sub_add_cancel hm.le, sub_self]

def variation (p : ℝ) := ∫ x in (0:ℝ)..2*π, delta p 0 x

theorem defect_deriv (hp : 1 ≤ p) (hj : 0 < j) (hm : j < m) :
    HasDerivAt (defect p j m) (gap j m * variation p * coeff p 0 ^ (m-1)) 0 := by
  let d := ∫ x in (0:ℝ)..2*π, delta p 0 x
  have hd : HasDerivAt (coeff p) d 0 := coeff_deriv hp
  have hd' (a : ℝ) : HasDerivAt (fun t => coeff p (a*t)) (d*a) 0 := by
    have e : HasDerivAt (coeff p) d (a*0) := by rwa [mul_zero]
    simpa only [Function.comp_def,mul_one] using e.comp 0 ((hasDerivAt_id' 0).const_mul a)
  have H := ((hd.pow (m-j)).mul ((hd' (weight m)).pow j)).sub ((hd' (weight j)).pow m)
  simp only [Pi.pow_apply,mul_zero] at H
  have wa : coeff p 0 ^ (m-j-1) * coeff p 0 ^ j = coeff p 0 ^ (m-1) := by
    rw [← pow_add,show (m-j-1+j) = m-1 by omega]
  have wb : coeff p 0 ^ (m-j) * coeff p 0 ^ (j-1) = coeff p 0 ^ (m-1) := by
    rw [← pow_add,show (m-j+(j-1)) = m-1 by omega]
  unfold defect gap
  change HasDerivAt _ (_ * d * _) _
  convert H using 1 <;> try rfl
  linear_combination - ((m-j:ℕ):ℝ) * d * wa - (j:ℝ) * d * weight m * wb

theorem stationary (hp : 1 ≤ p) (hj : 0 < j) (hm : j < m)
    (test : ∀ t : ℝ, coeff p (weight j*t)^m ≤
      coeff p t^(m-j) * coeff p (weight m*t)^j) : p = 2 := by
  have hh : IsLocalMin (defect p j m) 0 := by
    refine Eventually.of_forall fun t => ?_
    rw [defect_zero hm]
    exact sub_nonneg.mpr (test t)
  have u := hh.hasDerivAt_eq_zero (defect_deriv hp hj hm)
  let d := variation p
  have hz : d = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp u).resolve_right
    (pow_ne_zero _ (coeff_pos hp).ne'))).resolve_left (sub_ne_zero.mpr (off_chord hj hm).symm)
  have hz' : (p+2)*d = p*(p-2)*coeff p 0 := by_parts hp
  rw [hz,mul_zero,eq_comm] at hz'
  have hv := (mul_eq_zero.mp hz').resolve_right (coeff_pos hp).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left (by linarith))

def Bound (p : ℝ) (j m : ℕ) : Prop :=
  ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    energy p (iteratedDeriv j f) ^ m ≤ energy p f ^ (m-j) * energy p (iteratedDeriv m f) ^ j

theorem must_be_two (hp : 1 ≤ p) (hj : 0 < j) (hm : j < m) (h : Bound p j m) : p = 2 := by
  apply stationary hp hj hm
  intro t
  have hl := limit (by linarith : 0 < p) (signal_smooth t) (signal_periodic t)
  have h0 := hl 0
  have h1 := hl j
  have h2 := hl m
  simp only [iteratedDeriv_zero] at h0
  rw [signal_moment] at h1 h2
  apply le_of_tendsto_of_tendsto (h1.pow m) ((h0.pow (m-j)).mul (h2.pow j))
  refine Eventually.of_forall fun n => ?_
  dsimp
  rw [div_pow,div_pow,div_pow,div_mul_div_comm,← pow_add,Nat.sub_add_cancel hm.le]
  exact div_le_div_of_nonneg_right
    (h _ (clip_smooth (signal_smooth t) n) (clip_compact n _)) (by positivity)

theorem ordered_slopes (u : ℕ → ℝ)
    (hu : ∀ i, 2 * u (i+1) ≤ u i + u (i+2)) :
    Monotone (fun i => u (i+1) - u i) := by
  apply monotone_nat_of_le_succ
  intro i
  change u (i+1) - u i ≤ u (i+2) - u (i+1)
  linarith only [hu i]

theorem chord (u : ℕ → ℝ)
    (hu : ∀ i, 2 * u (i+1) ≤ u i + u (i+2)) (hj : j ≤ m) :
    (m:ℝ) * u j ≤ ((m-j:ℕ):ℝ)*u 0 + j*u m := by
  let d := u (j+1)-u j
  have ha (i : ℕ) (hi : i ≤ j) : u i - u 0 ≤ i*d := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hi' := Nat.le_of_succ_le hi
      have hh : u (i+1)-u i ≤ d := ordered_slopes u hu hi'
      rw [Nat.cast_succ]
      linarith only [hh, ih hi']
  have hb (i : ℕ) : i*d ≤ u (j+i) - u j := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hh : d ≤ u (j+i+1) - u (j+i) := ordered_slopes u hu (Nat.le_add_right j i)
      rw [Nat.cast_succ,← Nat.add_assoc]
      linarith only [hh,ih]
  have h := mul_le_mul_of_nonneg_left (ha j le_rfl) (by positivity : 0 ≤ ((m-j:ℕ):ℝ))
  have k := mul_le_mul_of_nonneg_left (hb (m-j)) (by positivity : 0 ≤ (j:ℝ))
  rw [Nat.add_sub_of_le hj] at k
  rw [Nat.cast_sub hj] at h k ⊢
  linarith only [h,k]

theorem smooth_iter {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv j f) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

theorem compact_iter {f : ℝ → ℝ} (hs : HasCompactSupport f) (j : ℕ) :
    HasCompactSupport (iteratedDeriv j f) :=
  HasCompactSupport.of_support_subset_isCompact hs
    ((subset_tsupport _).trans (support_iter _ j))

theorem nz_iter {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hn : f ≠ 0) (j : ℕ) : iteratedDeriv j f ≠ 0 := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [iteratedDeriv_succ]
    intro he
    have H := is_const_of_deriv_eq_zero (contDiff_infty_iff_deriv.mp (smooth_iter hf j)).1
      (fun x => congrFun he x)
    have hc : IsCompact (tsupport (iteratedDeriv j f)) := compact_iter hs j
    obtain ⟨y,hy⟩ := Set.nonempty_compl.mpr hc.ne_univ
    exact ih (funext fun x => (H x y).trans (image_eq_zero_of_notMem_tsupport hy))

theorem nz_N (hp : 0 < p) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hn : f ≠ 0) (j : ℕ) : 0 < N p f j := by
  refine lt_of_le_of_ne (show 0 ≤ N p f j from lpNorm_nonneg) fun he => ?_
  have h := (norm_zero hp hf hs j).mp he.symm
  rw [iter_norm] at h
  exact nz_iter hf hs hn j (funext fun x => abs_eq_zero.mp (congrFun h x))

theorem nz_energy (hp : 0 < p) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hn : f ≠ 0) (j : ℕ) : 0 < energy p (iteratedDeriv j f) := by
  rw [← norm_power hp hf]
  exact Real.rpow_pos_of_pos (nz_N hp hf hs hn j) _

/-- At p = 2 every adjacent triple is log-convex, so every chord lies
above the graph. Handle the zero function without taking its logarithm. -/
theorem order_two (hm : j < m) : Bound 2 j m := by
  intro f hf hs
  by_cases hn : f = 0
  · subst f
    simp [energy,zero_pow (show m ≠ 0 by omega),zero_pow (show m-j ≠ 0 by omega)]
  let E (k : ℕ) := energy 2 (iteratedDeriv k f)
  have he (k : ℕ) : 0 < E k := nz_energy (by norm_num) hf hs hn k
  have convex (k : ℕ) : 2*log (E (k+1)) ≤ log (E k) + log (E (k+2)) := by
    have u : E (k+1)^2 ≤ E k * E (k+2) := by
      unfold E
      rw [iteratedDeriv_succ,iteratedDeriv_succ (n := k+1),iteratedDeriv_succ]
      exact two _ (smooth_iter hf k) (compact_iter hs k)
    have t := Real.log_le_log (pow_pos (he _) _) u
    rw [Real.log_pow,Nat.cast_ofNat, Real.log_mul (he k).ne' (he (k+2)).ne'] at t
    exact t
  have ht := chord (fun k => log (E k)) convex hm.le
  have e0 : energy 2 f = E 0 := by simp [E]
  rw [e0]
  change E j ^ m ≤ E 0 ^ (m-j) * E m ^ j
  rw [← log_le_log_iff (pow_pos (he _) _) (mul_pos (pow_pos (he _) _) (pow_pos (he _) _)),
    log_pow,log_mul (pow_pos (he _) _).ne' (pow_pos (he _) _).ne',log_pow,log_pow]
  exact ht

theorem order_iff (hp : 1 ≤ p) (hj : 0 < j) (hm : j < m) : Bound p j m ↔ p = 2 :=
  ⟨must_be_two hp hj hm, fun he => he.symm ▸ order_two hm⟩

theorem norm_order (hp : 0 < p) (j m : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    N p f j ^ m ≤ N p f 0 ^ (m-j) * N p f m ^ j ↔
      energy p (iteratedDeriv j f) ^ m ≤ energy p f ^ (m-j) * energy p (iteratedDeriv m f) ^ j := by
  have hn (k : ℕ) : 0 ≤ N p f k := lpNorm_nonneg
  have h (k l : ℕ) : (N p f k ^ l)^p = energy p (iteratedDeriv k f)^l := by
    rw [← norm_power hp hf, ← Real.rpow_mul_natCast (hn _),
      ← Real.rpow_natCast (N p f k) l,← Real.rpow_mul (hn _),mul_comm]
  rw [← Real.rpow_le_rpow_iff (pow_nonneg (hn _) _)
      (mul_nonneg (pow_nonneg (hn _) _) (pow_nonneg (hn _) _)) hp,
    Real.mul_rpow (pow_nonneg (hn _) _) (pow_nonneg (hn _) _),h,h,h,iteratedDeriv_zero]

/-- Classification of all intermediate orders for equal exponents. -/
theorem every_order (hp : 1 ≤ p) (hj : 0 < j) (hm : j < m) :
    (∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      lpNorm (OMA.S_mo_449366_c2.D g j) (ENNReal.ofReal p) volume ^ m ≤
        lpNorm (OMA.S_mo_449366_c2.D g 0) (ENNReal.ofReal p) volume ^ (m-j) *
        lpNorm (OMA.S_mo_449366_c2.D g m) (ENNReal.ofReal p) volume ^ j) ↔ p = 2 := by
  have h0 : 0 < p := by linarith
  rw [← order_iff hp hj hm]
  exact ⟨fun h g hg hs => (norm_order h0 j m hg).mp (h g hg hs),
    fun h g hg hs => (norm_order h0 j m hg).mpr (h g hg hs)⟩

theorem violates (hp : 1 ≤ p) (hj : 0 < j) (hm : j < m) (hn : p ≠ 2) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ k, MemLp (OMA.S_mo_449366_c2.D f k) (ENNReal.ofReal p) volume ∧ 0 < N p f k) ∧
      N p f 0 ^ (m-j) * N p f m ^ j < N p f j ^ m := by
  have h := mt (every_order hp hj hm).mp hn
  push Not at h
  obtain ⟨f,hf,hs,hh⟩ := h
  have nz : f ≠ 0 := by
    intro he
    have H := (norm_order (by linarith : 0 < p) j m hf).not.mp hh.not_ge
    apply H
    subst f
    simp [energy,Real.zero_rpow (by linarith : p ≠ 0),zero_pow (show m ≠ 0 by omega),
      zero_pow (show m-j ≠ 0 by omega)]
  exact ⟨f,hf,hs,(fun k =>
    ⟨norm_mem hf hs k p, nz_N (by linarith) hf hs nz k⟩),hh⟩

end ExactMidpoint
