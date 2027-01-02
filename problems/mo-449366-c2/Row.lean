import Tent

/-!
Arbitrarily many alternating smooth tents, with first derivatives
overlapping only over unit intervals. Subtracting the left boundary
bump before each recursion accounts for the exact cancellations in
the second derivative.
-/

open MeasureTheory Set Real TwoPeaks
open scoped ContDiff
namespace SharpL1
noncomputable section

def row (L : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n+1 => fun x => tent L x - row L n (x-2*L)

variable {L : ℝ}

theorem row_smooth (L : ℝ) (n : ℕ) : ContDiff ℝ ∞ (row L n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih =>
    rw [row]
    exact (tent_smooth _).sub (ih.comp (contDiff_id.sub contDiff_const))

theorem row_compact (hl : 1 ≤ L) (n : ℕ) : HasCompactSupport (row L n) := by
  induction n with
  | zero =>
    apply HasCompactSupport.of_support_subset_isCompact (K := ∅) isCompact_empty
    simp [row]
  | succ n ih =>
    rw [row]
    exact (tent_compact hl).sub (ih.comp_homeomorph (Homeomorph.subRight (2*L)))

theorem first (L : ℝ) (n : ℕ) :
    deriv (row L (n+1)) = fun x => grad L x - deriv (row L n) (x-2*L) := by
  rw [row, ← grad_eq]
  funext x
  exact ((((contDiff_infty_iff_deriv.mp (tent_smooth L)).1 x).hasDerivAt).sub
    (shift_deriv _ (contDiff_infty_iff_deriv.mp (row_smooth L n)).1 _ x)).deriv

theorem second (L : ℝ) (n : ℕ) :
    deriv (deriv (row L (n+1))) =
      fun x => bend L x - deriv (deriv (row L n)) (x-2*L) := by
  rw [first, ← bend_eq]
  funext x
  have hc := (contDiff_infty_iff_deriv.mp (tent_smooth L)).2
  rw [grad_eq] at hc
  have hd := (contDiff_infty_iff_deriv.mp (row_smooth L n)).2
  exact ((((contDiff_infty_iff_deriv.mp hc).1 x).hasDerivAt).sub
    (shift_deriv _ (contDiff_infty_iff_deriv.mp hd).1 _ x)).deriv

theorem row_left (hl : 1 ≤ L) (n : ℕ) {x : ℝ} (hx : x ≤ 0) : deriv (row L n) x = 0 := by
  induction n generalizing x with
  | zero => simp [row]
  | succ n ih =>
    simp only [first, grad_left hl hx, ih (show x-2*L ≤ 0 by linarith), sub_zero]

theorem mass_translate (g : ℝ → ℝ) (t : ℝ) : mass (fun x => g (x-t)) = mass g :=
  integral_sub_right_eq_self (fun x => |g x|) t

theorem mass_sub {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    mass (fun x => f x - g x) ≤ mass f + mass g := by
  unfold mass
  rw [← integral_add hf.abs hg.abs]
  exact integral_mono (hf.sub hg).abs (hf.abs.add hg.abs) (fun x => abs_sub _ _)

theorem row_upper (hl : 1 ≤ L) (n : ℕ) : mass (row L n) ≤ n * (L * (L + 10)) := by
  induction n with
  | zero => simp [row,mass]
  | succ n ih =>
    have h := mass_sub ((tent_smooth L).continuous.integrable_of_hasCompactSupport
      (tent_compact hl)) (((row_smooth L n).continuous.integrable_of_hasCompactSupport
        (row_compact hl n)).comp_sub_right (2*L))
    rw [mass_translate] at h
    rw [row, Nat.cast_succ]
    refine h.trans ?_
    linarith only [tent_upper hl,ih]

theorem row_slope_cont (L : ℝ) (n : ℕ) : Continuous (deriv (row L n)) :=
  (contDiff_infty_iff_deriv.mp (row_smooth L n)).2.continuous

theorem row_slope_int (hl : 1 ≤ L) (n : ℕ) : Integrable (deriv (row L n)) :=
  (row_slope_cont L n).integrable_of_hasCompactSupport (row_compact hl n).deriv

theorem row_curve_int (hl : 1 ≤ L) (n : ℕ) : Integrable (deriv (deriv (row L n))) :=
  (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp
    (row_smooth L n)).2).2.continuous.integrable_of_hasCompactSupport
      (row_compact hl n).deriv.deriv

theorem curvature_aux (hl : 1 ≤ L) (n : ℕ) :
    mass (fun x => deriv (deriv (row L n)) x - bump 0 x) ≤ 2*n + 1 := by
  induction n with
  | zero =>
    have h := bump_at_origin.2
    simpa [row,mass] using h.le
  | succ n ih =>
    let f := fun x => deriv (deriv (row L n)) x - bump 0 x
    have hi : Integrable f := (row_curve_int hl n).sub bump_at_origin.1
    have e : (fun x => deriv (deriv (row L (n+1))) x - bump 0 x) =
        (fun x => -2 * bump L x - f (x-2*L)) := by
      funext x
      simp only [second, f, bend, bump, sub_zero]
      ring
    have hu := mass_sub ((bump_shift L).1.const_mul (-2)) (hi.comp_sub_right (2*L))
    have ht : mass (fun x => -2 * bump L x) = 2 := by
      unfold mass
      simp only [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      rw [integral_const_mul, show (∫ x, |bump L x|) = 1 from (bump_shift L).2, mul_one]
    rw [mass_translate,ht] at hu
    rw [e,Nat.cast_succ]
    refine hu.trans ?_
    change mass f ≤ _ at ih
    linarith

theorem curvature (hl : 1 ≤ L) (n : ℕ) : mass (deriv (deriv (row L n))) ≤ 2*n + 2 := by
  have h := mass_sub ((row_curve_int hl n).sub bump_at_origin.1) bump_at_origin.1.neg
  have e : (fun x => (deriv (deriv (row L n)) - bump 0) x - (-bump 0) x) =
      deriv (deriv (row L n)) := by
    funext x
    simp
  rw [e] at h
  have h' : mass (-bump 0) = 1 := by simpa [mass] using bump_at_origin.2
  rw [h'] at h
  refine h.trans ?_
  have h0 : mass (deriv (deriv (row L n)) - bump 0) ≤ 2*n+1 := curvature_aux hl n
  linarith

theorem row_slope (hl : 1 ≤ L) (n : ℕ) :
    n * (2*L-5) ≤ mass (deriv (row L n)) := by
  induction n with
  | zero => simp [row,mass]
  | succ n ih =>
    let J := Ioc (2*L) (2*L+1)
    let p : ℝ → ℝ := J.indicator 1
    have hp : Integrable p := by
      have h : IntegrableOn (1 : ℝ → ℝ) J :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : 2*L ≤ 2*L+1)).mp
          (continuous_const.intervalIntegrable _ _)
      exact h.integrable_indicator measurableSet_Ioc
    have inP : (∫ x, p x) = 1 := by
      unfold p J
      rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc, max_eq_left (by linarith)]
      ring
    let r : ℝ → ℝ := fun x => deriv (row L n) (x-2*L)
    have ir : Integrable r := (row_slope_int hl n).comp_sub_right (2*L)
    have ig : Integrable (grad L) :=
      (grad_cont L).integrable_of_hasCompactSupport (grad_compact hl)
    have step (x : ℝ) :
        |grad L x| + |r x| ≤ |deriv (row L (n+1)) x| + 2 * p x := by
      rw [first]
      change |grad L x| + |r x| ≤ |grad L x - r x| + 2 * p x
      by_cases hj : x ∈ J
      · have hv : p x = 1 := indicator_of_mem hj _
        have hb := (grad_tail hl hj.1.le).1
        have h : |r x| ≤ |grad L x| + |grad L x - r x| := by
          simpa using (abs_sub (grad L x) (grad L x - r x))
        linarith
      · have hv : p x = 0 := indicator_of_notMem hj _
        rw [hv,mul_zero,add_zero]
        rcases le_or_gt x (2*L) with h|h
        · have hz : r x = 0 := row_left hl n (sub_nonpos.mpr h)
          simp [hz]
        · have hz := (grad_tail hl h.le).2 (le_of_not_gt fun hu => hj ⟨h,hu.le⟩)
          simp [hz]
    have H := integral_mono (ig.abs.add ir.abs)
      ((row_slope_int hl (n+1)).abs.add (hp.const_mul 2)) step
    rw [integral_add' ig.abs ir.abs,integral_add' (row_slope_int hl (n+1)).abs (hp.const_mul 2),
      integral_const_mul,inP] at H
    change mass (grad L) + mass r ≤ mass (deriv (row L (n+1))) + 2 * 1 at H
    have he : mass r = mass (deriv (row L n)) := mass_translate _ _
    rw [he] at H
    rw [Nat.cast_succ]
    linarith only [ih,H,grad_lower hl]

/-- Take the number of peaks and their half-width equal to n.
This gives an explicit distance from the sharp squared constant. -/
theorem near {n : ℕ} (hn : 16 ≤ n) :
    (2-32/(n:ℝ)) * mass (row n n) * mass (deriv (deriv (row n n))) <
      mass (deriv (row n n)) ^ 2 := by
  have h : (16:ℝ) ≤ n := by exact_mod_cast hn
  have l : (1:ℝ) ≤ n := by linarith
  have p : 0 < (n:ℝ) := by linarith
  have z : (0:ℝ) ≤ 2-32/(n:ℝ) := sub_nonneg.mpr ((div_le_iff₀ p).mpr (by linarith))
  have s := row_slope l n
  have w := mul_le_mul (mul_le_mul_of_nonneg_left (row_upper l n) z) (curvature l n)
    (mass_nonneg _) (by positivity)
  refine w.trans_lt (lt_of_lt_of_le ?_ (pow_le_pow_left₀
    (mul_nonneg p.le (by linarith)) s 2))
  have u : (2-32/(n:ℝ)) * (n * ((n:ℝ) * (n + 10))) * (2*n+2) +
      (689*(n:ℝ)^2 + 640*n) = ((n:ℝ) * (2*n-5))^2 := by
    field_simp
    ring
  exact lt_of_lt_of_eq (lt_add_of_pos_right _ (by positivity)) u

theorem row_two : row 100 2 = peaks := by
  funext x
  simp only [row, tent, peaks, sub_zero]
  rw [show (2:ℝ)*100=200 by norm_num, show x-(200:ℝ)-100=x-300 by ring,
    show x-(200:ℝ)-200=x-400 by ring]
  ring

/-- The factor 2 cannot be lowered, even with smooth compact inputs. -/
theorem sharp (C : ℝ) (hC : C < 2) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      C * mass f * mass (deriv (deriv f)) < mass (deriv f) ^ 2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (16:ℝ) (32 / (2-C)))
  have hh : (16:ℝ) < n := (le_max_left _ _).trans_lt hn
  have p : 0 < (n:ℝ) := by linarith
  have l : (1:ℝ) ≤ n := by linarith
  have k := (div_lt_iff₀ (sub_pos.mpr hC)).mp ((le_max_right _ _).trans_lt hn)
  have hc : C ≤ (2:ℝ) - 32/n := le_sub_comm.mpr ((div_le_iff₀ p).mpr (by linarith))
  have m : (16:ℕ) ≤ n := by exact_mod_cast hh.le
  exact ⟨row n n, row_smooth _ _,row_compact l _,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (mass_nonneg _)) (mass_nonneg _)) (near m)⟩

/-- Complete classification for the squared L¹ inequality on the line. -/
theorem iff_bound (C : ℝ) :
    (∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      mass (deriv f) ^ 2 ≤ C * mass f * mass (deriv (deriv f))) ↔ 2 ≤ C := by
  constructor
  · intro h
    by_contra! hC
    obtain ⟨f,hf,hs,hh⟩ := sharp C hC
    exact (h f hf hs).not_gt hh
  · intro h f hf hs
    exact (upper_compact hf hs).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (mass_nonneg _)) (mass_nonneg _))

end
end SharpL1
