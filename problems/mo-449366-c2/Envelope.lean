import Orders

/-!
Fit a single positive function with convex logarithm through the norm
of every derivative, with the exponent fixed. On the real line this
works for every nonzero smooth compact input precisely at p = 2.
-/

open MeasureTheory Set Real Filter
open scoped ContDiff Topology
noncomputable section
namespace ExactMidpoint

def slope (u : ℕ → ℝ) (i : ℕ) := u (i+1)-u i

def line (u : ℕ → ℝ) (i : ℕ) (x : ℝ) := u i + (x-i)*slope u i

def envelope (u : ℕ → ℝ) (x : ℝ) := ⨆ i : ℕ, line u i x

variable {u : ℕ → ℝ}

theorem minorant (hu : Monotone (slope u)) (i j : ℕ) : line u i j ≤ u j := by
  rcases le_total i j with hij|hji
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
    induction k with
    | zero => simp [line]
    | succ k ih =>
      have h := hu (Nat.le_add_right i k)
      unfold line at *
      rw [← Nat.add_assoc, Nat.cast_succ]
      change slope u i ≤ u (i+k+1)-u (i+k) at h
      linarith only [h,ih (Nat.le_add_right i k)]
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hji
    have d (r : ℕ) (hr : r ≤ k) :
        u (j+r) - u j ≤ r * slope u (j+k) := by
      induction r with
      | zero => simp
      | succ r ih =>
        have hr' := Nat.le_of_succ_le hr
        have h : u (j+r+1) - u (j+r) ≤ slope u (j+k) := hu (Nat.add_le_add_left hr' j)
        rw [← Nat.add_assoc,Nat.cast_succ]
        linarith only [h,ih hr']
    unfold line
    rw [Nat.cast_add]
    linarith only [d k le_rfl]

theorem bounded (hu : Monotone (slope u)) (x : ℝ) : BddAbove (range (fun i => line u i x)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt x
  refine ⟨u m + (x-m)*slope u 0,?_⟩
  rintro _ ⟨i,rfl⟩
  have hi := minorant hu i m
  have h := mul_le_mul_of_nonpos_left (hu (Nat.zero_le i)) (sub_nonpos.mpr hm.le)
  unfold line at *
  linarith only [hi,h]

theorem through (hu : Monotone (slope u)) (n : ℕ) : envelope u n = u n := by
  refine le_antisymm (ciSup_le fun i => minorant hu i n) ?_
  have h := le_ciSup (bounded hu (n:ℝ)) n
  exact (show u n = line u n n by simp [line]).trans_le h

theorem convex_envelope (hu : Monotone (slope u)) (v : ℝ) :
    ConvexOn ℝ univ (fun t => envelope u (v-t)) := by
  refine ⟨convex_univ,?_⟩
  intro t _ r _ α β hα hβ he
  simp only [smul_eq_mul]
  apply ciSup_le
  intro i
  have ht : line u i (v-t) ≤ envelope u (v-t) := le_ciSup (bounded hu (v-t)) i
  have hr : line u i (v-r) ≤ envelope u (v-r) := le_ciSup (bounded hu (v-r)) i
  refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left ht hα)
    (mul_le_mul_of_nonneg_left hr hβ))
  unfold line
  linear_combination ((i-v)*slope u i - u i)*he

def Simultaneous (p v : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ F : ℝ → ℝ, (∀ t, 0 < F t) ∧ ConvexOn ℝ univ (fun t => log (F t)) ∧
    ∀ j : ℕ, F (v-j) = N p f j

theorem single_profile (v : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (hn : f ≠ 0) : Simultaneous 2 v f := by
  let u := fun j => log (N 2 f j)
  have he (j : ℕ) := nz_N (by norm_num : (0:ℝ) < 2) hf hs hn j
  have hc : Monotone (slope u) := by
    apply ordered_slopes
    intro i
    have H := two _ (smooth_iter hf i) (compact_iter hs i)
    rw [← iteratedDeriv_succ,← iteratedDeriv_succ] at H
    have hz (k : ℕ) : energy 2 (iteratedDeriv k f) = N 2 f k ^ 2 := by
      rw [← norm_power (by norm_num) hf,Real.rpow_two]
    rw [hz,hz,hz] at H
    have t := Real.log_le_log (pow_pos (pow_pos (he _) _) _) H
    rw [Real.log_mul (pow_pos (he _) _).ne' (pow_pos (he _) _).ne'] at t
    simp only [log_pow, Nat.cast_ofNat] at t
    unfold u
    linarith only [t]
  refine ⟨fun t => exp (envelope u (v-t)), fun t => exp_pos _, ?_, ?_⟩
  · simp only [log_exp]
    exact convex_envelope hc v
  · intro j
    simp only [sub_sub_cancel,through hc]
    exact exp_log (he j)

theorem simultaneous_iff {p : ℝ} (hp : 1 ≤ p) (v : ℝ) :
    (∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → f ≠ 0 → Simultaneous p v f)
      ↔ p = 2 := by
  constructor
  · intro h
    apply (profiles hp (fun _ => v)).mp
    intro f hf hs _ h0 _ _
    have hn : f ≠ 0 := by
      intro he
      apply h0.ne'
      rw [norm_zero (by linarith) hf hs 0, iter_norm,iteratedDeriv_zero,he]
      funext x
      simp
    obtain ⟨F,hF,hc,hj⟩ := h f hf hs hn
    exact ⟨univ,F,mem_univ _,mem_univ _,mem_univ _,(fun t _ => hF t), hc,
      by simpa using hj 0,by simpa using hj 1,by simpa using hj 2⟩
  · intro h
    subst p
    exact fun _ => single_profile v

end ExactMidpoint
