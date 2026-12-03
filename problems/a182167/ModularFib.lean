import Mathlib

namespace A182167

theorem cassini (R : Type*) [CommRing R] (n : ℕ) :
    (Nat.fib (n + 1) : R)^2 - (Nat.fib n : R) * (Nat.fib (n + 1) : R) -
      (Nat.fib n : R)^2 = (-1 : R)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n.succ + 1 = n + 2 by omega, Nat.fib_add_two, Nat.cast_add, pow_succ]
    linear_combination -ih

def stepMatrix (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; 1, 1]

theorem stepMatrix_pow (R : Type*) [CommRing R] (n : ℕ) :
    stepMatrix R ^ (n + 1) =
      !![(Nat.fib n : R), (Nat.fib (n + 1) : R);
        (Nat.fib (n + 1) : R), (Nat.fib (n + 2) : R)] := by
  induction n with
  | zero => simp [stepMatrix]
  | succ n ih =>
    rw [show n.succ + 1 = (n + 1) + 1 by omega, pow_succ, ih, stepMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two]

theorem det_sub_one_of_pow_prime_eq_one (p : ℕ) [Fact p.Prime]
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : M ^ p = 1) :
    (M - 1).det = 0 := by
  have hp : (M - 1) ^ p = 0 := by
    rw [sub_pow_char_of_commute (p := p) (Commute.one_right M), h, one_pow, sub_self]
  have hd := congrArg Matrix.det hp
  rw [Matrix.det_pow, Matrix.det_zero] at hd
  exact eq_zero_of_pow_eq_zero hd

theorem det_step_sub_one (R : Type*) [CommRing R] (n : ℕ) :
    (stepMatrix R ^ (n + 1) - 1).det =
      (-1 : R)^(n + 1) + 1 - ((Nat.fib n : R) + (Nat.fib (n + 2) : R)) := by
  have hdet : (stepMatrix R).det = -1 := by simp [stepMatrix, Matrix.det_fin_two]
  have hpow := Matrix.det_pow (stepMatrix R) (n + 1)
  rw [hdet, stepMatrix_pow, Matrix.det_fin_two] at hpow
  rw [stepMatrix_pow, Matrix.det_fin_two]
  simp [Matrix.sub_apply] at hpow ⊢
  linear_combination hpow

theorem int_det_step_sub_one_ne_zero {t : ℕ} (ht : 0 < t) :
    (stepMatrix ℤ ^ t - 1).det ≠ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  rw [det_step_sub_one]
  cases n with
  | zero => norm_num
  | succ n =>
    have htrace : 3 ≤ Nat.fib (n + 1) + Nat.fib (n + 1 + 2) := by
      have ha := Nat.fib_mono (show 1 ≤ n + 1 by omega)
      have hb := Nat.fib_mono (show 3 ≤ n + 1 + 2 by omega)
      change 1 ≤ _ at ha
      change 2 ≤ _ at hb
      omega
    have habs : |(-1 : ℤ) ^ (n + 1 + 1)| = 1 := by simp [abs_pow]
    have hle : (-1 : ℤ) ^ (n + 1 + 1) ≤ 1 := le_trans (le_abs_self _) habs.le
    omega

theorem dvd_int_det_of_sampled_period (p : ℕ) [Fact p.Prime] {t : ℕ}
    (ht : 0 < t) (h : (stepMatrix (ZMod p) ^ p) ^ t = 1) :
    (p : ℤ) ∣ (stepMatrix ℤ ^ t - 1).det := by
  have hp : (stepMatrix (ZMod p) ^ t) ^ p = 1 := by
    rwa [← pow_mul, Nat.mul_comm, pow_mul]
  have hzero := det_sub_one_of_pow_prime_eq_one p _ hp
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  rw [det_step_sub_one] at hzero ⊢
  simpa using hzero

theorem sampled_periods_grow (bound : ℕ) :
    ∃ cutoff : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], cutoff < p →
      ∀ t : ℕ, 0 < t → (stepMatrix (ZMod p) ^ p) ^ t = 1 → bound < t := by
  refine ⟨(Finset.range (bound + 1)).sup
    (fun t => (stepMatrix ℤ ^ t - 1).det.natAbs), ?_⟩
  intro p hp hlarge t ht hperiod
  by_contra! hsmall
  have hd := dvd_int_det_of_sampled_period p ht hperiod
  have hle : p ≤ (stepMatrix ℤ ^ t - 1).det.natAbs := by
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr (int_det_step_sub_one_ne_zero ht))
      (by simpa using Int.natAbs_dvd_natAbs.mpr hd)
  have hsup := Finset.le_sup
    (f := fun t => (stepMatrix ℤ ^ t - 1).det.natAbs)
    (Finset.mem_range.mpr (show t < bound + 1 by omega))
  omega

end A182167
