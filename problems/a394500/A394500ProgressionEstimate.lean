import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic

namespace A394500

/-- Chebyshev's theta sum restricted to one residue class. -/
noncomputable def thetaAP (m a : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p => p ≡ a [MOD m]), Real.log p

theorem prime_of_thetaAP_pos {m a : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hθ : 0 < thetaAP m a x) :
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD m] ∧ (p : ℝ) ≤ x := by
  classical
  by_contra! hnone
  have hempty : (Nat.primesLE ⌊x⌋₊).filter (fun p => p ≡ a [MOD m]) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp, hm⟩ := Finset.mem_filter.mp hp
    obtain ⟨hfloor, hprime⟩ := Nat.mem_primesLE.mp hp
    exact not_lt_of_ge ((Nat.le_floor_iff hx).mp hfloor) (hnone p hprime hm)
  simp [thetaAP, hempty] at hθ

/-- Converting a real zero's power contribution into its normalized exponential bound. -/
theorem zero_contribution_le {x β c : ℝ} (hx : 1 ≤ x) (hβ : β ≤ 1 - c) :
    x ^ β / x ≤ Real.exp (-c * Real.log x) := by
  have hxpos : 0 < x := by linarith
  rw [Real.rpow_def_of_pos hxpos, ← Real.exp_log hxpos, ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  rw [Real.log_exp]
  have hlog := Real.log_nonneg hx
  have hmul := mul_le_mul_of_nonneg_right hβ hlog
  nlinarith

/-- The arithmetic in Campbell's Lemma 3.4, with the progression and zero estimates explicit. -/
theorem prime_of_progression_estimate {q a : ℕ} {x e : ℝ}
    (hq : q.Prime) (hx : 1 ≤ x)
    (he : e ≤ Real.exp (-(40 / (Real.sqrt q * (Real.log q) ^ 2)) * Real.log x))
    (hθ : let R : ℝ := 9.645908801
          let u := Real.sqrt (Real.log x / R)
          let φ : ℝ := Nat.totient (q ^ 2)
          x / φ - 1.012 * x * e / φ - 1.4579 * x * u * Real.exp (-u)
            - 1.001 * Real.sqrt x < thetaAP (q ^ 2) a x)
    (herr : let R : ℝ := 9.645908801
            let u := Real.sqrt (Real.log x / R)
            let φ : ℝ := (q : ℝ) * (q - 1 : ℝ)
            1.012 * Real.exp (-(40 / (Real.sqrt q * (Real.log q) ^ 2)) * Real.log x)
              + 1.4579 * φ * u * Real.exp (-u) + 1.001 * φ / Real.sqrt x < 1) :
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q ^ 2] ∧ (p : ℝ) ≤ x := by
  have hφ : (Nat.totient (q ^ 2) : ℝ) = (q : ℝ) * (q - 1 : ℝ) := by
    rw [Nat.totient_prime_pow_succ hq 1, pow_one, Nat.cast_mul,
      Nat.cast_sub hq.one_lt.le, Nat.cast_one]
  let φ : ℝ := (q : ℝ) * (q - 1 : ℝ)
  let u := Real.sqrt (Real.log x / 9.645908801)
  have hφpos : 0 < φ := by
    dsimp [φ]
    have hq' : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
    positivity
  have hxpos : 0 < x := by linarith
  have hsqrt : 0 < Real.sqrt x := Real.sqrt_pos.2 hxpos
  have hsquare : Real.sqrt x ^ 2 = x := Real.sq_sqrt hxpos.le
  change _ < 1 at herr
  have herr' : 1.012 * e + 1.4579 * φ * u * Real.exp (-u) +
      1.001 * φ / Real.sqrt x < 1 := by
    have hmul := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 1.012)
    dsimp [φ, u]
    linarith
  have hpos : 0 < x / φ *
      (1 - (1.012 * e + 1.4579 * φ * u * Real.exp (-u) +
        1.001 * φ / Real.sqrt x)) :=
    mul_pos (div_pos hxpos hφpos) (sub_pos.mpr herr')
  have heq : x / φ *
      (1 - (1.012 * e + 1.4579 * φ * u * Real.exp (-u) +
        1.001 * φ / Real.sqrt x)) =
      x / φ - 1.012 * x * e / φ - 1.4579 * x * u * Real.exp (-u)
        - 1.001 * Real.sqrt x := by
    field_simp [hφpos.ne', hsqrt.ne']
    linear_combination (1.001 * φ) * hsquare
  rw [heq] at hpos
  dsimp only at hθ
  rw [hφ] at hθ
  exact prime_of_thetaAP_pos hxpos.le (hpos.trans hθ)

/-- A prime found at or below the earlier primorial lies strictly below it. -/
theorem prime_lt_primorial_of_le {p q : ℕ} (hq : 5 ≤ q) (hp : p.Prime)
    (hle : p ≤ primorial (q - 1)) : p < primorial (q - 1) := by
  apply lt_of_le_of_ne hle
  intro heq
  have hd : 2 ∣ p := heq ▸ (Nat.prime_two.dvd_primorial_iff.mpr (by omega))
  have hp2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
  have hmono : primorial 3 ≤ primorial (q - 1) := primorial_mono (by omega)
  have h6 : primorial 3 = 6 := by decide
  omega

#print axioms prime_lt_primorial_of_le

#print axioms prime_of_progression_estimate
#print axioms zero_contribution_le

end A394500
