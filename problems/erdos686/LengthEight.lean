import Mathlib

namespace Erdos686LengthEight

private def product (t : ℤ) := t * ((t+6)*(t+10)*(t+12))
private def squareRoot (t : ℤ) := t^2 + 14*t + 28
private def deficit (t : ℤ) := 64*t + 784

private theorem product_eq (t : ℤ) :
    product t = squareRoot t ^ 2 - deficit t := by
  unfold product squareRoot deficit
  ring

private theorem choose_eight (n : ℕ) (hn : 8 ≤ n) :
    40320 * (n.choose 8 : ℤ) = product ((n : ℤ)*((n : ℤ)-7)) := by
  have h := congrArg (fun m : ℕ => (m : ℤ)) (Nat.descFactorial_eq_factorial_mul_choose n 8)
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.cast_mul,
    Nat.cast_sub (show 7 ≤ n by omega), Nat.cast_sub (show 6 ≤ n by omega),
    Nat.cast_sub (show 5 ≤ n by omega), Nat.cast_sub (show 4 ≤ n by omega),
    Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 1 ≤ n by omega), Nat.sub_zero] at h
  norm_num [Nat.factorial] at h
  unfold product
  linear_combination -h

private theorem gap_bound {t s m : ℤ} (hm : 2 ≤ m) (ht : 32*m ≤ t)
    (hs : 0 ≤ s) (h : product s = m^2 * product t) : False := by
  have ht0 : 0 ≤ t := by omega
  have hms : s ≤ m^2*t := by
    by_contra! hlt
    have hm2 : 0 ≤ m^2-1 := by nlinarith
    have ts : t ≤ s := by nlinarith [mul_nonneg hm2 ht0]
    have htail : (t+6)*(t+10)*(t+12) ≤ (s+6)*(s+10)*(s+12) := by
      gcongr
    have hpos : 0 < (t+6)*(t+10)*(t+12) := by positivity
    have hlt' := mul_lt_mul_of_pos_right hlt hpos
    have hle' := mul_le_mul_of_nonneg_left htail hs
    unfold product at h
    linarith [show m^2*(t*((t+6)*(t+10)*(t+12))) =
      (m^2*t)*((t+6)*(t+10)*(t+12)) by ring]
  let X := m * squareRoot t
  let Y := squareRoot s
  have hX : 0 ≤ X := by
    dsimp [X, squareRoot]
    positivity
  have hY : 0 ≤ Y := by
    dsimp [Y, squareRoot]
    positivity
  have hdiff : X^2 - Y^2 = m^2 * deficit t - deficit s := by
    rw [product_eq s, product_eq t] at h
    dsimp [X, Y]
    linear_combination -h
  have hdiffpos : 0 < X^2 - Y^2 := by
    rw [hdiff]
    unfold deficit
    nlinarith [show 1 < m^2 by nlinarith]
  have hYlt : Y < X := by
    by_contra! hge
    nlinarith [mul_nonneg (sub_nonneg.mpr hge) (show 0 ≤ Y+X by omega)]
  have hgap : 2*X-1 ≤ X^2-Y^2 := by
    have H := mul_nonneg (show 0 ≤ X-1-Y by omega) (show 0 ≤ X-1+Y by omega)
    nlinarith
  have hsmall : m^2 * deficit t < 2*X-1 := by
    have ha := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 2*m*t by positivity)
    have hb := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 28*m by positivity)
    dsimp [X, squareRoot, deficit]
    nlinarith [sq_nonneg m]
  have : 0 ≤ deficit s := by unfold deficit; omega
  linarith

/-- At length eight, any square-ratio solution has a small smaller index. -/
theorem smaller_index_bound {a b m : ℕ} (ha : 8 ≤ a) (hb : 8 ≤ b) (hm : 2 ≤ m)
    (eq : b.choose 8 = m^2 * a.choose 8) :
    (a : ℤ)*((a : ℤ)-7) < 32*m := by
  by_contra! ht
  have hmZ : (2 : ℤ) ≤ m := by exact_mod_cast hm
  have hbZ : (8 : ℤ) ≤ b := by exact_mod_cast hb
  have eqZ : (b.choose 8 : ℤ) = (m : ℤ)^2 * (a.choose 8 : ℤ) := by exact_mod_cast eq
  apply gap_bound hmZ ht (mul_nonneg (by omega : 0 ≤ (b : ℤ)) (by omega : 0 ≤ (b : ℤ)-7))
  linear_combination 40320*eqZ - choose_eight b hb + (m : ℤ)^2 * choose_eight a ha

/-- Both ratios 4 and 25 are impossible at length eight. -/
theorem choose_eight_ne_square_mul {a b m : ℕ} (ha : 8 ≤ a) (hb : 8 ≤ b)
    (hm : m = 2 ∨ m = 5) : b.choose 8 ≠ m^2 * a.choose 8 := by
  intro eq
  have hmlo : 2 ≤ m := by omega
  have hmhi : m ≤ 5 := by omega
  have h := smaller_index_bound ha hb hmlo eq
  have hmZ : (m : ℤ) ≤ 5 := by exact_mod_cast hmhi
  have hale : a ≤ 16 := by
    by_contra! hgt
    have haZ : (17 : ℤ) ≤ a := by exact_mod_cast hgt
    nlinarith [mul_nonneg (show 0 ≤ (a : ℤ)-17 by omega)
      (show 0 ≤ (a : ℤ)+10 by omega)]
  have hr : m^2 * a.choose 8 ≤ 25 * (16 : ℕ).choose 8 := by
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hmhi _) (Nat.choose_le_choose 8 hale)
  have hblt : b < 23 := by
    by_contra! hbge
    have hbchoose := Nat.choose_le_choose 8 hbge
    rw [eq] at hbchoose
    exact (by decide : ¬ (23 : ℕ).choose 8 ≤ 25 * (16 : ℕ).choose 8)
      (hbchoose.trans hr)
  have hfinite : ∀ a : Fin 17, ∀ b : Fin 23, 8 ≤ a.val → 8 ≤ b.val →
      b.val.choose 8 ≠ 4*a.val.choose 8 ∧ b.val.choose 8 ≠ 25*a.val.choose 8 := by decide
  obtain ⟨h4, h25⟩ := hfinite ⟨a, by omega⟩ ⟨b, hblt⟩ ha hb
  rcases hm with rfl | rfl
  · exact h4 eq
  · exact h25 eq

#print axioms choose_eight_ne_square_mul

end Erdos686LengthEight
