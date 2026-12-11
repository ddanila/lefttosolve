import Mathlib

namespace Erdos686LengthSix

private def product (t : ℤ) := t * ((t+16)*(t+24))
private def squareRoot (w : ℤ) := 2*w^3-35*w
private def deficit (w : ℤ) := 189*w^2+900

private theorem product_eq (w : ℤ) :
    4 * product (w^2-25) = squareRoot w ^ 2 - deficit w := by
  unfold product squareRoot deficit
  ring

private theorem choose_six (n : ℕ) (hn : 6 ≤ n) :
    46080 * (n.choose 6 : ℤ) = product ((2*(n : ℤ)-5)^2-25) := by
  have h := congrArg (fun m : ℕ => (m : ℤ)) (Nat.descFactorial_eq_factorial_mul_choose n 6)
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.cast_mul,
    Nat.cast_sub (show 5 ≤ n by omega), Nat.cast_sub (show 4 ≤ n by omega),
    Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 1 ≤ n by omega), Nat.sub_zero] at h
  norm_num [Nat.factorial] at h
  unfold product
  linear_combination -64*h

private theorem gap_bound {w v m : ℤ} (hm : 2 ≤ m) (hw : 50*m ≤ w)
    (hv : 7 ≤ v) (h : product (v^2-25) = m^2 * product (w^2-25)) : False := by
  let t := w^2-25
  let s := v^2-25
  have hw100 : 100 ≤ w := by omega
  have ht0 : 0 ≤ t := by dsimp [t]; nlinarith
  have hs0 : 0 ≤ s := by dsimp [s]; nlinarith
  have hm2 : 1 < m^2 := by nlinarith
  have hms : s ≤ m^2*t := by
    by_contra! hlt
    have ts : t ≤ s := by
      nlinarith [mul_nonneg (show 0 ≤ m^2-1 by omega) ht0]
    have htail : (t+16)*(t+24) ≤ (s+16)*(s+24) := by gcongr
    have hpos : 0 < (t+16)*(t+24) := by positivity
    have hlt' := mul_lt_mul_of_pos_right hlt hpos
    have hle' := mul_le_mul_of_nonneg_left htail hs0
    change product s = m^2 * product t at h
    unfold product at h
    linarith [show m^2*(t*((t+16)*(t+24))) = (m^2*t)*((t+16)*(t+24)) by ring]
  let X := m * squareRoot w
  let Y := squareRoot v
  have hX : 0 ≤ X := by
    have hpos : 0 ≤ 2*w^2-35 := by nlinarith
    dsimp [X, squareRoot]
    nlinarith [mul_nonneg (show 0 ≤ m*w by positivity) hpos]
  have hY : 0 ≤ Y := by
    have hpos : 0 ≤ 2*v^2-35 := by nlinarith
    dsimp [Y, squareRoot]
    nlinarith [mul_nonneg (show 0 ≤ v by omega) hpos]
  have hdiff : X^2 - Y^2 = m^2 * deficit w - deficit v := by
    have he : 4 * product (v^2-25) = m^2 * (4 * product (w^2-25)) := by
      linear_combination 4*h
    rw [product_eq v, product_eq w] at he
    dsimp [X, Y]
    linear_combination -he
  have hdiffpos : 0 < X^2 - Y^2 := by
    rw [hdiff]
    dsimp [s, t] at hms
    unfold deficit
    nlinarith
  have hYlt : Y < X := by
    by_contra! hge
    nlinarith [mul_nonneg (sub_nonneg.mpr hge) (show 0 ≤ Y+X by omega)]
  have hgap : 2*X-1 ≤ X^2-Y^2 := by
    nlinarith [mul_nonneg (show 0 ≤ X-1-Y by omega) (show 0 ≤ X-1+Y by omega)]
  have hsmall : m^2 * deficit w < 2*X-1 := by
    have ha := mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ 4*m*w^2 by positivity)
    have hmw : 200 ≤ m*w := by nlinarith [mul_nonneg (show 0 ≤ m-2 by omega) (show 0 ≤ w-100 by omega)]
    have hb := mul_nonneg (show 0 ≤ 10*(m*w)-70 by omega) (show 0 ≤ m*w by positivity)
    have hc := mul_nonneg (show 0 ≤ w^2-901 by nlinarith) (sq_nonneg m)
    dsimp [X, squareRoot, deficit]
    nlinarith
  have : 0 ≤ deficit v := by unfold deficit; positivity
  linarith

/-- At length six, any square-ratio solution bounds the smaller midpoint. -/
theorem smaller_index_bound {a b m : ℕ} (ha : 6 ≤ a) (hb : 6 ≤ b) (hm : 2 ≤ m)
    (eq : b.choose 6 = m^2 * a.choose 6) : 2*(a : ℤ)-5 < 50*m := by
  by_contra! ht
  have hmZ : (2 : ℤ) ≤ m := by exact_mod_cast hm
  have hbZ : (6 : ℤ) ≤ b := by exact_mod_cast hb
  have eqZ : (b.choose 6 : ℤ) = (m : ℤ)^2 * (a.choose 6 : ℤ) := by exact_mod_cast eq
  apply gap_bound hmZ ht (show 7 ≤ 2*(b : ℤ)-5 by omega)
  linear_combination 46080*eqZ - choose_six b hb + (m : ℤ)^2 * choose_six a ha

private def brackets2 : Array ℕ := #[
  0, 0, 0, 0, 0, 0, 6, 7, 9, 10, 11, 13, 14, 15, 16, 18,
  19, 20, 21, 23, 24, 25, 27, 28, 29, 30, 32, 33, 34, 35, 37, 38,
  39, 40, 42, 43, 44, 45, 47, 48, 49, 50, 52, 53, 54, 56, 57, 58,
  59, 61, 62, 63, 64, 66, 67, 68, 69, 71, 72, 73, 74, 76, 77, 78,
  79, 81, 82, 83, 85, 86, 87, 88, 90, 91, 92, 93, 95, 96, 97, 98,
  100, 101, 102, 103, 105, 106, 107, 108, 110, 111, 112, 113, 115, 116, 117, 119,
  120, 121, 122, 124, 125, 126, 127, 129, 130, 131, 132, 134, 135, 136, 137, 139,
  140, 141, 142, 144, 145, 146, 148, 149, 150, 151, 153, 154, 155, 156, 158, 159]

private def brackets5 : Array ℕ := #[
  0, 0, 0, 0, 0, 0, 7, 9, 11, 13, 15, 16, 18, 20, 22, 23,
  25, 27, 28, 30, 32, 34, 35, 37, 39, 40, 42, 44, 46, 47, 49, 51,
  52, 54, 56, 58, 59, 61, 63, 64, 66, 68, 70, 71, 73, 75, 76, 78,
  80, 81, 83, 85, 87, 88, 90, 92, 93, 95, 97, 99, 100, 102, 104, 105,
  107, 109, 111, 112, 114, 116, 117, 119, 121, 123, 124, 126, 128, 129, 131, 133,
  135, 136, 138, 140, 141, 143, 145, 146, 148, 150, 152, 153, 155, 157, 158, 160,
  162, 164, 165, 167, 169, 170, 172, 174, 176, 177, 179, 181, 182, 184, 186, 188,
  189, 191, 193, 194, 196, 198, 199, 201, 203, 205, 206, 208, 210, 211, 213, 215]


set_option maxHeartbeats 0 in
private theorem bracket_certificate (a : Fin 128) :
    6 ≤ a.val → a.val ≠ 7 →
      (brackets2[a.val]!.choose 6 < 4*a.val.choose 6 ∧
        4*a.val.choose 6 < (brackets2[a.val]!+1).choose 6) ∧
      (brackets5[a.val]!.choose 6 < 25*a.val.choose 6 ∧
        25*a.val.choose 6 < (brackets5[a.val]!+1).choose 6) := by
  revert a
  decide +kernel

private theorem misses_between {target b c : ℕ} (hlo : c.choose 6 < target)
    (hhi : target < (c+1).choose 6) : b.choose 6 ≠ target := by
  intro eq
  by_cases h : b ≤ c
  · have H := Nat.choose_le_choose 6 h
    omega
  · have H := Nat.choose_le_choose 6 (show c+1 ≤ b by omega)
    omega

/-- Both ratios 4 and 25 are impossible at length six for separated blocks. -/
theorem choose_six_ne_square_mul {a b m : ℕ} (ha : 6 ≤ a) (sep : a + 6 ≤ b)
    (hm : m = 2 ∨ m = 5) : b.choose 6 ≠ m^2 * a.choose 6 := by
  intro eq
  have hmlo : 2 ≤ m := by omega
  have hmhi : m ≤ 5 := by omega
  have h := smaller_index_bound ha (by omega : 6 ≤ b) hmlo eq
  have hmZ : (m : ℤ) ≤ 5 := by exact_mod_cast hmhi
  have hale : a < 128 := by
    by_contra! hge
    have haZ : (128 : ℤ) ≤ a := by exact_mod_cast hge
    omega
  by_cases h7 : a = 7
  · subst a
    have hbge := Nat.choose_le_choose 6 (show 13 ≤ b by omega)
    have hupper := Nat.mul_le_mul_right ((7 : ℕ).choose 6) (Nat.pow_le_pow_left hmhi 2)
    exact (by decide : ¬ (13 : ℕ).choose 6 ≤ 5^2 * (7 : ℕ).choose 6)
      (hbge.trans (eq.le.trans hupper))
  · obtain ⟨⟨lo4, hi4⟩, ⟨lo25, hi25⟩⟩ := bracket_certificate ⟨a, hale⟩ ha h7
    rcases hm with rfl | rfl
    · exact misses_between lo4 hi4 eq
    · exact misses_between lo25 hi25 eq

#print axioms choose_six_ne_square_mul

end Erdos686LengthSix
