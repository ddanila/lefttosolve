import OMAStatements.S_oeis_a351871

open OMA.S_oeis_a351871

namespace A351871

private theorem zero_of_contraction (v : ℕ → ℤ) (d : ℕ) (hd : 3 ≤ d)
    (h : ∀ n, (d : ℤ) * v (n + 2) = v n + v (n + 1)) :
    ∃ n, v n = 0 ∧ v (n + 1) = 0 := by
  let mass := fun n => max (v n).natAbs (v (n + 1)).natAbs
  have hle (n) : d * (v (n + 2)).natAbs ≤ (v n).natAbs + (v (n + 1)).natAbs := by
    calc
      _ = ((d : ℤ) * v (n + 2)).natAbs := by rw [Int.natAbs_mul]; rfl
      _ = (v n + v (n + 1)).natAbs := congrArg Int.natAbs (h n)
      _ ≤ _ := Int.natAbs_add_le _ _
  have less (M a b c : ℕ) (hM : 0 < M) (ha : a ≤ M) (hb : b ≤ M)
      (hc : d * c ≤ a + b) : c < M := by
    by_contra! hmc
    have hm := Nat.mul_le_mul hd hmc
    omega
  have drop (n : ℕ) (hn : 0 < mass n) : mass (n + 2) < mass n := by
    have hp : (v (n + 2)).natAbs < mass n :=
      less _ _ _ _ hn (le_max_left _ _) (le_max_right _ _) (hle n)
    have hq : (v (n + 3)).natAbs < mass n :=
      less _ _ _ _ hn (le_max_right _ _) hp.le (hle (n + 1))
    exact max_lt hp hq
  by_contra hzero
  have hpos (n : ℕ) : 0 < mass n := by
    by_contra! hn
    apply hzero
    have hleft : (v n).natAbs = 0 := le_antisymm ((le_max_left _ _).trans hn) (Nat.zero_le _)
    have hright : (v (n + 1)).natAbs = 0 :=
      le_antisymm ((le_max_right _ _).trans hn) (Nat.zero_le _)
    exact ⟨n, Int.natAbs_eq_zero.mp hleft, Int.natAbs_eq_zero.mp hright⟩
  have hdown (n : ℕ) : mass (2 * n) + n ≤ mass 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := drop (2 * n) (hpos (2 * n))
      rw [show 2 * (n + 1) = 2 * n + 2 by omega]
      omega
  have := hdown (mass 0 + 1)
  omega

private theorem no_two_contraction (v : ℕ → ℤ)
    (h : ∀ n, 2 * (3 * (v (n + 2) - v (n + 1)) - 4) =
      -(3 * (v (n + 1) - v n) - 4)) : False := by
  let mag := fun n => (3 * (v (n + 1) - v n) - 4).natAbs
  have hd (n) : 2 * mag (n + 1) = mag n := by
    have hn := congrArg Int.natAbs (h n)
    rw [Int.natAbs_mul, Int.natAbs_neg] at hn
    exact hn
  have hpos (n) : 0 < mag n := by
    by_contra! hn
    have he : 3 * (v (n + 1) - v n) - 4 = 0 :=
      Int.natAbs_eq_zero.mp (le_antisymm hn (Nat.zero_le _))
    omega
  have hdown (n : ℕ) : mag n + n ≤ mag 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he := hd n
      have hp := hpos (n + 1)
      omega
  have := hdown (mag 0 + 1)
  omega

/-- No trajectory has an eventually constant gcd greater than one. -/
theorem no_eventually_constant_gcd_ge_two (x y N d : ℕ) (hd : 2 ≤ d)
    (h : ∀ n ≥ N, (st x y n).1.gcd (st x y n).2 = d) : False := by
  let v := fun n => (term x y (N + n) : ℤ)
  have recurrence (n) : (d : ℤ) * v (n + 2) = (d : ℤ) ^ 2 + v n + v (n + 1) := by
    let a := (st x y (N + n)).1
    let b := (st x y (N + n)).2
    have hg := h (N + n) (by omega)
    change a.gcd b = d at hg
    have hdvd : d ∣ a + b := by
      rw [← hg]
      exact Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
    have hn : d * (d + (a + b) / d) = d ^ 2 + a + b := by
      rw [Nat.mul_add, Nat.mul_comm d ((a + b) / d), Nat.div_mul_cancel hdvd, pow_two]
      omega
    have ht : term x y (N + (n + 2)) = d + (a + b) / d := by
      rw [show N + (n + 2) = (N + n) + 2 by omega]
      change a.gcd b + (a + b) / a.gcd b = _
      rw [hg]
    have hv : term x y (N + (n + 1)) = b := by
      rw [show N + (n + 1) = (N + n) + 1 by omega]
      rfl
    dsimp only [v]
    rw [ht, hv]
    exact_mod_cast hn
  by_cases htwo : d = 2
  · subst d
    apply no_two_contraction v
    intro n
    have hn := recurrence n
    push_cast at hn
    linarith
  · let w := fun n => ((d : ℤ) - 2) * v n - (d : ℤ)^2
    have hw (n) : (d : ℤ) * w (n + 2) = w n + w (n + 1) := by
      dsimp [w]
      linear_combination ((d : ℤ) - 2) * recurrence n
    obtain ⟨n, hn, hs⟩ := zero_of_contraction w d (by omega) hw
    change ((d : ℤ) - 2) * v n - (d : ℤ)^2 = 0 at hn
    change ((d : ℤ) - 2) * v (n + 1) - (d : ℤ)^2 = 0 at hs
    have hdpos : 0 < (d : ℤ) - 2 := by omega
    have hsame : v n = v (n + 1) := by
      apply mul_left_cancel₀ (ne_of_gt hdpos)
      linarith
    have hnat : (st x y (N + n)).1 = (st x y (N + n)).2 := by
      have hv : term x y (N + (n + 1)) = (st x y (N+n)).2 := by
        rw [show N + (n + 1) = (N + n) + 1 by omega]
        rfl
      dsimp only [v] at hsame
      rw [hv] at hsame
      exact_mod_cast hsame
    have hg := h (N + n) (by omega)
    rw [← hnat, Nat.gcd_self] at hg
    have heq : v n = (d : ℤ) := congrArg (fun k : ℕ => (k : ℤ)) hg
    rw [heq] at hn
    nlinarith

private theorem mixed_state (x y : ℕ) (h : Even x ∨ Even y) (n : ℕ) :
    Even (st x y n).1 ∨ Even (st x y n).2 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    let a := (st x y n).1
    let b := (st x y n).2
    let g := a.gcd b
    by_cases hb : Even b
    · exact Or.inl hb
    · have ha : Even a := ih.resolve_right hb
      have hs := ha.add_odd (Nat.not_even_iff_odd.mp hb)
      have hd : g ∣ a + b := Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
      have hp : Odd ((a + b) / g * g) := (Nat.div_mul_cancel hd).symm ▸ hs
      exact Or.inr ((Nat.Odd.of_mul_right hp).add_odd (Nat.Odd.of_mul_left hp))

/-- A seed with an even coordinate cannot have an eventually constant positive gcd. -/
theorem mixed_gcd_not_eventually_constant (x y N d : ℕ) (h : Even x ∨ Even y)
    (hd : 0 < d) (hconst : ∀ n ≥ N, (st x y n).1.gcd (st x y n).2 = d) : False := by
  by_cases hlarge : 2 ≤ d
  · exact no_eventually_constant_gcd_ge_two x y N d hlarge hconst
  have heq : d = 1 := by omega
  subst d
  have hstep (n : ℕ) (hn : N ≤ n) :
      st x y (n + 1) = ((st x y n).2, 1 + (st x y n).1 + (st x y n).2) := by
    simp [st, hconst n hn, add_assoc]
  have hne (n : ℕ) (hn : N ≤ n) : ¬(Even (st x y n).1 ∧ Even (st x y n).2) := by
    rintro ⟨ha, hb⟩
    have hh := Nat.dvd_gcd (even_iff_two_dvd.mp ha) (even_iff_two_dvd.mp hb)
    rw [hconst n hn] at hh
    exact (by decide : ¬2 ∣ 1) hh
  have hN := mixed_state x y h N
  have h₀ := hne N (by omega)
  have h₁ := hne (N + 1) (by omega)
  have h₂ := hne ((N + 1) + 1) (by omega)
  rw [hstep N (by omega)] at h₁
  rw [hstep (N + 1) (by omega), hstep N (by omega)] at h₂
  simp only [Nat.even_iff] at hN h₀ h₁ h₂
  omega

end A351871
