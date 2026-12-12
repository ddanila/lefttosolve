import OMAReductions.R_oeis_a266314_R1

/-! Explicit fifth-power identities. The factors of the square coordinates
are tested modulo 5 and 9 in the first family and 5 and 4 in the second.
-- uses note #792886 by @thejaytang
-/

private lemma positiveQuintic (m x y z : ℤ) (hx : 0 < x) (hy : y ≠ 0) (hz : z ≠ 0)
    (e : m + x^5 = y^2 + z^2) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ m + a^5 = b^2 + c^2 :=
  ⟨x,|y|,|z|,hx,abs_pos.mpr hy,abs_pos.mpr hz,by simpa only [sq_abs] using e⟩

theorem OMA.solution : OMA.R_oeis_a266314_R1.H2 := by
  intro m hm
  rcases hm with ⟨k,rfl⟩|⟨t,rfl⟩
  · let t := 5-k
    apply positiveQuintic _ (2*t^2+2*t+5) (4*t^5+4*t^4+20*t^3+4*t^2+15*t+9)
      (4*t^5+16*t^4+36*t^3+72*t^2+51*t+58)
    · nlinarith [sq_nonneg (2*t+1)]
    · have h : ∀ t : ZMod 5, 4*t^5+4*t^4+20*t^3+4*t^2+15*t+9 ≠ 0 := by decide
      intro e
      apply h (t : ZMod 5)
      simpa using congrArg (fun a : ℤ => (a : ZMod 5)) e
    · have h : ∀ t : ZMod 9, 4*t^5+16*t^4+36*t^3+72*t^2+51*t+58 ≠ 0 := by decide
      intro e
      apply h (t : ZMod 9)
      simpa using congrArg (fun a : ℤ => (a : ZMod 9)) e
    · dsimp [t]
      ring
  · by_cases h : t = -1
    · subst t; exact ⟨1,102,17,by norm_num⟩
    by_cases h0 : t = 0
    · subst t; exact ⟨1,91,66,by norm_num⟩
    by_cases h1 : t = 1
    · subst t; exact ⟨2,76,94,by norm_num⟩
    by_cases h3 : t = 3
    · subst t; exact ⟨2,110,80,by norm_num⟩
    apply positiveQuintic _ (t^2-3) ((t-3)*(t^4+3*t^3-3*t^2+9*t+36))
      (3*(t^4-2*t^3-6*t^2+24*t+9))
    · rcases (show t ≤ -2 ∨ 2 ≤ t by omega) with ht|ht <;> nlinarith
    · apply mul_ne_zero (by omega)
      have h : ∀ t : ZMod 5, t^4+3*t^3-3*t^2+9*t+36 ≠ 0 := by decide
      intro e
      apply h (t : ZMod 5)
      simpa using congrArg (fun a : ℤ => (a : ZMod 5)) e
    · apply mul_ne_zero (by decide)
      have h : ∀ t : ZMod 4, t^4-2*t^3-6*t^2+24*t+9 ≠ 0 := by decide
      intro e
      apply h (t : ZMod 4)
      simpa using congrArg (fun a : ℤ => (a : ZMod 4)) e
    · ring
