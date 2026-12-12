import OMAReductions.R_oeis_a266314_R1

/-!
Andrew Adler's five polynomial identities, with positive witnesses at
the exceptional parameters and modular certificates for nonvanishing.
Source: https://math.stackexchange.com/questions/174240/integers-of-the-form-a2b2c3d3/174363
-- uses note #787400 by @thejaytang
-/

private lemma positiveCubic (m x y z : ℤ) (hx : 0 < x) (hy : y ≠ 0) (hz : z ≠ 0)
    (e : m + x^3 = y^2 + z^2) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ m + a^3 = b^2 + c^2 :=
  ⟨x,|y|,|z|,hx,abs_pos.mpr hy,abs_pos.mpr hz,by simpa only [sq_abs] using e⟩

theorem OMA.solution : OMA.R_oeis_a266314_R1.H1 := by
  intro m
  have split : (∃ t : ℤ, m = 2*t+1) ∨
      (∃ t : ℤ, m = 4*t+2) ∨
      (∃ t : ℤ, m = 8*t+4) ∨
      (∃ t : ℤ, m = 16*t+8) ∨
      (∃ t : ℤ, m = 16*t+0) := by
    by_cases h0 : m % 2 = 1
    · exact Or.inl ⟨m/2,by omega⟩
    right
    by_cases h1 : m % 4 = 2
    · exact Or.inl ⟨m/4,by omega⟩
    right
    by_cases h2 : m % 8 = 4
    · exact Or.inl ⟨m/8,by omega⟩
    right
    by_cases h3 : m % 16 = 8
    · exact Or.inl ⟨m/16,by omega⟩
    right
    exact ⟨m/16,by omega⟩
  rcases split with ⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
  · by_cases e1 : t = 0
    · subst t; exact ⟨1,1,1,by norm_num⟩
    by_cases e2 : t = 1
    · subst t; exact ⟨5,8,8,by norm_num⟩
    by_cases e3 : t = 2
    · subst t; exact ⟨2,2,3,by norm_num⟩
    apply positiveCubic _ (t^2-2*t) (t*(t^2-3*t+1)) (t^2-t-1)
    · rcases lt_or_ge t 0 with l|l
      · nlinarith
      · have : 3 ≤ t := by omega
        nlinarith
    · apply mul_ne_zero (by omega)
      have h : ∀ t : ZMod 2, t^2-3*t+1 ≠ 0 := by decide
      intro e
      apply h (t : ZMod 2)
      simpa using congrArg (fun a : ℤ => (a : ZMod 2)) e
    · have h : ∀ t : ZMod 2, t^2-t-1 ≠ 0 := by decide
      intro e
      apply h (t : ZMod 2)
      simpa using congrArg (fun a : ℤ => (a : ZMod 2)) e
    · ring
  · by_cases e1 : t = 0
    · subst t; exact ⟨2,1,3,by norm_num⟩
    by_cases e2 : t = 1
    · subst t; exact ⟨7,5,18,by norm_num⟩
    apply positiveCubic _ (2*t^2-2*t-1) (t*(2*t^2-2*t-1)) (2*t^3-4*t^2-t+1)
    · rcases lt_or_ge t 0 with l|l
      · nlinarith
      · have : 2 ≤ t := by omega
        nlinarith
    · apply mul_ne_zero (by omega)
      have h : ∀ t : ZMod 2, 2*t^2-2*t-1 ≠ 0 := by decide
      intro e
      apply h (t : ZMod 2)
      simpa using congrArg (fun a : ℤ => (a : ZMod 2)) e
    · have h : ∀ t : ZMod 3, 2*t^3-4*t^2-t+1 ≠ 0 := by decide
      intro e
      apply h (t : ZMod 3)
      simpa using congrArg (fun a : ℤ => (a : ZMod 3)) e
    · ring
  · by_cases e0 : t = -1
    · subst t; exact ⟨6,4,14,by norm_num⟩
    apply positiveCubic _ (t^2+1) ((t+1)*(t^2-t+2)) (t^2-2*t-1)
    · positivity
    · apply mul_ne_zero (by omega)
      have h : ∀ t : ZMod 3, t^2-t+2 ≠ 0 := by decide
      intro e
      apply h (t : ZMod 3)
      simpa using congrArg (fun a : ℤ => (a : ZMod 3)) e
    · have h : ∀ t : ZMod 3, t^2-2*t-1 ≠ 0 := by decide
      intro e
      apply h (t : ZMod 3)
      simpa using congrArg (fun a : ℤ => (a : ZMod 3)) e
    · ring
  · by_cases e1 : t = 0
    · subst t; exact ⟨4,6,6,by norm_num⟩
    by_cases e2 : t = 1
    · subst t; exact ⟨1,3,4,by norm_num⟩
    by_cases e3 : t = 2
    · subst t; exact ⟨1,4,5,by norm_num⟩
    apply positiveCubic _ (2*t^2-4*t) (2*(t-1)*(t^2-3*t-1)) (2*(t^3-2*t^2-1))
    · rcases lt_or_ge t 0 with l|l
      · nlinarith
      · have : 3 ≤ t := by omega
        nlinarith
    · apply mul_ne_zero (by omega)
      have h : ∀ t : ZMod 2, t^2-3*t-1 ≠ 0 := by decide
      intro e
      apply h (t : ZMod 2)
      simpa using congrArg (fun a : ℤ => (a : ZMod 2)) e
    · apply mul_ne_zero (by decide)
      have h : ∀ t : ZMod 3, t^3-2*t^2-1 ≠ 0 := by decide
      intro e
      apply h (t : ZMod 3)
      simpa using congrArg (fun a : ℤ => (a : ZMod 3)) e
    · ring
  · apply positiveCubic _ (t^2+5) (t^3+7*t-2) (t^2+2*t+11)
    · positivity
    · have h : ∀ t : ZMod 7, t^3+7*t-2 ≠ 0 := by decide
      intro e
      apply h (t : ZMod 7)
      simpa using congrArg (fun a : ℤ => (a : ZMod 7)) e
    · have h : ∀ t : ZMod 3, t^2+2*t+11 ≠ 0 := by decide
      intro e
      apply h (t : ZMod 3)
      simpa using congrArg (fun a : ℤ => (a : ZMod 3)) e
    · ring
