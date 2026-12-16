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

private theorem next_even_of_odd_sum (a b : ℕ) (hs : Odd (a + b)) :
    Even (a.gcd b + (a + b) / a.gcd b) := by
  have hd := Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  have hp : Odd ((a + b) / a.gcd b * a.gcd b) := (Nat.div_mul_cancel hd).symm ▸ hs
  exact (Nat.Odd.of_mul_right hp).add_odd (Nat.Odd.of_mul_left hp)

private theorem mixed_state (x y : ℕ) (h : Even x ∨ Even y) (n : ℕ) :
    Even (st x y n).1 ∨ Even (st x y n).2 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    by_cases hb : Even (st x y n).2
    · exact Or.inl hb
    · exact Or.inr (next_even_of_odd_sum _ _
        ((ih.resolve_right hb).add_odd (Nat.not_even_iff_odd.mp hb)))

/-- The gcd of the pair at iteration n. -/
def gcdAt (x y n : ℕ) : ℕ := (st x y n).1.gcd (st x y n).2

private theorem gcd_even_iff (x y n : ℕ) :
    Even (gcdAt x y n) ↔ Even (st x y n).1 ∧ Even (st x y n).2 := by
  simp only [gcdAt, even_iff_two_dvd, Nat.dvd_gcd_iff]

private theorem next_of_odd_even (x y n : ℕ)
    (ha : Odd (st x y n).1) (hb : Even (st x y n).2) :
    Even (gcdAt x y (n + 1)) :=
  (gcd_even_iff x y (n + 1)).2
    ⟨hb, next_even_of_odd_sum _ _ (ha.add_even hb)⟩

private theorem next_of_even_odd (x y n : ℕ)
    (ha : Even (st x y n).1) (hb : Odd (st x y n).2) :
    (Odd (st x y (n + 1)).1 ∧ Even (st x y (n + 1)).2) := by
  exact ⟨hb, next_even_of_odd_sum _ _ (ha.add_odd hb)⟩

/-- For a mixed-parity orbit, two odd gcds must be followed by an even gcd. -/
theorem odd_pair_gcd_then_even (x y n : ℕ) (h : Even x ∨ Even y)
    (h₀ : Odd (gcdAt x y n)) (h₁ : Odd (gcdAt x y (n + 1))) :
    Even (gcdAt x y (n + 2)) := by
  have hne : ¬(Even (st x y n).1 ∧ Even (st x y n).2) :=
    fun hh => (Nat.not_even_iff_odd.mpr h₀) ((gcd_even_iff x y n).mpr hh)
  have hb : ¬Even (st x y n).2 := by
    intro hb
    have ha := Nat.not_even_iff_odd.mp (fun ha => hne ⟨ha, hb⟩)
    exact (Nat.not_even_iff_odd.mpr h₁) (next_of_odd_even x y n ha hb)
  obtain ⟨hodd, heven⟩ := next_of_even_odd x y n
    ((mixed_state x y h n).resolve_right hb) (Nat.not_even_iff_odd.mp hb)
  exact next_of_odd_even x y (n + 1) hodd heven

/-- Leaving an even-gcd state for an odd-gcd state gives exactly two odd gcds. -/
theorem odd_gcd_run_after_even (x y n : ℕ)
    (h₀ : Even (gcdAt x y n)) (h₁ : Odd (gcdAt x y (n + 1))) :
    Odd (gcdAt x y (n + 2)) ∧ Even (gcdAt x y (n + 3)) := by
  have ha : Even (st x y (n + 1)).1 := ((gcd_even_iff x y n).mp h₀).2
  have hb : Odd (st x y (n + 1)).2 :=
    Nat.not_even_iff_odd.mp (fun hb =>
      (Nat.not_even_iff_odd.mpr h₁) ((gcd_even_iff x y (n + 1)).mpr ⟨ha, hb⟩))
  obtain ⟨hodd, heven⟩ := next_of_even_odd x y (n + 1) ha hb
  exact ⟨Nat.not_even_iff_odd.mp (fun hg =>
      (Nat.not_even_iff_odd.mpr hodd) ((gcd_even_iff x y (n + 2)).mp hg).1),
    next_of_odd_even x y (n + 2) hodd heven⟩

/-- Eventual period two in gcd parity forces the entire tail to be even. -/
theorem period_two_gcd_parity_implies_even (x y N : ℕ) (h : Even x ∨ Even y)
    (hperiod : ∀ n ≥ N, Even (gcdAt x y (n + 2)) ↔ Even (gcdAt x y n)) :
    ∀ n ≥ N, Even (gcdAt x y n) := by
  intro n hn
  by_contra h₀
  have h₂ : ¬Even (gcdAt x y (n + 2)) := fun he => h₀ ((hperiod n hn).mp he)
  by_cases h₁ : Even (gcdAt x y (n + 1))
  · have hr := odd_gcd_run_after_even x y (n + 1) h₁ (Nat.not_even_iff_odd.mp h₂)
    have h₃ := (hperiod (n + 1) (by omega)).mpr h₁
    exact (Nat.not_even_iff_odd.mpr hr.1) h₃
  · exact h₂ (odd_pair_gcd_then_even x y n h
      (Nat.not_even_iff_odd.mp h₀) (Nat.not_even_iff_odd.mp h₁))

/-- A seed with an even coordinate cannot have an eventually constant positive gcd. -/
theorem mixed_gcd_not_eventually_constant (x y N d : ℕ) (h : Even x ∨ Even y)
    (hd : 0 < d) (hconst : ∀ n ≥ N, (st x y n).1.gcd (st x y n).2 = d) : False := by
  by_cases hlarge : 2 ≤ d
  · exact no_eventually_constant_gcd_ge_two x y N d hlarge hconst
  have heq : d = 1 := by omega
  subst d
  change ∀ n ≥ N, gcdAt x y n = 1 at hconst
  have h₀ : Odd (gcdAt x y N) := by rw [hconst N le_rfl]; exact odd_one
  have h₁ : Odd (gcdAt x y (N + 1)) := by rw [hconst (N + 1) (by omega)]; exact odd_one
  have h₂ := odd_pair_gcd_then_even x y N h h₀ h₁
  rw [hconst (N + 2) (by omega)] at h₂
  exact (by decide : ¬Even (1 : ℕ)) h₂


private def nextValue (a b : ℕ) : ℕ := a.gcd b + (a + b) / a.gcd b

private theorem nextValue_symm (a b : ℕ) : nextValue a b = nextValue b a := by
  simp [nextValue, Nat.gcd_comm, Nat.add_comm]

private theorem nextValue_le_of_lt (a b : ℕ) (hab : a < b)
    (hg₂ : 2 ≤ a.gcd b) (hp : Even (a.gcd b + nextValue a b)) :
    nextValue a b ≤ b := by
  let g := a.gcd b
  let u := a / g
  let v := b / g
  change 2 ≤ g at hg₂
  have hu : u * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hv : v * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have huv : u < v := by
    by_contra! he
    have hm := Nat.mul_le_mul_right g he
    omega
  have hsum : Even (u + v) := by
    have hdiv : (a + b) / g = u + v :=
      Nat.add_div_of_dvd_right (Nat.gcd_dvd_left a b)
    change Even (g + (g + (a + b) / g)) at hp
    rw [hdiv, Nat.even_iff] at hp
    rw [Nat.even_iff]
    omega
  have hu₂ : u + 2 ≤ v := by
    rw [Nat.even_iff] at hsum
    omega
  change g + (a + b) / g ≤ b
  rw [Nat.add_div_of_dvd_right (Nat.gcd_dvd_left a b)]
  change g + (u + v) ≤ b
  have hvpos : 1 ≤ v := Nat.div_gcd_pos_of_pos_right a (by omega)
  zify at hu₂ hv hg₂ hvpos ⊢
  have hprod := mul_nonneg (show 0 ≤ (g : ℤ) - 2 by omega)
    (show 0 ≤ (v : ℤ) - 1 by omega)
  nlinarith

private theorem nextValue_le_max (a b : ℕ) (hne : a ≠ b)
    (hg : 2 ≤ a.gcd b)
    (hp : Even (a.gcd b + nextValue a b)) :
    nextValue a b ≤ max a b := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact (nextValue_le_of_lt a b h hg hp).trans (le_max_right _ _)
  · rw [nextValue_symm a b] at hp ⊢
    rw [Nat.gcd_comm a b] at hp
    rw [Nat.gcd_comm a b] at hg
    exact (nextValue_le_of_lt b a h hg hp).trans (le_max_left _ _)

private theorem nextValue_self (a : ℕ) (ha : 0 < a) : nextValue a a = a + 2 := by
  simp only [nextValue, Nat.gcd_self]
  rw [show a + a = 2 * a by omega, Nat.mul_div_cancel _ ha]

private theorem equal_even_then_odd (a : ℕ) (ha : 0 < a) (he : Even a) :
    ¬Even (nextValue a (nextValue a a)) := by
  have hg : a.gcd (a + 2) = 2 := by
    rw [Nat.add_comm a 2, Nat.gcd_add_self_right]
    exact Nat.gcd_eq_right (even_iff_two_dvd.mp he)
  rw [nextValue_self a ha]
  unfold nextValue
  rw [hg]
  rw [Nat.even_iff]
  simp only [Nat.even_iff] at he
  omega

private theorem no_infinite_nonincreasing_run (a : ℕ → ℕ)
    (hstep : ∀ n, a (n + 2) = nextValue (a n) (a (n + 1)))
    (hne : ∀ n, a n ≠ a (n + 1))
    (hbound : ∀ n, a (n + 2) ≤ max (a n) (a (n + 1))) : False := by
  have hstrict (n : ℕ) (h : a (n + 1) < a n) : a (n + 2) < a n := by
    have hb := hbound n
    rw [max_eq_left h.le] at hb
    by_contra! hc
    have heq := le_antisymm hb hc
    have hs : a (n + 3) = nextValue (a (n + 1)) (a (n + 2)) := hstep (n + 1)
    rw [heq, nextValue_symm (a (n + 1)) (a n), ← hstep n] at hs
    exact hne (n + 2) hs.symm
  let mass := fun n => max (a n) (a (n + 1))
  have hdrop (n : ℕ) : mass (n + 2) < mass n := by
    rcases lt_or_gt_of_ne (hne n) with h | h
    · have hb := hbound n
      rw [max_eq_right h.le] at hb
      have hc := lt_of_le_of_ne hb (Ne.symm (hne (n + 1)))
      have hd := hstrict (n + 1) hc
      exact (max_lt hc hd).trans_le (le_max_right _ _)
    · have hc := hstrict n h
      have hd : a (n + 3) ≤ max (a (n + 1)) (a (n + 2)) := hbound (n + 1)
      exact (max_lt hc (hd.trans_lt (max_lt h hc))).trans_le (le_max_left _ _)
  have hdown (k : ℕ) : mass (2 * k) + k ≤ mass 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hd := hdrop (2 * k)
      rw [show 2 * (k + 1) = 2 * k + 2 by omega]
      omega
  have := hdown (mass 0 + 1)
  omega

/-- Positive trajectories cannot have an all-even gcd tail. -/
theorem no_eventually_even_gcd (x y N : ℕ) (hx : 0 < x) (hy : 0 < y)
    (he : ∀ n ≥ N, Even (gcdAt x y n)) : False := by
  let a := fun n => term x y (N + n)
  have hpositive (n : ℕ) : 0 < (st x y n).1 ∧ 0 < (st x y n).2 := by
    induction n with
    | zero => exact ⟨hx, hy⟩
    | succ n ih =>
      exact ⟨ih.2, Nat.add_pos_left (Nat.gcd_pos_of_pos_left _ ih.1) _⟩
  have hsecond (n : ℕ) : a (n + 1) = (st x y (N + n)).2 := by
    dsimp only [a]
    rw [show N + (n + 1) = (N + n) + 1 by omega]
    rfl
  have hstep (n : ℕ) : a (n + 2) = nextValue (a n) (a (n + 1)) := by
    rw [hsecond n]
    dsimp only [a]
    rw [show N + (n + 2) = (N + n) + 2 by omega]
    rfl
  have ha (n : ℕ) : Even (a n) := ((gcd_even_iff x y (N + n)).mp (he _ (by omega))).1
  have hgd (n : ℕ) : Even ((a n).gcd (a (n + 1))) := by
    rw [hsecond n]
    exact he _ (by omega)
  have hne (n : ℕ) : a n ≠ a (n + 1) := by
    intro hsame
    have hs := hstep n
    rw [← hsame] at hs
    have hs' : a (n + 3) = nextValue (a (n + 1)) (a (n + 2)) := hstep (n + 1)
    rw [← hsame, hs] at hs'
    have hp : 0 < a n := (hpositive (N + n)).1
    apply equal_even_then_odd _ hp (ha n)
    rw [← hs']
    exact ha (n + 3)
  have hbound (n : ℕ) : a (n + 2) ≤ max (a n) (a (n + 1)) := by
    have hz := ha (n + 2)
    rw [hstep n] at hz ⊢
    have hg := hgd n
    have hp := Nat.gcd_pos_of_pos_left (a (n + 1)) (hpositive (N + n)).1
    change 0 < (a n).gcd (a (n + 1)) at hp
    have hg₂ : 2 ≤ (a n).gcd (a (n + 1)) := by
      rw [Nat.even_iff] at hg
      omega
    exact nextValue_le_max _ _ (hne n) hg₂ (Even.add (hgd n) hz)
  exact no_infinite_nonincreasing_run a hstep hne hbound

private theorem odd_pair_at (x y : ℕ) (hx : Odd x) (hy : Odd y) (n : ℕ) :
    Odd (st x y n).1 ∧ Odd (st x y n).2 := by
  induction n with
  | zero => exact ⟨hx, hy⟩
  | succ n ih =>
    let u := (st x y n).1
    let v := (st x y n).2
    let g := u.gcd v
    have hg : Odd g := ih.1.of_dvd_nat (Nat.gcd_dvd_left u v)
    have hd := Nat.dvd_add (Nat.gcd_dvd_left u v) (Nat.gcd_dvd_right u v)
    have he : Even ((u + v) / g * g) := by
      rw [Nat.div_mul_cancel hd]
      exact ih.1.add_odd ih.2
    exact ⟨ih.2, hg.add_even ((Nat.even_mul.mp he).resolve_right
      (Nat.not_even_iff_odd.mpr hg))⟩

/-- Every odd seed encounters gcd one arbitrarily late. -/
theorem odd_gcd_one_returns (x y N : ℕ) (hx : Odd x) (hy : Odd y) :
    ∃ n ≥ N, gcdAt x y n = 1 := by
  by_contra! h
  let a := fun n => term x y (N + n)
  have hsecond (n : ℕ) : a (n + 1) = (st x y (N + n)).2 := by
    dsimp only [a]
    rw [show N + (n + 1) = (N + n) + 1 by omega]
    rfl
  have hstep (n : ℕ) : a (n + 2) = nextValue (a n) (a (n + 1)) := by
    rw [hsecond n]
    dsimp only [a]
    rw [show N + (n + 2) = (N + n) + 2 by omega]
    rfl
  have hgd (n : ℕ) : (a n).gcd (a (n + 1)) = gcdAt x y (N + n) := by
    rw [hsecond]
    rfl
  have hne (n : ℕ) : a n ≠ a (n + 1) := by
    intro heq
    have hn : Odd (a n) := (odd_pair_at x y hx hy (N + n)).1
    have ha : 0 < a n := hn.pos
    have hs := hstep n
    rw [← heq] at hs
    rw [nextValue_self (a n) ha] at hs
    have hg := hgd (n + 1)
    rw [← heq, hs, Nat.add_comm (a n) 2, Nat.gcd_add_self_right] at hg
    have hone : (a n).gcd 2 = 1 := by
      have hd := Nat.gcd_dvd_right (a n) 2
      have ho : Odd ((a n).gcd 2) := hn.of_dvd_nat (Nat.gcd_dvd_left _ _)
      rw [Nat.odd_iff] at ho
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    exact h _ (by omega) (hg.symm.trans hone)
  apply no_infinite_nonincreasing_run a hstep hne
  intro n
  rw [hstep]
  have ha : Odd (a n) := (odd_pair_at x y hx hy (N + n)).1
  have hz : Odd (nextValue (a n) (a (n + 1))) := hstep n ▸ (odd_pair_at x y hx hy (N + (n + 2))).1
  have hg : Odd ((a n).gcd (a (n + 1))) := ha.of_dvd_nat (Nat.gcd_dvd_left _ _)
  have hd : 2 ≤ (a n).gcd (a (n + 1)) := by
    have hh := h (N + n) (by omega)
    rw [← hgd] at hh
    rw [Nat.odd_iff] at hg
    omega
  exact nextValue_le_max _ _ (hne n) hd (hg.add_odd hz)

/-- Positive mixed-parity seeds cannot have eventually period-two gcd parity. -/
theorem mixed_no_period_two_gcd_parity (x y N : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : Even x ∨ Even y)
    (hperiod : ∀ n ≥ N, Even (gcdAt x y (n + 2)) ↔ Even (gcdAt x y n)) : False :=
  no_eventually_even_gcd x y N hx hy (period_two_gcd_parity_implies_even x y N h hperiod)

private theorem no_ordered_odd_triple (a b : ℕ) (ha : Odd a) (hb : Odd b)
    (hab : a ≤ b)
    (h₁ : nextValue b (1 + (a + b)) = a)
    (h₂ : nextValue a (1 + (a + b)) = b) : False := by
  let c := 1 + (a + b)
  let g := b.gcd c
  let h := a.gcd c
  have hg : Odd g := hb.of_dvd_nat (Nat.gcd_dvd_left _ _)
  have hh : Odd h := ha.of_dvd_nat (Nat.gcd_dvd_left _ _)
  have eq₁ : a * g = g * g + (b + c) := by
    change g + (b + c) / g = a at h₁
    rw [← h₁, Nat.add_mul, Nat.div_mul_cancel
      (Nat.dvd_add (Nat.gcd_dvd_left b c) (Nat.gcd_dvd_right b c))]
  have eq₂ : b * h = h * h + (a + c) := by
    change h + (a + c) / h = b at h₂
    rw [← h₂, Nat.add_mul, Nat.div_mul_cancel
      (Nat.dvd_add (Nat.gcd_dvd_left a c) (Nat.gcd_dvd_right a c))]
  have hc : c = 1 + (a + b) := rfl
  have hg₅ : 5 ≤ g := by
    by_contra! hlt
    rw [Nat.odd_iff] at hg ha hb
    interval_cases g <;> omega
  have hh₅ : 5 ≤ h := by
    by_contra! hlt
    rw [Nat.odd_iff] at hh ha hb
    interval_cases h <;> omega
  have ha_gt : g < a := by
    by_contra! hle
    have hm := Nat.mul_le_mul_right g hle
    omega
  have hb_lt : b < 3 * h := by
    by_contra! hle
    have hm := Nat.mul_le_mul (show 3 * h ≤ b by omega) (show 2 ≤ h - 3 by omega)
    have hs : (h - 3) + 3 = h := by omega
    have ht : b * (h - 3) + b * 3 = b * h := by rw [← Nat.mul_add, hs]
    have hu : 3 * h * (h - 3) + 3 * h * 3 = 3 * h * h := by
      rw [← Nat.mul_add, hs]
    nlinarith
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_left a c
  change a = h * k at hk
  have hkodd := Nat.Odd.of_mul_right (show Odd (h * k) by exact hk ▸ ha)
  have hka : k < 3 := by
    by_contra! hle
    have hm := Nat.mul_le_mul_left h hle
    omega
  have ha_eq : a = h := by
    rw [Nat.odd_iff] at hkodd
    have : k = 1 := by omega
    simpa [this] using hk
  have hh₆ : 6 ≤ h := by omega
  obtain ⟨j, hj⟩ := Nat.gcd_dvd_right a c
  have hj' : b + 1 = h * (j - 1) := by
    change c = h * j at hj
    have hjpos : 1 ≤ j := by by_contra! hjzero; simp [show j = 0 by omega] at hj; omega
    have hm : h * (j - 1) + h = h * j := by
      rw [← Nat.mul_succ, show (j - 1).succ = j by omega]
    omega
  have hb_ge : 2 * h ≤ b + 1 := by
    have hbpos : 0 < b + 1 := by omega
    have he : Even (h * (j - 1)) := by rw [← hj']; exact hb.add_odd odd_one
    have hk_even := (Nat.even_mul.mp he).resolve_left (Nat.not_even_iff_odd.mpr hh)
    rw [Nat.even_iff] at hk_even
    have hkpos : 0 < j - 1 := by
      by_contra! hn
      simp [show j - 1 = 0 by omega] at hj'
    have hm := Nat.mul_le_mul_left h (show 2 ≤ j - 1 by omega)
    omega
  zify at eq₂ ha_eq hh₆ hb_ge hc
  have hm := mul_nonneg (show 0 ≤ (b : ℤ) + 1 - 2 * h by omega)
    (show 0 ≤ (h : ℤ) - 1 by omega)
  have hn := mul_pos (show 0 < (h : ℤ) by omega) (show 0 < (h : ℤ) - 5 by omega)
  nlinarith

/-- No pair of odd terms can return to its initial state in three steps. -/
theorem odd_no_three_step_return (x y : ℕ) (hx : Odd x) (hy : Odd y) :
    st x y 3 ≠ (x, y) := by
  intro hcycle
  have hperiod (n : ℕ) : st x y (n + 3) = st x y n := by
    induction n with
    | zero => exact hcycle
    | succ n ih =>
      exact congrArg (fun p : ℕ × ℕ => (p.2, nextValue p.1 p.2)) ih
  obtain ⟨n, _, hg⟩ := odd_gcd_one_returns x y 0 hx hy
  let a := (st x y n).1
  let b := (st x y n).2
  obtain ⟨ha, hb⟩ := odd_pair_at x y hx hy n
  change Odd a at ha
  change Odd b at hb
  change a.gcd b = 1 at hg
  have hc : nextValue a b = 1 + (a + b) := by simp [nextValue, hg]
  have hp := hperiod n
  change (nextValue b (nextValue a b),
    nextValue (nextValue a b) (nextValue b (nextValue a b))) = (a, b) at hp
  have h₁ := congrArg Prod.fst hp
  have h₂ := congrArg Prod.snd hp
  change nextValue b (nextValue a b) = a at h₁
  change nextValue (nextValue a b) (nextValue b (nextValue a b)) = b at h₂
  rw [h₁, nextValue_symm (nextValue a b) a, hc] at h₂
  rw [hc] at h₁
  rcases le_total a b with hab | hba
  · exact no_ordered_odd_triple a b ha hb hab h₁ h₂
  · rw [Nat.add_comm a b] at h₁ h₂
    exact no_ordered_odd_triple b a hb ha hba h₂ h₁

/-- A positive first coordinate rules out a one-step return. -/
theorem no_one_step_return (x y : ℕ) (hx : 0 < x) : st x y 1 ≠ (x, y) := by
  intro h
  have hxy : y = x := congrArg Prod.fst h
  subst y
  have hz : nextValue x x = x := congrArg Prod.snd h
  rw [nextValue_self x hx] at hz
  omega

/-- A positive first coordinate rules out a two-step return. -/
theorem no_two_step_return (x y : ℕ) (hx : 0 < x) : st x y 2 ≠ (x, y) := by
  intro h
  have h₁ : nextValue x y = x := congrArg Prod.fst h
  have h₂ : nextValue y (nextValue x y) = y := congrArg Prod.snd h
  rw [h₁, nextValue_symm y x, h₁] at h₂
  subst y
  rw [nextValue_self x hx] at h₁
  omega

/-- Three is the shortest possible cycle length among positive seeds. -/
theorem three_step_return_example : st 27 32 3 = (27, 32) := by decide

private theorem scaled_next (x y : ℕ) :
    x.gcd y * nextValue x y = (x.gcd y)^2 + (x+y) := by
  unfold nextValue
  rw [mul_add, Nat.mul_div_cancel' (dvd_add (Nat.gcd_dvd_left x y)
    (Nat.gcd_dvd_right x y)), pow_two]

private theorem no_adjacent {a b c d : ℕ} (ha : Odd a) (hb : Odd b)
    (A : nextValue a b = c) (B : nextValue b c = d)
    (C : nextValue c d = a) (D : nextValue d a = b)
    (g₁ : a.gcd b = 1) (g₂ : b.gcd c = 1) : False := by
  simp only [nextValue, g₁, Nat.div_one] at A
  simp only [nextValue, g₂, Nat.div_one] at B
  let t := c.gcd d
  let u := d.gcd a
  have tc : t ∣ c := Nat.gcd_dvd_left _ _
  have td : t ∣ d := Nat.gcd_dvd_right _ _
  have ua : u ∣ a := Nat.gcd_dvd_right _ _
  have ud : u ∣ d := Nat.gcd_dvd_left _ _
  have ou := Nat.odd_iff.mp (ha.of_dvd_nat ua)
  have eq : t = u := by
    apply Nat.dvd_antisymm
    · have h : t ∣ b+1 := by rw [show b+1 = d-c by omega]; exact Nat.dvd_sub td tc
      apply Nat.dvd_gcd td
      rw [show a = c-(b+1) by omega]
      exact Nat.dvd_sub tc h
    · have co : Nat.Coprime u 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ u)).symm
      have h : u ∣ b+1 := by
        apply co.dvd_of_dvd_mul_left
        rw [show 2*(b+1) = d-a by omega]
        exact Nat.dvd_sub ud ua
      apply Nat.dvd_gcd _ ud
      rw [show c = a+(b+1) by omega]
      exact dvd_add ua h
  have X := scaled_next c d
  have Y := scaled_next d a
  rw [C] at X
  rw [D, ← show t = d.gcd a from eq] at Y
  change t*a = t^2 + (c+d) at X
  have ab : b < a := by
    by_contra! h
    have := Nat.mul_le_mul_left t h
    omega
  let r := a-b
  have ar : a = b+r := by omega
  rw [Nat.odd_iff] at ha hb
  have hr : 2 ≤ r := by omega
  have tr : t*r = b+1 := by rw [ar, mul_add] at X; omega
  have E : t^2*r + 2 = t^2 + t + 4*t*r + 2*r := by
    nlinarith only [Y, A, B, ar, tr, congrArg (t * ·) tr]
  have ht : t < 10 := by
    by_contra! h
    zify at h E hr
    have := mul_nonneg (show 0 ≤ (t:ℤ)^2-4*t-2 by nlinarith)
      (show 0 ≤ (r:ℤ)-2 by omega)
    nlinarith
  have ot : t%2 = 1 := by omega
  clear eq
  interval_cases t <;> norm_num at E <;> omega

private theorem contract_bound {x y k : ℕ} (hk : k ≤ 4) (hx : Odd x) (hy : Odd y)
    (hne : x ≠ y) (hg : k ≤ x.gcd y) : k * nextValue x y ≤ x+y+k*k := by
  let g := x.gcd y
  let q := (x+y)/g
  change k ≤ g at hg
  rw [Nat.odd_iff] at hx hy
  have hq : q = x/g + y/g := Nat.add_div_of_dvd_right (Nat.gcd_dvd_left x y)
  have h₁ : x/g*g = x := Nat.div_mul_cancel (Nat.gcd_dvd_left x y)
  have h₂ : y/g*g = y := Nat.div_mul_cancel (Nat.gcd_dvd_right x y)
  have h₃ : x/g ≠ y/g := by intro e; rw [e] at h₁; omega
  have h₄ : x/g ≠ 0 := by intro e; rw [e, zero_mul] at h₁; omega
  have h₅ : y/g ≠ 0 := by intro e; rw [e, zero_mul] at h₂; omega
  have h : g*q = x+y := Nat.mul_div_cancel' (dvd_add (Nat.gcd_dvd_left x y)
    (Nat.gcd_dvd_right x y))
  change k*(g+q) ≤ x+y+k*k
  have px : 1 ≤ x/g := Nat.pos_of_ne_zero h₄
  have py : 1 ≤ y/g := Nat.pos_of_ne_zero h₅
  have hodd : Odd x := Nat.odd_iff.mpr hx
  have hodd' : Odd y := Nat.odd_iff.mpr hy
  have ox := Nat.odd_iff.mp (hodd.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left x y)))
  have oy := Nat.odd_iff.mp (hodd'.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right x y)))
  change x/g % 2 = 1 at ox
  change y/g % 2 = 1 at oy
  have L : k ≤ q := by omega
  have G : k ≤ g := hg
  zify at L G h ⊢
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr G) (sub_nonneg.mpr L)]

private theorem contract_odd {x y : ℕ} (hx : Odd x) (hy : Odd y)
    (hne : x ≠ y) (hg : x.gcd y ≠ 1) : 3 * nextValue x y ≤ x+y+9 := by
  have og := Nat.odd_iff.mp (hx.of_dvd_nat (Nat.gcd_dvd_left x y))
  exact contract_bound (k := 3) (by decide) hx hy hne (by omega)

private theorem small_four : ∀ a b : Fin 32, a.val%2=1 → b.val%2=1 →
    st a.val b.val 4 ≠ (a.val,b.val) := by decide +kernel
/-- Odd cycles cannot close in four steps, regardless of seed size. -/
theorem odd_no_four_step_return (x y : ℕ) (hx : Odd x) (hy : Odd y) :
    st x y 4 ≠ (x, y) := by
  intro hcycle
  have hperiod (n : ℕ) : st x y (n + 4) = st x y n := by
    induction n with
    | zero => exact hcycle
    | succ n ih =>
      exact congrArg (fun p : ℕ × ℕ => (p.2, nextValue p.1 p.2)) ih
  obtain ⟨n, _, hg⟩ := odd_gcd_one_returns x y 0 hx hy
  let a := (st x y n).1
  let b := (st x y n).2
  obtain ⟨ha, hb⟩ := odd_pair_at x y hx hy n
  change Odd a at ha
  change Odd b at hb
  change a.gcd b = 1 at hg
  let c := nextValue a b
  let d := nextValue b c
  obtain ⟨hc, hd⟩ := odd_pair_at x y hx hy (n+2)
  change Odd c at hc
  change Odd d at hd
  have hp := hperiod n
  change (nextValue c d, nextValue d (nextValue c d)) = (a,b) at hp
  have C : nextValue c d = a := congrArg Prod.fst hp
  have D : nextValue d (nextValue c d) = b := congrArg Prod.snd hp
  rw [C] at D
  have A : nextValue a b = c := rfl
  have B : nextValue b c = d := rfl
  by_cases g₂ : b.gcd c = 1
  · exact no_adjacent ha hb A B C D hg g₂
  by_cases g₄ : d.gcd a = 1
  · exact no_adjacent hd ha D A B C g₄ hg
  simp only [nextValue, hg, Nat.div_one] at A
  have g₃ : c.gcd d ≠ 1 := by
    intro e
    simp only [nextValue, e, Nat.div_one] at C
    omega
  have oa := Nat.odd_iff.mp ha
  have ob := Nat.odd_iff.mp hb
  have cd : c ≠ d := by
    intro e
    rw [← e, nextValue_self c (by omega)] at C
    omega
  have da : d ≠ a := by
    intro e
    rw [e, nextValue_self a (by omega)] at D
    have h : b.gcd c ∣ c-b :=
      Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have h' : b.gcd c ∣ b-(c-b) := Nat.dvd_sub (Nat.gcd_dvd_left _ _) h
    rw [show b-(c-b) = 1 by omega] at h'
    exact g₂ (Nat.dvd_one.mp h')
  have L := contract_odd hb hc (by omega) g₂
  have M := contract_odd hc hd cd g₃
  have N := contract_odd hd ha da g₄
  rw [B] at L
  rw [C] at M
  rw [D] at N
  exact small_four ⟨a, by omega⟩ ⟨b, by omega⟩ oa ob hp

#print axioms odd_no_four_step_return
private theorem before_nonunit {x y : ℕ} (hx : Odd x)
    (h : y.gcd (nextValue x y) ≠ 1) : x ≠ y := by
  rintro rfl
  rw [nextValue_self x hx.pos, Nat.add_comm x 2, Nat.gcd_add_self_right] at h
  have ho := Nat.odd_iff.mp (hx.of_dvd_nat (Nat.gcd_dvd_left x 2))
  have hl := Nat.le_of_dvd (by decide : 0 < 2) (Nat.gcd_dvd_right x 2)
  omega

private def falls (x y : ℕ) : Prop :=
  let z := nextValue x y
  let w := nextValue y z
  let a := nextValue z w
  let b := nextValue w a
  x.gcd y ≠ 1 → y.gcd z ≠ 1 → z.gcd w ≠ 1 → w.gcd a ≠ 1 →
    a+b+1 < max x y

private instance (x y : ℕ) : Decidable (falls x y) := by
  unfold falls
  infer_instance

private theorem small_falls : ∀ i j : Fin 24, falls (2*i.val+1) (2*j.val+1) := by
  decide +kernel

/-- After four nonunit gcds, even a coprime update falls below the initial peak. -/
private theorem four_drop {x y z w a b : ℕ} (hx : Odd x) (hy : Odd y)
    (hz : Odd z) (hw : Odd w) (ha : Odd a)
    (Z : z = nextValue x y) (W : w = nextValue y z)
    (A : a = nextValue z w) (B : b = nextValue w a)
    (g₀ : x.gcd y ≠ 1) (g₁ : y.gcd z ≠ 1)
    (g₂ : z.gcd w ≠ 1) (g₃ : w.gcd a ≠ 1) :
    a+b+1 < max x y := by
  have L := contract_odd hx hy (before_nonunit hx (Z ▸ g₁)) g₀
  have M := contract_odd hy hz (before_nonunit hy (W ▸ g₂)) g₁
  have N := contract_odd hz hw (before_nonunit hz (A ▸ g₃)) g₂
  rw [← Z] at L
  rw [← W] at M
  rw [← A] at N
  by_cases hs : max x y < 48
  · subst b a w z
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    exact small_falls ⟨i, by omega⟩ ⟨j, by omega⟩ g₀ g₁ g₂ g₃
  by_cases e : w = a
  · rw [e, nextValue_self a ha.pos] at B
    omega
  have P := contract_odd hw ha e g₃
  rw [← B] at P
  omega

/-- Arbitrarily late, a coprime update attaining the minimum future coprime
output is followed within four steps by another coprime update. -/
theorem odd_short_gaps (x y N : ℕ) (hx : Odd x) (hy : Odd y) :
    ∃ n ≥ N, gcdAt x y n = 1 ∧
      (∀ j ≥ N, gcdAt x y j = 1 → term x y (n+2) ≤ term x y (j+2)) ∧
      ∃ m > n, m ≤ n+4 ∧ gcdAt x y m = 1 := by
  classical
  let a := term x y
  let g := gcdAt x y
  have odd (i : ℕ) : Odd (a i) := (odd_pair_at x y hx hy i).1
  have step (i : ℕ) : a (i+2) = nextValue (a i) (a (i+1)) := rfl
  have rise (i : ℕ) (hi : g i = 1) : a (i+2) = 1 + (a i + a (i+1)) := by
    change (a i).gcd (a (i+1)) = 1 at hi
    rw [step, nextValue, hi, Nat.div_one]
  have exists_min : ∃ v, ∃ n ≥ N, g n = 1 ∧ a (n+2) = v := by
    obtain ⟨i, hi, h⟩ := odd_gcd_one_returns x y N hx hy
    exact ⟨_, i, hi, h, rfl⟩
  obtain ⟨n, hn, gn, eq⟩ := Nat.find_spec exists_min
  have low (j : ℕ) (hj : N ≤ j) (gj : g j = 1) : a (n+2) ≤ a (j+2) := by
    rw [eq]
    exact Nat.find_min' exists_min ⟨j, hj, gj, rfl⟩
  refine ⟨n, hn, gn, low, ?_⟩
  have future : ∃ m, n+1 ≤ m ∧ g m = 1 := odd_gcd_one_returns x y (n+1) hx hy
  let m := Nat.find future
  obtain ⟨hm, gm⟩ := Nat.find_spec future
  change n+1 ≤ m at hm
  change g m = 1 at gm
  refine ⟨m, hm, ?_, gm⟩
  by_contra! long
  have gap (i : ℕ) (hi : n < i) (lt : i < m) : (a i).gcd (a (i+1)) ≠ 1 :=
    fun h => Nat.find_min future lt ⟨hi, h⟩
  have bound (i : ℕ) (hi : n+1 ≤ i) (lt : i ≤ m-4) :
      max (a i) (a (i+1)) ≤ a (n+2) := by
    induction i, hi using Nat.le_induction with
    | base =>
      have := rise n gn
      change max (a (n+1)) (a (n+2)) ≤ a (n+2)
      omega
    | succ i hi ih =>
      have prev := ih (by omega)
      have ne : a i ≠ a (i+1) := before_nonunit (odd i) (gap (i+1) (by omega) (by omega))
      have og := (odd i).of_dvd_nat (Nat.gcd_dvd_left (a i) (a (i+1)))
      have big : 2 ≤ (a i).gcd (a (i+1)) := by
        have := gap i hi (by omega)
        rw [Nat.odd_iff] at og
        omega
      have le : a (i+2) ≤ max (a i) (a (i+1)) :=
        nextValue_le_max _ _ ne big (og.add_odd (odd (i+2)))
      exact max_le ((le_max_right _ _).trans prev) (le.trans prev)
  let k := m-4
  have kl : n < k := by unfold k; omega
  have km : k+4 = m := by unfold k; omega
  have drop := four_drop (odd k) (odd (k+1)) (odd (k+2)) (odd (k+3)) (odd (k+4))
    (step k) (step (k+1)) (step (k+2)) (step (k+3))
    (gap k kl (by omega)) (gap (k+1) (by omega) (by omega))
    (gap (k+2) (by omega) (by omega)) (gap (k+3) (by omega) (by omega))
  have small := drop.trans_le (bound k kl le_rfl)
  rw [km, show k+3+2 = m+1 by omega] at small
  have := low m (by omega) gm
  rw [rise m gm] at this
  omega

#print axioms odd_short_gaps

private def nearby : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k+1, x, y =>
    let z := nextValue x y
    (x.gcd y == 1 && (y.gcd z == 1 || z.gcd (nextValue y z) == 1)) ||
      nearby k y z

set_option maxHeartbeats 4000000 in
private theorem small_nearby : ∀ i j : Fin 100,
    nearby 16 (2*i.val+1) (2*j.val+1) = true := by decide +kernel

private theorem triple_bound {x y z w v : ℕ} (hx : Odd x) (hy : Odd y)
    (hz : Odd z) (hw : Odd w) (hxy : x ≠ y) (hzw : z ≠ w)
    (g : x.gcd y ≠ 1) (h : z.gcd w ≠ 1)
    (Z : z = nextValue x y) (W : w = 1+(y+z)) (V : v = nextValue z w)
    (mass : x+3*y ≤ w+3*v+9) : x+y ≤ 200 := by
  have L := contract_odd hx hy hxy g
  have R := contract_odd hz hw hzw h
  rw [← Z] at L
  rw [← V] at R
  by_cases hg : 4 ≤ x.gcd y
  · have U := contract_bound (k := 4) le_rfl hx hy hxy hg
    rw [← Z] at U
    omega
  have hh : 4 ≤ z.gcd w := by
    have og := Nat.odd_iff.mp (hx.of_dvd_nat (Nat.gcd_dvd_left x y))
    have oh := Nat.odd_iff.mp (hz.of_dvd_nat (Nat.gcd_dvd_left z w))
    by_contra! hsmall
    have dy := Nat.gcd_dvd_right x y
    have dz := Nat.gcd_dvd_left z w
    have dw := Nat.gcd_dvd_right z w
    rw [show x.gcd y = 3 by omega] at dy
    rw [show z.gcd w = 3 by omega] at dz dw
    omega
  have U := contract_bound (k := 4) le_rfl hz hw hzw hh
  rw [← V] at U
  omega

/-- Coprime updates one or two steps apart occur arbitrarily late. -/
theorem odd_two_step_gaps (x y N : ℕ) (hx : Odd x) (hy : Odd y) :
    ∃ n ≥ N, gcdAt x y n = 1 ∧ (gcdAt x y (n+1) = 1 ∨ gcdAt x y (n+2) = 1) := by
  classical
  let a := term x y
  let g := fun i => (a i).gcd (a (i+1))
  let mass := fun i => a i + 3*a (i+1)
  have odd (i : ℕ) : Odd (a i) := (odd_pair_at x y hx hy i).1
  have step (i : ℕ) : a (i+2) = nextValue (a i) (a (i+1)) := rfl
  change ∃ n ≥ N, g n = 1 ∧ (g (n+1) = 1 ∨ g (n+2) = 1)
  by_contra! sep
  have large (i : ℕ) (hi : N ≤ i) : 200 < a i + a (i+1) := by
    have no (k j : ℕ) (hj : N ≤ j) : nearby k (a j) (a (j+1)) = false := by
      induction k generalizing j with
      | zero => rfl
      | succ k ih =>
        rw [nearby]
        change ((g j == 1 && (g (j+1) == 1 || g (j+2) == 1)) ||
          nearby k (a (j+1)) (a (j+2))) = false
        rw [ih (j+1) (by omega)]
        by_cases e : g j = 1
        · obtain ⟨u,v⟩ := sep j hj e
          simp [u,v]
        · simp [e]
    have hn := no 16 i hi
    obtain ⟨u, hu⟩ := odd i
    obtain ⟨v, hv⟩ := odd (i+1)
    by_contra! h
    rw [hu, hv] at hn
    exact Bool.false_ne_true (hn.symm.trans (small_nearby ⟨u, by omega⟩ ⟨v, by omega⟩))
  have ne (i : ℕ) (hi : N ≤ i) : a i ≠ a (i+1) := by
    intro e
    have h : g (i+1) = 1 := by
      by_contra bad
      exact before_nonunit (odd i) bad e
    have hn := (sep (i+1) (by omega) h).1
    have z := step i
    rw [← e, nextValue_self _ (odd i).pos] at z
    have w : a (i+3) = nextValue (a (i+1)) (a (i+2)) := step (i+1)
    change (a (i+1)).gcd (a (i+2)) = 1 at h
    simp only [nextValue, h, Nat.div_one] at w
    have d := Nat.gcd_dvd_left (a (i+2)) (a (i+3))
    have f := Nat.gcd_dvd_right (a (i+2)) (a (i+3))
    have one := Nat.dvd_sub (dvd_add d d) f
    rw [show a (i+2) + a (i+2) - a (i+3) = 1 by omega] at one
    exact hn (Nat.dvd_one.mp one)
  have ex : ∃ t, ∃ i ≥ N, g i ≠ 1 ∧ mass i = t := by
    by_cases h : g N = 1
    · exact ⟨_, N+1, by omega, (sep N le_rfl h).1, rfl⟩
    exact ⟨_, N, le_rfl, h, rfl⟩
  obtain ⟨n, hn, gn, eq⟩ := Nat.find_spec ex
  have low (j : ℕ) (hj : N ≤ j) (gj : g j ≠ 1) : mass n ≤ mass j := by
    rw [eq]
    exact Nat.find_min' ex ⟨j, hj, gj, rfl⟩
  have single (i : ℕ) (hi : N ≤ i) (gi : g i ≠ 1) (slack : mass i ≤ mass n + 9) :
      g (i+1) ≠ 1 ∧ mass (i+1) + a (i+1) ≤ mass i + 9 := by
    by_cases e : g (i+1) = 1
    · obtain ⟨u,v⟩ := sep (i+1) (by omega) e
      have W := step (i+1)
      change (a (i+1)).gcd (a (i+2)) = 1 at e
      simp only [nextValue, e, Nat.div_one] at W
      have bound := triple_bound (odd i) (odd (i+1)) (odd (i+2)) (odd (i+3))
        (ne i hi) (ne (i+2) (by omega)) gi u (step i) W (step (i+2))
        (slack.trans (Nat.add_le_add_right (low (i+3) (by omega) v) 9))
      exact False.elim ((large i hi).not_ge bound)
    have L := contract_odd (odd i) (odd (i+1)) (ne i hi) gi
    rw [← step i] at L
    refine ⟨e, ?_⟩
    change a (i+1) + 3*a (i+2) + a (i+1) ≤ a i + 3*a (i+1) + 9
    omega
  obtain ⟨u, h⟩ := single n hn gn (by omega)
  obtain ⟨v, j⟩ := single (n+1) (by omega) u (by omega)
  have := low (n+1+1) (by omega) v
  have := large (n+1) (by omega)
  omega

#print axioms odd_two_step_gaps
end A351871
