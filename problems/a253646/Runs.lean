import Mathlib

-- Inspired by @ordinarybob's desk note #1161911 on rational leading blocks.
-- Here the repeated digits can have arbitrary digits both above and below.
namespace Runs

private theorem table : ∀ r : Fin 81, r.val % 3 ≠ 0 →
    ∃ i : Fin 9, (r.val * 10^9 / 81 / 10^i.val) % 10 = 0 := by
  decide +kernel

private theorem digit {y j : ℕ} (hy : 10^j ≤ y) (hz : y / 10^j % 10 = 0) :
    0 ∈ Nat.digits 10 y := by
  induction j generalizing y with
  | zero =>
    simp only [pow_zero, Nat.div_one] at hy hz
    rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : y ≠ 0)]
    exact List.mem_cons.mpr (.inl hz.symm)
  | succ j ih =>
    rw [pow_succ] at hy hz
    have hp : 0 < 10^j := by positivity
    rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : y ≠ 0)]
    apply List.mem_cons_of_mem
    apply ih
    · exact (Nat.le_div_iff_mul_le (by decide)).mpr hy
    · rwa [Nat.div_div_eq_div_mul, Nat.mul_comm 10]

theorem obstruction (y s A b : ℕ) (hy : 10^(s+9) ≤ y)
    (eq : 81*y = A * 10^(s+9) + b) (hb : b < 10^s) (ha : A % 3 ≠ 0) :
    0 ∈ Nat.digits 10 y := by
  have pos : 0 < 10^s := by positivity
  have hdiv : y / 10^s = A * 10^9 / 81 := by
    calc
      _ = 81*y / 10^s / 81 := by
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm _ 81, ← Nat.div_div_eq_div_mul,
          Nat.mul_div_cancel_left _ (by decide)]
      _ = _ := by
        rw [eq, pow_add, ← mul_assoc, mul_right_comm A, Nat.add_comm,
          Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt hb, zero_add]
  obtain ⟨i, hi⟩ := table ⟨A % 81, by omega⟩ (by simp; omega)
  change A % 81 * 10^9 / 81 / 10^i.val % 10 = 0 at hi
  apply digit (j := s+i.val) ((Nat.pow_le_pow_right (by decide) (by omega)).trans hy)
  rw [pow_add, ← Nat.div_div_eq_div_mul, hdiv]
  have decomp : A * 10^9 / 81 = A % 81 * 10^9 / 81 + A / 81 * 10^9 := by omega
  have dvd : 10^i.val * 10 ∣ 10^9 := by
    rw [← pow_succ]
    exact pow_dvd_pow _ i.isLt
  have mod : A * 10^9 / 81 ≡ A % 81 * 10^9 / 81 [MOD 10^i.val * 10] := by
    rw [decomp]
    simpa using Nat.ModEq.add_left (A % 81 * 10^9 / 81) (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right dvd (A / 81)))
  rw [← Nat.mod_mul_right_div_self, mod, Nat.mod_mul_right_div_self]
  exact hi

private theorem square {x u v M : ℕ} (h : x + u ≡ v [MOD M]) :
    x^2 ≡ Nat.dist u v ^ 2 [MOD M] := by
  apply Nat.ModEq.add_right_cancel' (2*u*v)
  calc
    _ ≡ x^2 + 2*u*(x+u) [MOD M] := (h.symm.mul_left _).add_left _
    _ = (x+u)^2 + u^2 := by ring
    _ ≡ v^2 + u^2 [MOD M] := (h.pow 2).add_right _
    _ = _ := by
      rcases le_total u v with huv | huv
      · rw [Nat.dist_eq_sub_of_le huv]
        obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le huv
        rw [Nat.add_sub_cancel_left]; ring
      · rw [Nat.dist_eq_sub_of_le_right huv]
        obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le huv
        rw [Nat.add_sub_cancel_left]; ring

private theorem unit {y s b : ℕ} (hy : 10^(s+9) ≤ y)
    (h : 81*y ≡ b [MOD 10^(s+9)]) (hb : b < 10^s) (hu : ¬ 3 ∣ b) :
    0 ∈ Nat.digits 10 y := by
  have lt : b < 10^(s+9) := hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have eq := Nat.div_add_mod (81*y) (10^(s+9))
  rw [h, Nat.mod_eq_of_lt lt, mul_comm] at eq
  refine obstruction y s _ b hy eq.symm hb ?_
  intro bad
  have hd := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero bad) (10^(s+9))
  have hd3 := Nat.mod_eq_zero_of_dvd hd
  omega

private theorem small {y b s : ℕ} (hy : 10^(s+9) ≤ y)
    (h : y ≡ b [MOD 10^(s+9)]) (hb : b < 10^s) : 0 ∈ Nat.digits 10 y := by
  have le : 10^s ≤ 10^(s+9) := Nat.pow_le_pow_right (by decide) (by omega)
  apply digit (le.trans hy)
  have he := h.of_dvd (show 10^s * 10 ∣ 10^(s+9) by
    rw [← pow_succ]; exact pow_dvd_pow _ (by omega))
  rw [← Nat.mod_mul_right_div_self, he, Nat.mod_eq_of_lt (by omega : b < 10^s * 10),
    Nat.div_eq_of_lt hb]

private theorem bound {t r d : ℕ} (hr : r < 10^t) (hd : d ≤ 9) :
    Nat.dist (d * 10^t) (9*r) ^ 2 < 10^(4*t+2) := by
  have a := Nat.mul_le_mul_right (10^t) hd
  have b : Nat.dist (d * 10^t) (9*r) < 10^(t+1) := by
    rw [pow_succ, Nat.dist]; omega
  apply lt_of_lt_of_le (Nat.pow_lt_pow_left b (by decide : 2 ≠ 0))
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem nondiv {d t v : ℕ} (hd : ¬ 3 ∣ d) (hv : 3 ∣ v) :
    ¬ 3 ∣ Nat.dist (d * 10^t) v := by
  have h : ¬ 3 ∣ d * 10^t := by
    intro ht
    rcases (by decide : Nat.Prime 3).dvd_mul.mp ht with h | h
    · exact hd h
    · exact (by decide : ¬ 3 ∣ 10) ((by decide : Nat.Prime 3).dvd_of_dvd_pow h)
  unfold Nat.dist
  omega

/-- A run of 3t+11 copies of d above a t-digit suffix r forces a zero
in the square or fourth power. The congruence encodes the run after
multiplication by 9. There is no restriction on the higher digits. -/
theorem repeated {n t d r : ℕ} (hr : r < 10^t) (hd : 1 ≤ d) (hd' : d ≤ 9)
    (hn : 10^(4*t+10) ≤ n)
    (run : 9*n + d*10^t ≡ 9*r [MOD 10^(4*t+2+9)]) :
    0 ∈ Nat.digits 10 (n^2) ∨ 0 ∈ Nat.digits 10 (n^4) := by
  have high (k : ℕ) (hk : 2 ≤ k) : 10^(4*t+2+9) ≤ n^k := by
    refine le_trans ?_ (Nat.pow_le_pow_left hn k)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide)
      (by have := Nat.mul_le_mul_left (4*t+10) hk; omega)
  by_cases h : 3 ∣ d
  · obtain ⟨e, rfl⟩ := h
    have eq : 3*n + e*10^t ≡ 3*r [MOD 10^(4*t+2+9)] := by
      apply Nat.ModEq.cancel_left_of_coprime
        ((by decide : Nat.Coprime 10 3).pow_left _).gcd_eq_one
      convert run using 1 <;> ring
    by_cases he : 3 ∣ e
    · have h9 : e = 3 := by omega
      subst e
      have eq' : n + 10^t ≡ r [MOD 10^(4*t+2+9)] := by
        apply Nat.ModEq.cancel_left_of_coprime
          ((by decide : Nat.Coprime 10 3).pow_left _).gcd_eq_one
        convert eq using 1
        ring
      left
      apply small (high 2 le_rfl) (square eq')
      have lt : Nat.dist (10^t) r < 10^(t+1) := by rw [Nat.dist, pow_succ]; omega
      apply lt_of_lt_of_le (Nat.pow_lt_pow_left lt (by decide : 2 ≠ 0))
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · right
      have sq := (square eq).pow 2
      rw [← pow_mul, ← pow_mul, mul_pow] at sq
      change 81 * n^4 ≡ Nat.dist (e*10^t) (3*r)^4 [MOD 10^(4*t+2+9)] at sq
      apply unit (high 4 (by decide)) sq
      · have le := Nat.mul_le_mul_right (10^t) (show e ≤ 2 by omega)
        have lt : Nat.dist (e*10^t) (3*r) < 3*10^t := by
          rw [Nat.dist]
          omega
        apply lt_of_lt_of_le (Nat.pow_lt_pow_left lt (by decide : 4 ≠ 0))
        rw [mul_pow, pow_add, mul_comm 4 t, pow_mul, mul_comm (3^4)]
        exact Nat.mul_le_mul_left _ (by decide)
      · exact fun hz => nondiv he (dvd_mul_right 3 r)
          ((by decide : Nat.Prime 3).dvd_of_dvd_pow hz)
  · left
    have sq := square run
    rw [mul_pow] at sq
    apply unit (high 2 le_rfl) sq (bound hr hd')
    exact fun hz => nondiv h (show 3 ∣ 9*r by omega)
      ((by decide : Nat.Prime 3).dvd_of_dvd_pow hz)

/-- If n is made of prefix a, L copies of d, and a t-place suffix r,
the run cannot be longer than 3t+10 when powers 1 through 6 are zeroless.
Multiplying by 9 clears the denominator of the repunit. -/
theorem run_bound {n a d L t r : ℕ} (hr : r < 10^t) (hd : 1 ≤ d) (hd' : d ≤ 9)
    (form : 9*n + d*10^t = (9*a+d)*10^(t+L) + 9*r)
    (valid : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → 0 ∉ Nat.digits 10 (n^k)) :
    L ≤ 3*t+10 := by
  by_contra! h
  have large : 4*t+2+9 ≤ t+L := by omega
  have hn : 10^(4*t+10) ≤ n := by
    have hi := Nat.pow_le_pow_right (by decide : 0 < 10) large
    rw [show 4*t+2+9 = (4*t+10)+1 by omega, pow_succ] at hi
    have h1 := Nat.mul_le_mul_right (10^(t+L)) (show 1 ≤ 9*a+d by omega)
    have h2 := Nat.mul_le_mul_right (10^t) hd'
    have h3 := Nat.pow_le_pow_right (by decide : 0 < 10) (show t+1 ≤ 4*t+10 by omega)
    rw [pow_succ] at h3
    omega
  have run : 9*n + d*10^t ≡ 9*r [MOD 10^(4*t+2+9)] := by
    rw [form]
    have dvd : 10^(4*t+2+9) ∣ (9*a+d)*10^(t+L) :=
      dvd_mul_of_dvd_right (pow_dvd_pow _ large) _
    simpa using (Nat.modEq_zero_iff_dvd.mpr dvd).add_right (9*r)
  exact (repeated hr hd hd' hn run).elim (valid 2 (by decide) (by decide))
    (valid 4 (by decide) (by decide))

end Runs
