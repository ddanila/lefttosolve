import OMAStatements.S_oeis_a351871

open OMA.S_oeis_a351871

namespace A351871

private def linear : ℕ → ℕ × ℕ
  | 0 => (6, 18)
  | n + 1 => ((linear n).2, (linear n).1 + (linear n).2)

private def residues (p : ℕ) : ℕ → ℕ × ℕ
  | 0 => (6 % p, 18 % p)
  | n + 1 => ((residues p n).2, ((residues p n).1 + (residues p n).2) % p)

private theorem residues_linear (p n : ℕ) :
    residues p n = ((linear n).1 % p, (linear n).2 % p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [residues, ih, linear]
    rw [← Nat.add_mod]

private theorem residues_periodic (p period : ℕ) (h : residues p period = residues p 0)
    (n : ℕ) : residues p (period + n) = residues p n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact congrArg (fun s : ℕ × ℕ => (s.2, (s.1 + s.2) % p)) ih

private theorem avoids_one (p period : ℕ) (hp : 0 < period)
    (hreturn : residues p period = residues p 0)
    (hcheck : ∀ n : Fin period, residues p n ≠ (1, 1)) (n : ℕ) :
    residues p n ≠ (1, 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < period
    · exact hcheck ⟨n, hn⟩
    · have heq : period + (n - period) = n := by omega
      rw [← heq, residues_periodic p period hreturn]
      exact ih _ (by omega)

set_option maxRecDepth 4096 in
private theorem avoids_small_primes (p : ℕ) (hp : p = 179 ∨ p = 181) (n : ℕ) :
    residues p n ≠ (1, 1) := by
  rcases hp with rfl | rfl
  · exact avoids_one 179 178 (by decide) (by decide) (by decide) n
  · exact avoids_one 181 90 (by decide) (by decide) (by decide) n

private theorem linear_positive (n : ℕ) : 2 ≤ (linear n).1 ∧ 2 ≤ (linear n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [linear]
    omega

private theorem invariant (n : ℕ) :
    let u := (linear n).1
    let v := (linear n).2
    u ^ 2 + u * v + 180 = v ^ 2 ∨ u ^ 2 + u * v = v ^ 2 + 180 := by
  induction n with
  | zero => decide
  | succ n ih =>
    dsimp only [linear]
    rcases ih with h | h
    · right
      nlinarith only [h]
    · left
      nlinarith only [h]

private theorem mod_one {p u : ℕ} (hp : p.Prime) (hu : 1 ≤ u) (hd : p ∣ u - 1) :
    u % p = 1 := by
  calc
    u % p = ((u - 1) + 1) % p := by rw [Nat.sub_add_cancel hu]
    _ = 1 := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod,
                     Nat.mod_eq_of_lt hp.one_lt]

private theorem possible_prime (p n : ℕ) (hu : (linear n).1 % p = 1)
    (hv : (linear n).2 % p = 1) (hp : p.Prime) : p = 179 ∨ p = 181 := by
  have hU : ((linear n).1 : ZMod p) = 1 := by
    rw [← ZMod.natCast_mod, hu, Nat.cast_one]
  have hV : ((linear n).2 : ZMod p) = 1 := by
    rw [← ZMod.natCast_mod, hv, Nat.cast_one]
  rcases invariant n with h | h
  · have hc := congrArg (Nat.castRingHom (ZMod p)) h
    push_cast at hc
    rw [hU, hV] at hc
    have hz : (181 : ZMod p) = 0 := by linear_combination hc
    right
    exact ((Nat.dvd_prime (by norm_num : Nat.Prime 181)).mp
      ((ZMod.natCast_eq_zero_iff 181 p).mp hz)).resolve_left hp.ne_one
  · have hc := congrArg (Nat.castRingHom (ZMod p)) h
    push_cast at hc
    rw [hU, hV] at hc
    have hz : (179 : ZMod p) = 0 := by linear_combination -hc
    left
    exact ((Nat.dvd_prime (by norm_num : Nat.Prime 179)).mp
      ((ZMod.natCast_eq_zero_iff 179 p).mp hz)).resolve_left hp.ne_one

private theorem gcd_one (n : ℕ) :
    ((linear n).1 - 1).gcd ((linear n).2 - 1) = 1 := by
  by_contra h
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
  have hpos := linear_positive n
  have hu := mod_one hp (by omega) (hd.trans (Nat.gcd_dvd_left _ _))
  have hv := mod_one hp (by omega) (hd.trans (Nat.gcd_dvd_right _ _))
  apply avoids_small_primes p (possible_prime p n hu hv hp) n
  rw [residues_linear, hu, hv]

private theorem seed_state (n : ℕ) :
    st 5 17 n = ((linear n).1 - 1, (linear n).2 - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hpos := linear_positive n
    simp only [st, ih, linear, gcd_one, Nat.div_one]
    congr 1
    omega

/-- The seed (5,17) grows without ever using a gcd larger than one. -/
theorem seed_five_seventeen_diverges :
    Filter.Tendsto (term 5 17) Filter.atTop Filter.atTop := by
  apply StrictMono.tendsto_atTop
  apply strictMono_nat_of_lt_succ
  have hlt (n : ℕ) : (linear n).1 < (linear n).2 := by
    induction n with
    | zero => decide
    | succ n ih =>
      have hpos := linear_positive n
      simp only [linear]
      omega
  intro n
  simp only [term, seed_state, linear]
  have hpos := linear_positive n
  have h := hlt n
  omega

end A351871
