import ChordLattice

namespace A398490

private def combineRoots {m n : ℕ} (coprime : m.Coprime n)
    (left right : List ℕ) : List ℕ :=
  left.flatMap fun a => right.map fun b => (Nat.chineseRemainder coprime a b).val

private def CompleteRoots (d m : ℕ) (roots : List ℕ) : Prop :=
  ∀ r < m, (r*r+d) % m = 0 → r ∈ roots

private theorem complete_combine {d m n : ℕ} {left right : List ℕ}
    (hm : 0 < m) (hn : 0 < n) (coprime : m.Coprime n)
    (hl : CompleteRoots d m left) (hr : CompleteRoots d n right) :
    CompleteRoots d (m*n) (combineRoots coprime left right) := by
  intro r hlt hroot
  have hmod : r*r+d ≡ 0 [MOD m*n] := by simpa [Nat.ModEq] using hroot
  have hlmod := hmod.of_dvd (dvd_mul_right m n)
  have hrmod := hmod.of_dvd (dvd_mul_left n m)
  have roots_mod {p : ℕ} (hp : r*r+d ≡ 0 [MOD p]) :
      ((r%p)*(r%p)+d) % p = 0 := by
    have hv := ((Nat.mod_modEq r p).mul (Nat.mod_modEq r p)).add (Nat.ModEq.refl d)
    simpa [Nat.ModEq] using hv.trans hp
  have hleft := hl (r%m) (Nat.mod_lt _ hm) (roots_mod hlmod)
  have hright := hr (r%n) (Nat.mod_lt _ hn) (roots_mod hrmod)
  have hcong := Nat.chineseRemainder_modEq_unique coprime
    (Nat.mod_modEq r m).symm (Nat.mod_modEq r n).symm
  refine List.mem_flatMap.mpr ⟨r%m, hleft, List.mem_map.mpr ⟨r%n, hright, ?_⟩⟩
  exact (hcong.eq_of_lt_of_lt hlt
    (Nat.chineseRemainder_lt_mul coprime _ _ hm.ne' hn.ne')).symm

private theorem split_dvd_mul {a b x : ℕ} (hab : a.Coprime b) (hx : x ∣ a*b) :
    ∃ u v : ℕ, u ∣ a ∧ v ∣ b ∧ x = u*v := by
  exact ⟨x.gcd a, x.gcd b, Nat.gcd_dvd_right _ _, Nat.gcd_dvd_right _ _,
    ((Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hab).2 hx).symm⟩

/-- Every denominator dividing twice the candidate radius has the enumerated
prime-power form. -/
theorem denominator_powers {M : ℕ} (hM : M ∣ 2 * 20119349125) :
    ∃ e₂ e₅ e₁₇ e₁₈₁ : ℕ,
      e₂ ≤ 1 ∧ e₅ ≤ 3 ∧ e₁₇ ≤ 3 ∧ e₁₈₁ ≤ 2 ∧
      M = 2^e₂ * 5^e₅ * 17^e₁₇ * 181^e₁₈₁ := by
  change M ∣ 2^1 * 5^3 * 17^3 * 181^2 at hM
  obtain ⟨x, y, hx, hy, hm⟩ := split_dvd_mul
    (by decide : (2^1 * 5^3 * 17^3).Coprime (181^2)) hM
  obtain ⟨u, v, hu, hv, hxy⟩ := split_dvd_mul
    (by decide : (2^1 * 5^3).Coprime (17^3)) hx
  obtain ⟨s, t, hs, ht, huv⟩ := split_dvd_mul
    (by decide : (2^1).Coprime (5^3)) hu
  obtain ⟨e₂, b₂, hs'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hs
  obtain ⟨e₅, b₅, ht'⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).1 ht
  obtain ⟨e₁₇, b₁₇, hv'⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 17)).1 hv
  obtain ⟨e₁₈₁, b₁₈₁, hy'⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 181)).1 hy
  exact ⟨e₂, e₅, e₁₇, e₁₈₁, b₂, b₅, b₁₇, b₁₈₁,
    by rw [hm, hxy, huv, hs', ht', hv', hy']⟩

private theorem coprime₂₅ (a b : ℕ) : (2^a).Coprime (5^b) :=
  Nat.Coprime.pow a b (by decide)

private theorem coprime₂₅₁₇ (a b c : ℕ) :
    (2^a * 5^b).Coprime (17^c) :=
  (Nat.Coprime.pow a c (by decide)).mul_left (Nat.Coprime.pow b c (by decide))

private theorem coprime₂₅₁₇₁₈₁ (a b c e : ℕ) :
    (2^a * 5^b * 17^c).Coprime (181^e) :=
  ((Nat.Coprime.pow a e (by decide)).mul_left (Nat.Coprime.pow b e (by decide))).mul_left
    (Nat.Coprime.pow c e (by decide))

/-- Combine four root lists for these powers of the fixed primes. -/
def combineDenominatorRoots (a b c e : ℕ) (roots₂ roots₅ roots₁₇ roots₁₈₁ : List ℕ) : List ℕ :=
  combineRoots (coprime₂₅₁₇₁₈₁ a b c e)
    (combineRoots (coprime₂₅₁₇ a b c)
      (combineRoots (coprime₂₅ a b) roots₂ roots₅) roots₁₇) roots₁₈₁

/-- All square roots for the denominator with these prime exponents. -/
def denominatorRoots (d a b c e : ℕ) : List ℕ :=
  combineDenominatorRoots a b c e
    (liftedRoots d 2 a) (liftedRoots d 5 b) (liftedRoots d 17 c) (liftedRoots d 181 e)

theorem mem_denominatorRoots {d a b c e r : ℕ}
    (hlt : r < 2^a * 5^b * 17^c * 181^e)
    (hroot : (r*r+d) % (2^a * 5^b * 17^c * 181^e) = 0) :
    r ∈ denominatorRoots d a b c e := by
  unfold denominatorRoots combineDenominatorRoots
  apply complete_combine (by positivity) (by positivity)
  · apply complete_combine (by positivity) (by positivity)
    · apply complete_combine (by positivity) (by positivity)
      · exact mem_liftedRoots (by decide) a
      · exact mem_liftedRoots (by decide) b
    · exact mem_liftedRoots (by decide) c
  · exact mem_liftedRoots (by decide) e
  · exact hlt
  · exact hroot

/-- A primitive solution produces a bounded modular root and the lattice
congruence needed by the short-vector test. -/
theorem primitive_chord_root {a b d M : ℕ} (hM : 0 < M) (hab : a.Coprime b)
    (hnorm : a^2 + d*b^2 = M^2) :
    ∃ r : ℕ, r < M^2 ∧ (r*r+d) % M^2 = 0 ∧
      (M : ℤ)^2 ∣ (a : ℤ) - (r : ℤ)*(b : ℤ) := by
  have hb : b.Coprime M := by
    apply Nat.coprime_of_dvd
    intro p hp hpb hpM
    have hpb2 := dvd_pow hpb (by decide : 2 ≠ 0)
    have hpM2 := dvd_pow hpM (by decide : 2 ≠ 0)
    have hpa2 : p ∣ a^2 := by
      apply (Nat.dvd_add_iff_left (dvd_trans hpb2 (dvd_mul_left _ d))).mpr
      rw [hnorm]
      exact hpM2
    have hpa := hp.dvd_of_dvd_pow hpa2
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hab hpa hpb)
  let _ : NeZero (M^2) := ⟨pow_ne_zero _ hM.ne'⟩
  let u : (ZMod (M^2))ˣ := ZMod.unitOfCoprime b (hb.pow_right 2)
  let x : ZMod (M^2) := (a : ZMod (M^2)) * ↑u⁻¹
  have hu : (↑u : ZMod (M^2)) = b := ZMod.coe_unitOfCoprime _ _
  have hmul : (b : ZMod (M^2)) * ↑u⁻¹ = 1 := by rw [← hu, Units.mul_inv]
  have hx : x * (b : ZMod (M^2)) = a := by
    unfold x
    rw [mul_assoc, mul_comm (↑u⁻¹ : ZMod (M^2)), hmul, mul_one]
  have hzero : (a : ZMod (M^2))^2 + (d : ZMod (M^2))*(b : ZMod (M^2))^2 = 0 := by
    exact_mod_cast (show ((a^2+d*b^2 : ℕ) : ZMod (M^2)) = 0 by
      rw [hnorm, ZMod.natCast_self])
  have he : x*x + (d : ZMod (M^2)) = 0 := by
    calc
      _ = (x*x + (d : ZMod (M^2))) * ((b : ZMod (M^2)) * ↑u⁻¹)^2 := by rw [hmul]; simp
      _ = ((x * (b : ZMod (M^2)))^2 + (d : ZMod (M^2))*(b : ZMod (M^2))^2) *
          (↑u⁻¹ : ZMod (M^2))^2 := by ring
      _ = 0 := by rw [hx, hzero, zero_mul]
  refine ⟨x.val, ZMod.val_lt x, ?_, ?_⟩
  · have hmod := (ZMod.natCast_eq_natCast_iff (x.val*x.val+d) 0 (M^2)).mp
      (by push_cast; rw [ZMod.natCast_zmod_val]; exact he)
    simpa [Nat.ModEq] using hmod
  · have hrel := (ZMod.natCast_eq_natCast_iff (x.val*b) a (M^2)).mp
      (by push_cast; rw [ZMod.natCast_zmod_val]; exact hx)
    exact_mod_cast (Nat.modEq_iff_dvd.mp hrel)

/-- The root of any primitive chord at the counterexample radius is covered by
one of the finitely many lists of CRT residues. -/
theorem chord_root_in_enumeration {a b d M : ℕ}
    (hM : 0 < M) (hdiv : M ∣ 2 * 20119349125) (hab : a.Coprime b)
    (hnorm : a^2 + d*b^2 = M^2) :
    ∃ e₂ e₅ e₁₇ e₁₈₁ r : ℕ,
      e₂ ≤ 1 ∧ e₅ ≤ 3 ∧ e₁₇ ≤ 3 ∧ e₁₈₁ ≤ 2 ∧
      M = 2^e₂ * 5^e₅ * 17^e₁₇ * 181^e₁₈₁ ∧
      r ∈ denominatorRoots d (e₂*2) (e₅*2) (e₁₇*2) (e₁₈₁*2) ∧
      (M : ℤ)^2 ∣ (a : ℤ) - (r : ℤ)*(b : ℤ) := by
  obtain ⟨e₂, e₅, e₁₇, e₁₈₁, h₂, h₅, h₁₇, h₁₈₁, hm⟩ := denominator_powers hdiv
  obtain ⟨r, hr, hz, hd⟩ := primitive_chord_root hM hab hnorm
  have he : M^2 = 2^(e₂*2) * 5^(e₅*2) * 17^(e₁₇*2) * 181^(e₁₈₁*2) := by
    rw [hm]
    simp only [mul_pow, pow_mul]
  rw [he] at hr hz
  exact ⟨e₂, e₅, e₁₇, e₁₈₁, r, h₂, h₅, h₁₇, h₁₈₁, hm,
    mem_denominatorRoots hr hz, hd⟩

end A398490
