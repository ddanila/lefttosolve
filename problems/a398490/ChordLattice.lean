import OMAStatements.S_oeis_a398490

namespace A398490

/-- A short nonzero lattice vector fixes the direction of every solution with the
same modular root. -/
theorem chord_lattice_collinear {d M a b u v r : ℤ}
    (hd : 0 < d) (hM : 0 < M)
    (hnorm : a^2 + d * b^2 = M^2)
    (hbound : u^2 + d * v^2 ≤ d * M^2)
    (hstrict : u^2 + d * v^2 < d * M^2 ∨ u*a + d*v*b ≠ 0)
    (hchord : M^2 ∣ a - r*b) (hvector : M^2 ∣ u - r*v) :
    u*b = v*a := by
  obtain ⟨c, hc⟩ := hchord
  obtain ⟨e, he⟩ := hvector
  have hdet : u*b - v*a = M^2 * (e*b - v*c) := by
    calc
      _ = (u - r*v)*b - v*(a - r*b) := by ring
      _ = _ := by rw [he, hc]; ring
  have hidentity :
      d * (u*b - v*a)^2 + (u*a + d*v*b)^2 =
        (u^2 + d*v^2) * (a^2 + d*b^2) := by ring
  have hpos : 0 < M^2 := by positivity
  have hlt : d * (u*b - v*a)^2 < d * M^2 * M^2 := by
    rw [hnorm] at hidentity
    rcases hstrict with hsmall | hdot
    · have hlt' := mul_lt_mul_of_pos_right hsmall hpos
      linarith [sq_nonneg (u*a + d*v*b)]
    · have hle := mul_le_mul_of_nonneg_right hbound hpos.le
      linarith [sq_pos_of_ne_zero hdot]
  by_contra hne
  have hk : e*b - v*c ≠ 0 := by
    intro hz
    exact hne (sub_eq_zero.mp (by simpa [hz] using hdet))
  have hksq : 1 ≤ (e*b - v*c)^2 := by
    have := sq_pos_of_ne_zero hk
    omega
  have hlo := mul_le_mul_of_nonneg_left hksq (show 0 ≤ d * M^2 * M^2 by positivity)
  rw [hdet, mul_pow] at hlt
  nlinarith

/-- Coprime nonnegative coordinates make the lattice direction unique. -/
theorem primitive_direction_eq {a b u v : ℕ}
    (ha : 0 < a) (hab : a.Coprime b) (huv : u.Coprime v)
    (h : u*b = v*a) : a = u ∧ b = v := by
  have hau : a ∣ u := hab.dvd_mul_right.mp (h.symm ▸ dvd_mul_left a v)
  have hua : u ∣ a := huv.dvd_mul_left.mp (h ▸ dvd_mul_right u b)
  have he := Nat.dvd_antisymm hau hua
  refine ⟨he, Nat.mul_left_cancel ha ?_⟩
  simpa [← he, Nat.mul_comm v a] using h

/-- Lift all roots of −d modulo successive powers of p. -/
def liftedRoots (d p : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | e + 1 =>
    ((liftedRoots d p e).flatMap fun a =>
      (List.range p).map fun b => a + p^e * b).filter
        fun r => (r*r + d) % p^(e+1) == 0

/-- Every modular root is covered by the successive-digit enumeration. -/
theorem mem_liftedRoots {d p : ℕ} (hp : 0 < p) (e r : ℕ)
    (hr : r < p^e) (hroot : (r*r+d) % p^e = 0) :
    r ∈ liftedRoots d p e := by
  induction e generalizing r with
  | zero =>
    have hz : r = 0 := by simpa using hr
    simp [liftedRoots, hz]
  | succ e ih =>
    have hp' : 0 < p^e := pow_pos hp _
    have hrq : r / p^e < p := (Nat.div_lt_iff_lt_mul hp').2
      (by simpa [pow_succ, Nat.mul_comm] using hr)
    have he : r*r+d ≡ 0 [MOD p^(e+1)] := by simpa [Nat.ModEq] using hroot
    have hpdiv : p^e ∣ p^(e+1) := by rw [pow_succ]; exact dvd_mul_right _ _
    have ht := ((Nat.mod_modEq r (p^e)).mul (Nat.mod_modEq r (p^e))).add (Nat.ModEq.refl d)
    have hsmall : ((r % p^e)*(r % p^e)+d) % p^e = 0 := by
      simpa [Nat.ModEq] using ht.trans (he.of_dvd hpdiv)
    unfold liftedRoots
    refine List.mem_filter.mpr ⟨?_, by simpa using hroot⟩
    refine List.mem_flatMap.mpr ⟨r % p^e, ih _ (Nat.mod_lt _ hp') hsmall, ?_⟩
    refine List.mem_map.mpr ⟨r / p^e, List.mem_range.mpr hrq, ?_⟩
    simpa only [Nat.add_comm] using Nat.div_add_mod r (p^e)

end A398490
