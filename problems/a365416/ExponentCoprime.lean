import Mathlib

namespace A365416

/-- Two powers of exponent at least two with bases at least two cannot
differ by just two. -/
private theorem common_power_gap {u v d : ℕ} (hu : 2 ≤ u) (hd : 2 ≤ d)
    (h : v^d = u^d + 2) : False := by
  have huv : u < v := by
    by_contra! hle
    have H := Nat.pow_le_pow_left hle d
    omega
  have hstep := Nat.pow_le_pow_left (show u+1 ≤ v by omega) d
  have lower := pow_add_mul_le_add_pow (R := ℕ) (a := u) (b := 1)
    (Nat.zero_le _) (Nat.zero_le _) d
  have ht : 2 ≤ u^(d-1) := by
    calc
      2 ≤ u := hu
      _ = u^1 := by simp
      _ ≤ u^(d-1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hmul := Nat.mul_le_mul hd ht
  simp only [Nat.cast_id, mul_one] at lower
  omega

/-- The exponents in any difference-two pair of nontrivial powers are coprime. -/
theorem coprime_exponents {p q a b : ℕ} (hp : 2 ≤ p) (ha : 0 < a)
    (h : q^b = p^a + 2) : a.Coprime b := by
  let d := a.gcd b
  have hda : d ∣ a := Nat.gcd_dvd_left a b
  have hdb : d ∣ b := Nat.gcd_dvd_right a b
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hda ha
  by_contra! hc
  change d ≠ 1 at hc
  obtain ⟨r, hr⟩ := hda
  obtain ⟨s, hs⟩ := hdb
  have hrpos : 0 < r := by
    by_contra! hn
    simp [show r = 0 by omega] at hr
    omega
  apply common_power_gap (u := p^r) (v := q^s) (d := d)
  · calc
      2 ≤ p := hp
      _ = p^1 := by simp
      _ ≤ p^r := Nat.pow_le_pow_right (by omega) (by omega)
  · omega
  · rw [← pow_mul, ← pow_mul, Nat.mul_comm s d, Nat.mul_comm r d, ← hs, ← hr]
    exact h

#print axioms coprime_exponents

end A365416
