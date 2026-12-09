import Mathlib

namespace LonelyRunnerSieve

def Good (p t y : ℕ) : Prop :=
  p ≤ t * y % (8 * p) ∧ t * y % (8 * p) ≤ 7 * p

theorem good_reduce (p t y : ℕ) :
    Good p t (y % (8 * p)) ↔ Good p t y := by
  unfold Good
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem good_scale (p t u y : ℕ) :
    Good p t (u * y % (8 * p)) ↔ Good p (t * u) y := by
  rw [good_reduce]
  unfold Good
  rw [Nat.mul_assoc]

theorem good_reflect (p t y : ℕ) (hp : 0 < p) :
    Good p t (8 * p - y % (8 * p)) ↔ Good p t y := by
  let m := 8 * p
  let a := t * (m - y % m) % m
  let b := t * y % m
  have hm : 0 < m := by omega
  have ha : a < m := Nat.mod_lt _ hm
  have hb : b < m := Nat.mod_lt _ hm
  have hsum : (a + b) % m = 0 := by
    have hsplit := Nat.mod_add_div y m
    have hy := Nat.mod_lt y hm
    have hr : m - y % m + y = m + m * (y / m) := by omega
    dsimp [a, b]
    rw [← Nat.add_mod, ← Nat.mul_add, hr, Nat.add_comm m, ← Nat.mul_succ, ← Nat.mul_assoc]
    exact Nat.mod_eq_zero_of_dvd ⟨t * (y / m + 1), by simp only [Nat.succ_eq_add_one]; ac_rfl⟩
  change (p ≤ a ∧ a ≤ 7 * p) ↔ (p ≤ b ∧ b ≤ 7 * p)
  by_cases h : a + b < m
  · rw [Nat.mod_eq_of_lt h] at hsum
    omega
  · have hge : m ≤ a + b := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega : a + b - m < m)] at hsum
    omega

theorem dvd_reduce (p d y : ℕ) (hd : d ∣ 8 * p) :
    d ∣ y % (8 * p) ↔ d ∣ y := Nat.dvd_mod_iff hd


theorem dvd_reflect (p d y : ℕ) (hp : 0 < p) (hd : d ∣ 8 * p) :
    d ∣ 8 * p - y % (8 * p) ↔ d ∣ y := by
  rw [← dvd_reduce p d y hd]
  have hr : y % (8 * p) ≤ 8 * p := Nat.le_of_lt (Nat.mod_lt _ (by omega))
  constructor
  · intro h
    apply (Nat.dvd_add_iff_right h).mpr
    rwa [Nat.sub_add_cancel hr]
  · exact Nat.dvd_sub hd

private theorem residue_reflect (p r : ℕ) (hp : 0 < p)
    (hr : r ≤ 8 * p) (hn : r % p ≠ 0) :
    (8 * p - r) % p = p - r % p := by
  have ha := Nat.mod_lt (8 * p - r) hp
  have hb := Nat.mod_lt r hp
  have hsum : ((8 * p - r) % p + r % p) % p = 0 := by
    rw [← Nat.add_mod, Nat.sub_add_cancel hr, Nat.mul_mod_left]
  by_cases h : (8 * p - r) % p + r % p < p
  · rw [Nat.mod_eq_of_lt h] at hsum
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : p ≤ (8 * p - r) % p + r % p),
      Nat.mod_eq_of_lt (by omega : (8 * p - r) % p + r % p - p < p)] at hsum
    omega

def normalize (p y : ℕ) : ℕ :=
  let r := y % (8 * p)
  if r % p ≤ p / 2 then r else 8 * p - r

theorem good_normalize (p t y : ℕ) (hp : 0 < p) :
    Good p t (normalize p y) ↔ Good p t y := by
  dsimp only [normalize]
  split
  · exact good_reduce p t y
  · exact good_reflect p t y hp

theorem dvd_normalize (p d y : ℕ) (hp : 0 < p) (hd : d ∣ 8 * p) :
    d ∣ normalize p y ↔ d ∣ y := by
  dsimp only [normalize]
  split
  · exact dvd_reduce p d y hd
  · exact dvd_reflect p d y hp hd

theorem normalize_bounds (p y : ℕ) (hp : 0 < p) (hy : y % p ≠ 0) :
    normalize p y < 8 * p ∧ 1 ≤ normalize p y % p ∧ normalize p y % p ≤ p / 2 := by
  dsimp only [normalize]
  have hr := Nat.mod_lt y (show 0 < 8 * p by omega)
  have he : y % (8 * p) % p = y % p := Nat.mod_mod_of_dvd y (dvd_mul_left p 8)
  have hlt := Nat.mod_lt y hp
  have hpos : 0 < y % (8 * p) := by
    by_contra! h
    have hz : y % (8 * p) = 0 := by omega
    rw [hz, Nat.zero_mod] at he
    exact hy he.symm
  split
  · omega
  · rw [residue_reflect p _ hp hr.le (by rwa [he])]
    omega


theorem dvd_scale (p d u y : ℕ) (hd : d ∣ 8 * p) (hu : d.Coprime u) :
    d ∣ u * y % (8 * p) ↔ d ∣ y := by
  rw [dvd_reduce p d (u * y) hd]
  exact ⟨hu.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h u⟩

theorem same_residue_good (p t y z : ℕ) (he : y ≡ z [MOD 8 * p]) :
    Good p t y ↔ Good p t z := by
  have ht := he.mul_left t
  unfold Good
  rw [show t * y % (8 * p) = t * z % (8 * p) from ht]


theorem scale_even_anchor (p y : ℕ) (hp : p.Prime) (hc : Nat.Coprime 8 p)
    (hy : y % p ≠ 0) : ∃ u : ℕ, u % 8 = 1 ∧ (u * y) % p = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hz : (y : ZMod p) ≠ 0 := by
    intro h
    apply hy
    simpa [ZMod.val_natCast] using congrArg ZMod.val h
  let r := ((y : ZMod p)⁻¹).val
  have hr : (r * y) % p = 1 := by
    have he : (↑(r * y) : ZMod p) = 1 := by
      rw [Nat.cast_mul]
      dsimp [r]
      rw [ZMod.natCast_zmod_val]
      exact inv_mul_cancel₀ hz
    simpa only [ZMod.val_natCast, ZMod.val_one, Nat.mod_eq_of_lt hp.one_lt] using
      congrArg ZMod.val he
  let u := Nat.chineseRemainder hc 1 r
  have hmod := u.property.2.mul_right y
  change (u.val * y) % p = (r * y) % p at hmod
  exact ⟨u, u.property.1, hmod.trans hr⟩

theorem scale_odd_anchor (p y : ℕ) (hc : Nat.Coprime 8 p) (hy : ¬2 ∣ y) :
    ∃ u : ℕ, u ≡ 1 [MOD p] ∧ (u * y) % 8 = 1 := by
  have hodd : ¬2 ∣ y % 8 := by
    rwa [Nat.dvd_mod_iff (by decide : 2 ∣ 8)]
  have hs : (y % 8 * (y % 8)) % 8 = 1 := by
    have hb := Nat.mod_lt y (by decide : 0 < 8)
    generalize y % 8 = r at hodd hb ⊢
    interval_cases r <;> first | contradiction | decide
  let u := Nat.chineseRemainder hc (y % 8) 1
  refine ⟨u, u.property.2, ?_⟩
  rw [Nat.mul_mod, u.property.1, Nat.mod_mod]
  exact hs

end LonelyRunnerSieve
