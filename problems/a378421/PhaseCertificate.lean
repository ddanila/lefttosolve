import ModularTower

namespace A378421Proof

open OMA.S_oeis_a378421

private theorem tet_le_succ (n h : ℕ) (hn : 2 ≤ n) : tet n h ≤ tet n (h + 1) := by
  induction h with
  | zero => simpa [tet] using (show 1 ≤ n by omega)
  | succ h ih => exact Nat.pow_le_pow_right (by omega) ih

/-- Check the low digits of the positive tower difference in its two prime-power components. -/
def checksDigit (n h k t : ℕ) : Prop :=
  (towerTwo n h (k + 1) + 10 ^ k * t) % 2 ^ (k + 1) =
    towerTwo n (h + 1) (k + 1) ∧
  (towerFive n h (k + 1) + 10 ^ k * t) % 5 ^ (k + 1) =
    towerFive n (h + 1) (k + 1)

instance (n h k t : ℕ) : Decidable (checksDigit n h k t) := by
  unfold checksDigit
  infer_instance

theorem checksDigit_sound {n h k t : ℕ} (hn : 2 ≤ n)
    (ht : 0 < t) (ht' : t < 10) (hc : checksDigit n h k t) :
    phaseDigit n h = (10 - t) % 10 := by
  let d := tet n (h + 1) - tet n h
  let r := 10 ^ k * t
  have hsum : tet n h + d = tet n (h + 1) := Nat.add_sub_of_le (tet_le_succ n h hn)
  rcases hc with ⟨h2, h5⟩
  rw [towerTwo_correct n h (k + 1) hn, towerTwo_correct n (h + 1) (k + 1) hn,
    Nat.mod_add_mod] at h2
  rw [towerFive_correct n h (k + 1) hn, towerFive_correct n (h + 1) (k + 1) hn,
    Nat.mod_add_mod] at h5
  have hmod2 : r ≡ d [MOD 2 ^ (k + 1)] := by
    apply Nat.ModEq.add_left_cancel' (tet n h)
    simpa only [hsum] using (show tet n h + r ≡ tet n (h + 1) [MOD 2 ^ (k + 1)] from h2)
  have hmod5 : r ≡ d [MOD 5 ^ (k + 1)] := by
    apply Nat.ModEq.add_left_cancel' (tet n h)
    simpa only [hsum] using (show tet n h + r ≡ tet n (h + 1) [MOD 5 ^ (k + 1)] from h5)
  have hmod : d ≡ r [MOD 10 ^ (k + 1)] := by
    rw [show 10 = 2 * 5 by decide, mul_pow]
    exact ((Nat.modEq_and_modEq_iff_modEq_mul
      (((by decide : Nat.Coprime 2 5).pow_left _).pow_right _)).mp ⟨hmod2, hmod5⟩).symm
  have hkpos : 0 < (10 : ℕ) ^ k := by positivity
  have hr : r < 10 ^ (k + 1) := by
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_left ht' hkpos
  have hdmod : d % 10 ^ (k + 1) = r := (show d % 10 ^ (k + 1) = r % 10 ^ (k + 1) from hmod).trans (Nat.mod_eq_of_lt hr)
  have hrpos : 0 < r := Nat.mul_pos hkpos ht
  have hd : d ≠ 0 := by
    intro he
    simp [he] at hdmod
    omega
  have hdk : 10 ^ k ∣ d := (hmod.dvd_iff (pow_dvd_pow 10 (by omega))).mpr (dvd_mul_right _ _)
  have hdk' : ¬10 ^ (k + 1) ∣ d := by
    intro hh
    rw [Nat.mod_eq_zero_of_dvd hh] at hdmod
    omega
  have hval (p : ℕ) [Fact p.Prime] (hp : p ∣ 10) : k ≤ padicValNat p d :=
    (padicValNat_dvd_iff_le hd).mp ((pow_dvd_pow_of_dvd hp _).trans hdk)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hk : min (padicValNat 2 d) (padicValNat 5 d) = k := by
    have h2k := hval 2 (by decide)
    have h5k := hval 5 (by decide)
    by_contra he
    have hh2 : 2 ^ (k + 1) ∣ d := (padicValNat_dvd_iff_le hd).mpr (by omega)
    have hh5 : 5 ^ (k + 1) ∣ d := (padicValNat_dvd_iff_le hd).mpr (by omega)
    apply hdk'
    rw [show 10 = 2 * 5 by decide, mul_pow]
    exact ((by decide : Nat.Coprime 2 5).pow _ _).mul_dvd_of_dvd_of_dvd hh2 hh5
  have hquot : d / 10 ^ k % 10 = t := by
    have he := Nat.mod_add_div d (10 ^ (k + 1))
    rw [hdmod, pow_succ] at he
    have hh : d = 10 ^ k * (t + 10 * (d / (10 ^ k * 10))) := by
      simpa only [r, Nat.mul_add, ← Nat.mul_assoc] using he.symm
    conv_lhs => rw [hh, Nat.mul_div_cancel_left _ hkpos]
    omega
  unfold phaseDigit
  change (10 - d / 10 ^ min (padicValNat 2 d) (padicValNat 5 d) % 10) % 10 = _
  rw [hk, hquot]

end A378421Proof

namespace A378421Proof

open OMA.S_oeis_a378421

theorem checked_phase {n b k0 t0 k1 t1 k2 t2 k3 t3 : ℕ}
    (hn : 2 ≤ n) (h10 : n % 10 ≠ 0) (hb : initHeight n = b)
    (ht0 : 0 < t0 ∧ t0 < 10 ∧ checksDigit n b k0 t0)
    (ht1 : 0 < t1 ∧ t1 < 10 ∧ checksDigit n (b + 1) k1 t1)
    (ht2 : 0 < t2 ∧ t2 < 10 ∧ checksDigit n (b + 2) k2 t2)
    (ht3 : 0 < t3 ∧ t3 < 10 ∧ checksDigit n (b + 3) k3 t3) :
    a376446 n = compressDigits ((10 - t0) % 10) ((10 - t1) % 10)
      ((10 - t2) % 10) ((10 - t3) % 10) := by
  unfold a376446
  rw [if_neg h10, hb]
  dsimp only
  rw [
    (checksDigit_sound hn ht0.1 ht0.2.1 ht0.2.2),
    (checksDigit_sound hn ht1.1 ht1.2.1 ht1.2.2),
    (checksDigit_sound hn ht2.1 ht2.2.1 ht2.2.2),
    (checksDigit_sound hn ht3.1 ht3.2.1 ht3.2.2)]

end A378421Proof
