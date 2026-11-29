import Statement

namespace A378421Proof

open OMA.S_oeis_a378421

/-- Modular exponentiation by repeated squaring. -/
def powerMod (n e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let r := powerMod n (e / 2) m
    (r * r * (if e % 2 = 0 then 1 else n)) % m
termination_by e
decreasing_by omega

theorem powerMod_correct (n e m : ℕ) : powerMod n e m = n ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powerMod]
    split
    · rename_i he
      simp [he]
    · rename_i he
      rw [ih (e / 2) (by omega)]
      have hpow : n ^ e = n ^ (e / 2) * n ^ (e / 2) * (if e % 2 = 0 then 1 else n) := by
        have hd : e = e / 2 + e / 2 + e % 2 := by omega
        conv_lhs => rw [hd, pow_add, pow_add]
        have hdigit : e % 2 = 0 ∨ e % 2 = 1 := by omega
        rcases hdigit with h | h
        · simp [h]
        · simp [h]
      rw [hpow]
      exact (Nat.ModEq.mul (Nat.ModEq.mul (Nat.mod_modEq _ _) (Nat.mod_modEq _ _))
        (Nat.ModEq.refl _))

/-- Evaluate a power tower up to a cutoff, without computing enormous powers. -/
def cappedTower (n limit : ℕ) : ℕ → ℕ
  | 0 => min limit 1
  | h + 1 => min limit (n ^ cappedTower n limit h)

theorem cappedTower_correct (n limit h : ℕ) (hn : 2 ≤ n) :
    cappedTower n limit h = min limit (tet n h) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [cappedTower, ih, tet]
    by_cases ht : tet n h ≤ limit
    · rw [min_eq_right ht]
    · have hpow : limit ≤ n ^ limit := by
        have h2 : limit < 2 ^ limit := Nat.lt_two_pow_self
        exact h2.le.trans (Nat.pow_le_pow_left (by omega) _)
      rw [min_eq_left (by omega : limit ≤ tet n h), min_eq_left hpow,
        min_eq_left (hpow.trans (Nat.pow_le_pow_right (by omega) (by omega)))]

private theorem nonunit_power_mod {n e p k : ℕ} (hp : p ∣ n) :
    n ^ min k e % p ^ k = n ^ e % p ^ k := by
  by_cases h : e ≤ k
  · rw [min_eq_right h]
  · rw [min_eq_left (by omega : k ≤ e), Nat.mod_eq_zero_of_dvd (pow_dvd_pow_of_dvd hp k),
      Nat.mod_eq_zero_of_dvd ((pow_dvd_pow_of_dvd hp k).trans (pow_dvd_pow n (by omega)))]

/-- Tower residues modulo powers of two. -/
def towerTwo (n : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | 0, k + 1 => 1 % 2 ^ (k + 1)
  | h + 1, k + 1 =>
    let e := if n % 2 = 0 then cappedTower n (k + 1) h else towerTwo n h k
    powerMod n e (2 ^ (k + 1))

theorem towerTwo_correct (n h k : ℕ) (hn : 2 ≤ n) :
    towerTwo n h k = tet n h % 2 ^ k := by
  induction h generalizing k with
  | zero => cases k <;> simp [towerTwo, tet]
  | succ h ih =>
    cases k with
    | zero => simp [towerTwo, Nat.mod_one]
    | succ k =>
      rw [towerTwo, powerMod_correct, tet]
      split
      · rename_i hp
        rw [cappedTower_correct n (k + 1) h hn]
        exact nonunit_power_mod (Nat.dvd_of_mod_eq_zero hp)
      · rename_i hp
        rw [ih k]
        have hcop : n.Coprime (2 ^ (k + 1)) :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => hp
            (Nat.mod_eq_zero_of_dvd h))).symm.pow_right _
        have hphi : (2 ^ (k + 1)).totient = 2 ^ k := by
          simp [Nat.totient_prime_pow_succ Nat.prime_two]
        rw [← hphi]
        have hm : 1 < 2 ^ (k + 1) := by
          rw [pow_succ]
          have : 0 < 2 ^ k := by positivity
          omega
        exact (Nat.pow_totient_mod hm hcop).symm

/-- Combine the exponent residues needed for Euler reduction modulo a power of five. -/
def exponentResidue (two five k : ℕ) : ℕ :=
  five + 5 ^ k * ((two + 4 - five % 4) % 4)

private theorem exponentResidue_correct (x k : ℕ) :
    exponentResidue (x % 4) (x % 5 ^ k) k ≡ x [MOD 4 * 5 ^ k] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 4 5).pow_right _)).mp
  constructor
  · unfold Nat.ModEq exponentResidue
    have hp : 5 ^ k % 4 = 1 := by
      have he : 5 ≡ 1 [MOD 4] := by decide
      simpa [Nat.ModEq] using he.pow k
    rw [Nat.add_mod, Nat.mul_mod, hp, one_mul, Nat.mod_mod]
    omega
  · unfold Nat.ModEq exponentResidue
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_self, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod,
      Nat.mod_mod]

/-- Tower residues modulo powers of five. -/
def towerFive (n : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | 0, k + 1 => 1 % 5 ^ (k + 1)
  | h + 1, k + 1 =>
    let e := if n % 5 = 0 then cappedTower n (k + 1) h
      else exponentResidue (towerTwo n h 2) (towerFive n h k) k
    powerMod n e (5 ^ (k + 1))

theorem towerFive_correct (n h k : ℕ) (hn : 2 ≤ n) :
    towerFive n h k = tet n h % 5 ^ k := by
  induction h generalizing k with
  | zero => cases k <;> simp [towerFive, tet]
  | succ h ih =>
    cases k with
    | zero => simp [towerFive, Nat.mod_one]
    | succ k =>
      rw [towerFive, powerMod_correct, tet]
      split
      · rename_i hp
        rw [cappedTower_correct n (k + 1) h hn]
        exact nonunit_power_mod (Nat.dvd_of_mod_eq_zero hp)
      · rename_i hp
        rw [ih k, towerTwo_correct n h 2 hn]
        have hcop : n.Coprime (5 ^ (k + 1)) :=
          (Nat.prime_five.coprime_iff_not_dvd.mpr (fun h => hp
            (Nat.mod_eq_zero_of_dvd h))).symm.pow_right _
        have hphi : (5 ^ (k + 1)).totient = 4 * 5 ^ k := by
          rw [Nat.totient_prime_pow_succ Nat.prime_five, Nat.mul_comm]
        have hm : 1 < 5 ^ (k + 1) := by
          rw [pow_succ]
          have : 0 < 5 ^ k := by positivity
          omega
        have he := exponentResidue_correct (tet n h) k
        change exponentResidue (tet n h % 4) (tet n h % 5 ^ k) k % (4 * 5 ^ k) =
          tet n h % (4 * 5 ^ k) at he
        change n ^ exponentResidue (tet n h % 4) (tet n h % 5 ^ k) k % 5 ^ (k + 1) =
          n ^ tet n h % 5 ^ (k + 1)
        calc
          _ = n ^ (exponentResidue (tet n h % 4) (tet n h % 5 ^ k) k % (4 * 5 ^ k)) %
              5 ^ (k + 1) := by
                conv_lhs => rw [Nat.pow_totient_mod hm hcop, hphi]
          _ = _ := by
            rw [he]
            conv_rhs => rw [Nat.pow_totient_mod hm hcop, hphi]

end A378421Proof
