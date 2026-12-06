import Prime6263Direct
import PrimeBatch4493
import PrimeBatch10200
import Factor6263Characters
-- Generate at degree 6260 using 57529 95101 101363 with --split
-- --input-window 1024 --product-window 512 --cache-product.
import PowerCofactors57529_101363
-- Generate at degree 6260 using --split --input-window 1024 --product-window 512
-- --cache-product --affine-window 1171 6262 2 262.
import PowerCofactors57529_1623029

import DominantPrimePower
-- Generate with generate_bernoulli_certificate.py 7433 6260 OUTPUT.
import BernoulliMod7433_6260
import ExceptionalPrimeBound
-- Generate with generate_bernoulli_certificate.py 12527 6260 OUTPUT.
import BernoulliMod12527_6260
-- Generate each sum with generate_modular_sum.py 1412181241 INDEX 37579 OUTPUT
-- --block-size 1024 --blocks-per-module 4.
import ModularSum1412181241_6260_37579
import ModularSum1412181241_18786_37579
import ModularSum1412181241_31312_37579

namespace OMA.A284760

open Finset

/-- The survivor class at 6263 has order 30 modulo 31. Consequently
a quartic-zero input of the form 6263*m^a has a coprime to 30. -/
theorem cofactor_exponent_coprime_thirty_of_quartic_zero_6263 (m a : ℕ)
    (hn : 7 ≤ 6263 * m ^ a) (ho : Odd (6263 * m ^ a))
    (hd : (6263 * m ^ a) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * m ^ a), i ^ (6263 * m ^ a - 2)) :
    a.Coprime 30 := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  have hc := quartic_zero_6263_class (6263 * m ^ a) hn ho (dvd_mul_right _ _) hd
  have h31 : 6263 * m ^ a ≡ 3289 [MOD 31] := hc.of_dvd (by decide)
  have he := (ZMod.natCast_eq_natCast_iff _ _ 31).mpr h31
  have hx : (m : ZMod 31) ^ a = 3 := by
    simpa only [Nat.cast_mul, Nat.cast_pow, show (↑(6263 : ℕ) : ZMod 31) = 1 by decide,
      one_mul, show (↑(3289 : ℕ) : ZMod 31) = 3 by decide] using he
  have hm : (m : ZMod 31) ≠ 0 := by
    intro hz
    by_cases ha : a = 0
    · simp [ha] at hx
      exact (by decide : (1 : ZMod 31) ≠ 3) hx
    · rw [hz, zero_pow ha] at hx
      exact (by decide : (0 : ZMod 31) ≠ 3) hx
  have hf : (m : ZMod 31) ^ 30 = 1 := ZMod.pow_card_sub_one_eq_one hm
  let g := a.gcd 30
  have hg30 : g ∣ 30 := Nat.gcd_dvd_right _ _
  have hga : g ∣ a := Nat.gcd_dvd_left _ _
  have hg_le : g ≤ 30 := Nat.le_of_dvd (by decide) hg30
  change g = 1
  by_contra hne
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg30 (by decide)
  have horder : ∀ t : Fin 31, 1 < t.val → t.val ∣ 30 →
      (3 : ZMod 31) ^ (30 / t.val) ≠ 1 := by decide +kernel
  have hg_gt : 1 < g := by omega
  apply horder ⟨g, by omega⟩ hg_gt hg30
  change (3 : ZMod 31) ^ (30 / g) = 1
  obtain ⟨b, hb⟩ := hga
  have hexp : a * (30 / g) = 30 * b := calc
    _ = (g * b) * (30 / g) := congrArg (· * (30 / g)) hb
    _ = _ := by rw [mul_comm g b, mul_assoc, Nat.mul_div_cancel' hg30, mul_comm]
  rw [← hx, ← pow_mul, hexp, pow_mul, hf, one_pow]

/-- Every square, cube or fifth-power cofactor is excluded at 6263.
Among repeated-power cofactors the first possible exponent is seven. -/
theorem cofactor_exponent_ge_seven_of_quartic_zero_6263 (m a : ℕ) (ha : 2 ≤ a)
    (hn : 7 ≤ 6263 * m ^ a) (ho : Odd (6263 * m ^ a))
    (hd : (6263 * m ^ a) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * m ^ a), i ^ (6263 * m ^ a - 2)) :
    7 ≤ a := by
  have hcop := cofactor_exponent_coprime_thirty_of_quartic_zero_6263 m a hn ho hd
  by_contra! h
  have hx : ∀ j : Fin 7, 2 ≤ j.val → ¬ j.val.Coprime 30 := by decide +kernel
  exact hx ⟨a, h⟩ ha hcop

/-- A power cofactor of a quartic zero at 6263 must itself have
multiplicative order exactly 60 modulo 6262. -/
theorem cofactor_order_sixty_of_quartic_zero_6263 (m a : ℕ) (ha : 0 < a)
    (hn : 7 ≤ 6263 * m ^ a) (ho : Odd (6263 * m ^ a))
    (hd : (6263 * m ^ a) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * m ^ a), i ^ (6263 * m ^ a - 2)) :
    orderOf (m : ZMod 6262) = 60 := by
  have hc := quartic_zero_6263_class (6263 * m ^ a) hn ho (dvd_mul_right _ _) hd
  have hleft : 6263 * m ^ a ≡ m ^ a [MOD 6262] := by
    simpa only [one_mul] using (show 6263 ≡ 1 [MOD 6262] by decide).mul_right (m ^ a)
  have he := hleft.symm.trans hc
  have hmpow : (m ^ a).Coprime 6262 :=
    he.gcd_eq.trans (by decide : (3289 : ℕ).gcd 6262 = 1)
  have hm := (Nat.coprime_pow_left_iff ha m 6262).mp hmpow
  have hEuler := (ZMod.natCast_eq_natCast_iff _ _ 6262).mpr (Nat.ModEq.pow_totient hm)
  have hmod : (m : ZMod 6262) ^ 3000 = 1 := by
    simpa only [show Nat.totient 6262 = 3000 by decide +kernel, Nat.cast_pow, Nat.cast_one]
      using hEuler
  have hdiv := orderOf_dvd_of_pow_eq_one hmod
  have hcop := cofactor_exponent_coprime_thirty_of_quartic_zero_6263 m a hn ho hd
  have hcop' : (orderOf (m : ZMod 6262)).Coprime a :=
    (hcop.pow_right 3).symm.of_dvd_left (hdiv.trans (by decide : 3000 ∣ 30 ^ 3))
  have hpow : (m : ZMod 6262) ^ a = (↑(3289 : ℕ) : ZMod 6262) := by
    simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ 6262).mpr he
  rw [← hcop'.orderOf_pow, hpow]
  apply (orderOf_eq_iff (by decide : 0 < 60)).mpr
  refine ⟨by decide +kernel, ?_⟩
  have hcheck : ∀ j : Fin 60, 0 < j.val →
      (↑(3289 : ℕ) : ZMod 6262) ^ j.val ≠ 1 := by decide +kernel
  exact fun j hj => hcheck ⟨j, hj⟩

/-- The possible bases are the sixteen generators of the subgroup
generated by 3289 modulo 6262. -/
theorem cofactor_residue_of_quartic_zero_6263 (m a : ℕ) (ha : 0 < a)
    (hn : 7 ≤ 6263 * m ^ a) (ho : Odd (6263 * m ^ a))
    (hd : (6263 * m ^ a) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * m ^ a), i ^ (6263 * m ^ a - 2)) :
    m % 6262 ∈ [445, 1067, 1171, 1655, 1779, 2181, 3175, 3289,
      3365, 4109, 5291, 5385, 5397, 5415, 5697, 6129] := by
  have hc := quartic_zero_6263_class (6263 * m ^ a) hn ho (dvd_mul_right _ _) hd
  have hleft : 6263 * m ^ a ≡ m ^ a [MOD 6262] := by
    simpa only [one_mul] using (show 6263 ≡ 1 [MOD 6262] by decide).mul_right (m ^ a)
  have he := hleft.symm.trans hc
  have ho60 := cofactor_order_sixty_of_quartic_zero_6263 m a ha hn ho hd
  have hcop := cofactor_exponent_coprime_thirty_of_quartic_zero_6263 m a hn ho hd
  have hcop60 := (hcop.pow_right 2).of_dvd_right (by decide : 60 ∣ 30 ^ 2)
  let u := ZMod.unitOfCoprime a hcop60
  let v : ZMod 60 := ↑(u⁻¹ : (ZMod 60)ˣ)
  let b := v.val
  have hb : b < 60 := v.val_lt
  have hu : (a : ZMod 60) = (u : ZMod 60) := (ZMod.coe_unitOfCoprime a hcop60).symm
  have hmul : a * b ≡ 1 [MOD 60] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ 60).mp
    rw [Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val, hu]
    exact congrArg Units.val (mul_inv_cancel u)
  have hb_cop : b.Coprime 60 := Nat.coprime_of_mul_modEq_one a (by rwa [Nat.mul_comm])
  have hab : 1 ≤ a * b := by
    by_contra! h
    change a * b % 60 = 1 % 60 at hmul
    rw [Nat.mod_eq_of_lt (by omega : a * b < 60)] at hmul
    omega
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hab).mp hmul.symm
  have hpow : (m : ZMod 6262) ^ 60 = 1 := ho60 ▸ pow_orderOf_eq_one _
  have hx : (m : ZMod 6262) ^ a = (↑(3289 : ℕ) : ZMod 6262) := by
    simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ 6262).mpr he
  have hm : (m : ZMod 6262) = (↑(3289 : ℕ) : ZMod 6262) ^ b := by
    rw [← hx, ← pow_mul, show a * b = 1 + 60 * t by omega, pow_add, pow_one, pow_mul,
      hpow, one_pow, mul_one]
  have hrows : ∀ j : Fin 60, j.val.Coprime 60 →
      ((↑(3289 : ℕ) : ZMod 6262) ^ j.val).val ∈
        [445, 1067, 1171, 1655, 1779, 2181, 3175, 3289,
          3365, 4109, 5291, 5385, 5397, 5415, 5697, 6129] := by decide +kernel
  simpa only [← hm, ZMod.val_natCast] using hrows ⟨b, hb⟩ hb_cop

/-- The order constraint and the prime screen give a lower bound for
every 6263 times a nontrivial perfect power. -/
theorem cofactor_power_lower_bound_of_quartic_zero_6263 (m a : ℕ) (hm : 1 < m) (ha : 2 ≤ a)
    (hn : 7 ≤ 6263 * m ^ a) (ho : Odd (6263 * m ^ a))
    (hd : (6263 * m ^ a) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * m ^ a), i ^ (6263 * m ^ a - 2)) :
    6263 * 4507 ^ 7 ≤ 6263 * m ^ a := by
  have ha7 := cofactor_exponent_ge_seven_of_quartic_zero_6263 m a ha hn ho hd
  have hpm := Nat.minFac_dvd m
  have hp := Nat.minFac_prime (by omega : m ≠ 1)
  have hpn := dvd_mul_of_dvd_right
    (hpm.trans (dvd_pow_self m (by omega : a ≠ 0))) 6263
  have hmin := prime_dvd_ge_4507_of_quartic_zero _ _ hn ho hp hpn hd
  have hm' := hmin.trans (Nat.le_of_dvd (by omega : 0 < m) hpm)
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_left hm' 7).trans (Nat.pow_le_pow_right (by omega) ha7)

/-- The cofactor test alone allows the exponent class seven for base 7433.
The Bernoulli numerator test at 7433 excludes every positive exponent. -/
theorem not_quartic_zero_of_6263_mul_7433_pow (a : ℕ) (ha : 0 < a) :
    ¬ (6263 * 7433 ^ a) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * 7433 ^ a), i ^ (6263 * 7433 ^ a - 2) := by
  let : Fact (Nat.Prime 7433) := ⟨by norm_num⟩
  exact not_quartic_zero_dominant_of_bernoulli_num_not_dvd 6263 7433 a (by decide)
    (by decide) (by decide) ha BernoulliMod7433_6260.not_dvd

/-- Two linked primes cannot both divide an odd quartic zero. -/
theorem not_quartic_zero_of_dvd_6263_and_12527 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (h6263 : 6263 ∣ n) (h12527 : 12527 ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  intro hz
  obtain ⟨j, hj⟩ := quartic_zero_bernoulli_index_of_even_step_pred n 12527 6263 1
    hn ho (by norm_num) (by decide) (by decide) (by decide) h6263 h12527 hz
  have hj0 : j.val = 0 := by have := j.isLt; omega
  rw [hj0] at hj
  exact BernoulliMod12527_6260.not_dvd hj

/-- The factor 6263 forces one of three excluded indices at 37579. -/
theorem not_quartic_zero_of_dvd_6263_and_37579 (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (h6263 : 6263 ∣ n) (h37579 : 37579 ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  intro hz
  have hp : Nat.Prime 37579 := by norm_num
  let : Fact (Nat.Prime 37579) := ⟨hp⟩
  obtain ⟨j, hj⟩ := quartic_zero_bernoulli_index_of_even_step_pred n 37579 6263 3
    hn ho hp (by decide) (by decide) (by decide) h6263 h37579 hz
  have ex (k x : ℕ) (hk : k ≠ 0) (hkl : k + 1 < 37579) (hx : 0 < x)
      (hxl : x < 37579 ^ 2)
      (hs : (∑ i ∈ range 37579, modularPower (37579 ^ 2) i k) % 37579 ^ 2 = x) :
      ¬ (37579 : ℤ) ∣ (bernoulli k).num := fun hd =>
    pow_not_dvd_rangeMoment_of_modular_sum 37579 2 k x hs hx hxl
      ((prime_square_dvd_moment_iff_bernoulli_num 37579 k hk hkl).mpr hd)
  have hm : (37579 : ℕ) ^ 2 = 1412181241 := by decide
  fin_cases j
  · change (37579 : ℤ) ∣ (bernoulli 6260).num at hj
    exact ex 6260 239904336 (by decide) (by decide) (by decide) (by decide)
      (by rw [hm]; exact ModularSum1412181241_6260_37579.residue) hj
  · change (37579 : ℤ) ∣ (bernoulli 18786).num at hj
    exact ex 18786 743425357 (by decide) (by decide) (by decide) (by decide)
      (by rw [hm]; exact ModularSum1412181241_18786_37579.residue) hj
  · change (37579 : ℤ) ∣ (bernoulli 31312).num at hj
    exact ex 31312 183197625 (by decide) (by decide) (by decide) (by decide)
      (by rw [hm]; exact ModularSum1412181241_31312_37579.residue) hj

/-- Every prime divisor of a power cofactor is at least 9001. -/
theorem cofactor_power_minFac_ge_9001_of_quartic_zero_6263 (m a : ℕ)
    (hm : 1 < m) (ha : 0 < a)
    (hn : 7 ≤ 6263 * m ^ a) (ho : Odd (6263 * m ^ a))
    (hz : (6263 * m ^ a) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * m ^ a), i ^ (6263 * m ^ a - 2)) :
    9001 ≤ m.minFac := by
  have ha0 : a ≠ 0 := by omega
  have forbid (p : ℕ) (hp : p.Prime) (hlt : p < 9001) (hpm : p ∣ m) : False := by
    have hpow := dvd_pow_self m ha0
    have hpn := dvd_mul_of_dvd_right (hpm.trans hpow) 6263
    have he := eq_6263_of_prime_dvd_lt_9001_of_quartic_zero _ p hn ho hp hlt hpn hz
    subst p
    have hs : 6263 ^ 2 ∣ 6263 * m ^ a := by
      rw [pow_two]
      exact Nat.mul_dvd_mul_left _ (hpm.trans hpow)
    exact not_quartic_zero_of_6263_square_dvd _ hn ho hs hz
  by_contra! h
  exact forbid _ (Nat.minFac_prime (by omega)) h (Nat.minFac_dvd m)

/-- The exponent-seven branch fixes the base's residue. -/
theorem cofactor_exponent_seven_residue_of_quartic_zero_6263 (m : ℕ)
    (hn : 7 ≤ 6263 * m ^ 7) (ho : Odd (6263 * m ^ 7))
    (hz : (6263 * m ^ 7) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * m ^ 7), i ^ (6263 * m ^ 7 - 2)) :
    m % 6262 = 1171 := by
  have hclass := quartic_zero_6263_class (6263 * m ^ 7) hn ho (dvd_mul_right _ _) hz
  have hleft : 6263 * m ^ 7 ≡ m ^ 7 [MOD 6262] := by
    simpa only [one_mul] using (show 6263 ≡ 1 [MOD 6262] by decide).mul_right (m ^ 7)
  have hpow := hleft.symm.trans hclass
  have hmod : m % 6262 = 1171 := by
    have hres := cofactor_residue_of_quartic_zero_6263 m 7 (by decide) hn ho hz
    have he : (m % 6262) ^ 7 % 6262 = 3289 := by
      change m ^ 7 % 6262 = 3289 at hpow
      rw [← Nat.pow_mod]
      exact hpow
    have htable : ∀ r ∈ ([445, 1067, 1171, 1655, 1779, 2181, 3175, 3289,
        3365, 4109, 5291, 5385, 5397, 5415, 5697, 6129] : List ℕ),
        r ^ 7 % 6262 = 3289 → r = 1171 := by decide +kernel
    exact htable _ hres he
  exact hmod

/-- A bounded Bernoulli screen along the exponent-seven residue class
raises the exclusion for every nontrivial perfect-power cofactor. -/
theorem cofactor_power_lower_bound_of_6263_exponent_seven_screen (m a B : ℕ)
    (hm : 1 < m) (ha : 2 ≤ a)
    (hn : 7 ≤ 6263 * m ^ a) (ho : Odd (6263 * m ^ a))
    (hz : (6263 * m ^ a) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * m ^ a), i ^ (6263 * m ^ a - 2))
    (hB : B ≤ 9001 ^ 2) (hpowB : B ^ 7 ≤ 9001 ^ 11)
    (hcert : ∀ q : ℕ, q.Prime → 9001 ≤ q → q < B → q % 6262 = 1171 →
      ¬ (q : ℤ) ∣ (bernoulli 6260).num) :
    6263 * B ^ 7 ≤ 6263 * m ^ a := by
  have hmin := cofactor_power_minFac_ge_9001_of_quartic_zero_6263 m a hm (by omega) hn ho hz
  have hmlo := hmin.trans (Nat.minFac_le (by omega : 0 < m))
  have ha7 := cofactor_exponent_ge_seven_of_quartic_zero_6263 m a ha hn ho hz
  apply Nat.mul_le_mul_left
  by_cases hseven : a = 7
  · subst a
    apply Nat.pow_le_pow_left _ 7
    by_contra! hlt
    have hp : m.Prime := by
      by_contra hnp
      have hs := (Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) hnp)
      exact (not_lt_of_ge hs) (hlt.trans_le hB)
    let : Fact m.Prime := ⟨hp⟩
    exact not_quartic_zero_dominant_of_bernoulli_num_not_dvd 6263 m 7
      (by decide) (by decide) (by omega) (by decide)
      (hcert m hp hmlo hlt (cofactor_exponent_seven_residue_of_quartic_zero_6263 m hn ho hz)) hz
  · have ha11 : 11 ≤ a := by
      have hc := cofactor_exponent_coprime_thirty_of_quartic_zero_6263 m a hn ho hz
      by_contra! h
      interval_cases a <;> first | exact hseven rfl | norm_num at hc
    exact hpowB.trans
      ((Nat.pow_le_pow_left hmlo 11).trans (Nat.pow_le_pow_right (by omega) ha11))

/-- The first seven exponent-seven bases above the prime floor are composite. -/
theorem cofactor_power_lower_bound_57529_of_quartic_zero_6263 (m a : ℕ)
    (hm : 1 < m) (ha : 2 ≤ a)
    (hn : 7 ≤ 6263 * m ^ a) (ho : Odd (6263 * m ^ a))
    (hz : (6263 * m ^ a) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * m ^ a), i ^ (6263 * m ^ a - 2)) :
    6263 * 57529 ^ 7 ≤ 6263 * m ^ a := by
  apply cofactor_power_lower_bound_of_6263_exponent_seven_screen m a 57529
    hm ha hn ho hz (by decide) (by decide)
  intro q hq hlo hhi hmod
  let k := q / 6262
  have he : 1171 + 6262 * k = q := by
    simpa [k, hmod] using Nat.mod_add_div q 6262
  have hklo : 2 ≤ k := by omega
  have hkhi : k ≤ 8 := by omega
  have hcomp : ¬ q.Prime := by
    rw [← he]
    interval_cases k <;> norm_num
  exact (hcomp hq).elim

private theorem exponentSevenPrimes_lt_157721 (q : ℕ) (hq : q.Prime)
    (hlo : 9001 ≤ q) (hhi : q < 157721) (hmod : q % 6262 = 1171) :
    q = 57529 ∨ q = 95101 ∨ q = 101363 := by
  let k := q / 6262
  have he : 1171 + 6262 * k = q := by
    simpa [k, hmod] using Nat.mod_add_div q 6262
  have hklo : 2 ≤ k := by omega
  have hkhi : k ≤ 24 := by omega
  rw [← he] at hq ⊢
  interval_cases k <;> first | (norm_num; done) | norm_num at hq

/-- The packed Bernoulli certificate excludes the three remaining bases below 157721. -/
theorem cofactor_power_lower_bound_157721_of_quartic_zero_6263 (m a : ℕ)
    (hm : 1 < m) (ha : 2 ≤ a)
    (hn : 7 ≤ 6263 * m ^ a) (ho : Odd (6263 * m ^ a))
    (hz : (6263 * m ^ a) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * m ^ a), i ^ (6263 * m ^ a - 2)) :
    6263 * 157721 ^ 7 ≤ 6263 * m ^ a := by
  apply cofactor_power_lower_bound_of_6263_exponent_seven_screen m a 157721
    hm ha hn ho hz (by decide) (by decide)
  intro q hq hlo hhi hmod
  let : Fact q.Prime := ⟨hq⟩
  apply PowerCofactors57529_101363.excluded q _ (by omega)
  rcases exponentSevenPrimes_lt_157721 q hq hlo hhi hmod with rfl | rfl | rfl <;>
    decide +kernel

/-- This exponent-seven window reaches the cutoff set by exponent eleven. -/
theorem cofactor_power_lower_bound_1636384_of_quartic_zero_6263 (m a : ℕ)
    (hm : 1 < m) (ha : 2 ≤ a)
    (hn : 7 ≤ 6263 * m ^ a) (ho : Odd (6263 * m ^ a))
    (hz : (6263 * m ^ a) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * m ^ a), i ^ (6263 * m ^ a - 2)) :
    6263 * 1636384 ^ 7 ≤ 6263 * m ^ a := by
  apply cofactor_power_lower_bound_of_6263_exponent_seven_screen m a 1636384
    hm ha hn ho hz (by decide) (by decide)
  intro q hq hlo hhi hmod
  let k := q / 6262
  have he : 1171 + 6262 * k = q := by
    simpa [k, hmod] using Nat.mod_add_div q 6262
  have hklo : 2 ≤ k := by omega
  have hkhi : k < 262 := by omega
  let i : Fin 260 := ⟨k - 2, by omega⟩
  have hqi : 1171 + 6262 * (2 + i.val) = q := by
    dsimp [i]
    omega
  exact hqi ▸ PowerCofactors57529_1623029.excludedInWindow i (hqi.symm ▸ hq)

private theorem cofactor_prime_divisor_ge_10211 (m q : ℕ)
    (hn : 7 ≤ 6263 * m) (ho : Odd (6263 * m)) (hq : q.Prime) (hqd : q ∣ m)
    (hz : (6263 * m) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * m), i ^ (6263 * m - 2)) :
    10211 ≤ q := by
  have hclass := quartic_zero_6263_class (6263 * m) hn ho (dvd_mul_right _ _) hz
  have hmno : ¬ 6263 ∣ m := by
    intro hd
    apply not_quartic_zero_of_6263_square_dvd_in_class (6263 * m) hn ho _ hclass hz
    rw [pow_two]
    exact Nat.mul_dvd_mul_left _ hd
  by_contra! h
  have he := eq_6263_of_prime_dvd_lt_10211_of_quartic_zero _ q hn ho hq h
    (dvd_mul_of_dvd_right hqd 6263) hz
  exact hmno (he ▸ hqd)

private theorem cofactor_prime_divisor_ge_10007 (m q : ℕ)
    (hn : 7 ≤ 6263 * m) (ho : Odd (6263 * m)) (hq : q.Prime) (hqd : q ∣ m)
    (hz : (6263 * m) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * m), i ^ (6263 * m - 2)) :
    10007 ≤ q :=
  (by decide : 10007 ≤ 10211).trans (cofactor_prime_divisor_ge_10211 m q hn ho hq hqd hz)

private theorem cofactor_prime_divisor_ge_9803 (m q : ℕ)
    (hn : 7 ≤ 6263 * m) (ho : Odd (6263 * m)) (hq : q.Prime) (hqd : q ∣ m)
    (hz : (6263 * m) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * m), i ^ (6263 * m - 2)) :
    9803 ≤ q :=
  (by decide : 9803 ≤ 10007).trans (cofactor_prime_divisor_ge_10007 m q hn ho hq hqd hz)

private theorem cofactor_prime_divisor_ge_9601 (m q : ℕ)
    (hn : 7 ≤ 6263 * m) (ho : Odd (6263 * m)) (hq : q.Prime) (hqd : q ∣ m)
    (hz : (6263 * m) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * m), i ^ (6263 * m - 2)) :
    9601 ≤ q :=
  (by decide : 9601 ≤ 9803).trans (cofactor_prime_divisor_ge_9803 m q hn ho hq hqd hz)

/-- A prime-power factor carrying the nontrivial character at 101 has
odd multiplicity, and the base is at least 9613. -/
theorem cofactor_has_odd_character_prime_ge_9613 (m : ℕ)
    (hn : 7 ≤ 6263 * m) (ho : Odd (6263 * m))
    (hz : (6263 * m) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * m), i ^ (6263 * m - 2)) :
    ∃ q ∈ m.primeFactors, 9613 ≤ q ∧ ¬ 2 ∣ m.factorization q ∧
      (q : ZMod 101) ^ 50 ≠ 1 := by
  obtain ⟨q, hq, hqodd, hqchar⟩ := (cofactor_has_order_component_factors m hn ho hz).2.2
  obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  have hqchar' : (q : ZMod 101) ^ 50 ≠ 1 := by
    intro he
    apply hqchar
    rw [mul_comm, pow_mul, he, one_pow]
  refine ⟨q, hq, ?_, hqodd, hqchar'⟩
  have hqlo := cofactor_prime_divisor_ge_9601 m q hn ho hqp hqd hz
  by_contra! h
  interval_cases q <;> first | exact hqchar' (by decide +kernel) | norm_num at hqp

/-- A minimum multiplicity bounds all cofactors with at least two
distinct prime factors. The character at 101 raises one exponent
to the next odd value when the minimum is even. -/
theorem cofactor_lower_bound_of_minimum_multiplicity_6263 (m k : ℕ)
    (hn : 7 ≤ 6263 * m) (ho : Odd (6263 * m))
    (hz : (6263 * m) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * m), i ^ (6263 * m - 2))
    (htwo : 1 < m.primeFactors.card) (hmultiplicity : ∀ q ∈ m.primeFactors, k ≤ m.factorization q) :
    6263 * (9613 ^ (k + if 2 ∣ k then 1 else 0) * 9601 ^ k) ≤ 6263 * m := by
  have hm0 : m ≠ 0 := by omega
  obtain ⟨q, hq, hqlo, hqodd, _⟩ := cofactor_has_odd_character_prime_ge_9613 m hn ho hz
  have hother : ∃ r ∈ m.primeFactors, r ≠ q := by
    by_contra! h
    exact (not_le_of_gt htwo) (Finset.card_le_one.mpr fun r hr t ht =>
      (h r hr).trans (h t ht).symm)
  obtain ⟨r, hr, hne⟩ := hother
  obtain ⟨hqp, _, _⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
  let e := k + if 2 ∣ k then 1 else 0
  have he : e ≤ m.factorization q := by
    have := hmultiplicity q hq
    dsimp [e]
    split <;> omega
  have hqpow := (hqp.pow_dvd_iff_le_factorization hm0).mpr he
  have hrpow := (hrp.pow_dvd_iff_le_factorization hm0).mpr (hmultiplicity r hr)
  have hd := (Nat.coprime_pow_primes e k hqp hrp hne.symm).mul_dvd_of_dvd_of_dvd hqpow hrpow
  apply Nat.mul_le_mul_left
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left hqlo e)
    (Nat.pow_le_pow_left (cofactor_prime_divisor_ge_9601 m r hn ho hrp hrd hz) k)).trans
    (Nat.le_of_dvd (by omega) hd)

/-- A cofactor with no prime of multiplicity one has at least the
size of five factors at the certified prime floor, with a larger
floor for the odd-multiplicity factor detected at 101. -/
theorem cofactor_lower_bound_of_all_prime_multiplicities_ge_two_6263_character (m : ℕ)
    (hn : 7 ≤ 6263 * m) (ho : Odd (6263 * m))
    (hz : (6263 * m) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * m), i ^ (6263 * m - 2))
    (hmultiplicity : ∀ q ∈ m.primeFactors, 2 ≤ m.factorization q) :
    6263 * (9613 ^ 3 * 9601 ^ 2) ≤ 6263 * m := by
  by_cases htwo : 1 < m.primeFactors.card
  · simpa only [if_pos (show 2 ∣ (2 : ℕ) by decide)] using
      cofactor_lower_bound_of_minimum_multiplicity_6263 m 2 hn ho hz htwo hmultiplicity
  · obtain ⟨q, hq, _, _, _⟩ := cofactor_has_odd_character_prime_ge_9613 m hn ho hz
    have hset : m.primeFactors = {q} := by
      ext r
      simp only [mem_singleton]
      exact ⟨fun hr => Finset.card_le_one.mp (by omega) r hr q hq, fun he => he.symm ▸ hq⟩
    have he : m = q ^ m.factorization q := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (by omega : m ≠ 0)]
      rw [hset, Finset.prod_singleton]
    have hlarge := cofactor_power_lower_bound_1636384_of_quartic_zero_6263
      q (m.factorization q) (Nat.prime_of_mem_primeFactors hq).one_lt (hmultiplicity q hq)
      (he ▸ hn) (he ▸ ho) (he ▸ hz)
    exact (by decide : 6263 * (9613 ^ 3 * 9601 ^ 2) ≤ 6263 * 1636384 ^ 7).trans (he.symm ▸ hlarge)

/-- A cofactor with no prime of multiplicity one lies above five
factors at the certified floor. -/
theorem cofactor_lower_bound_of_all_prime_multiplicities_ge_two_6263 (m : ℕ)
    (hn : 7 ≤ 6263 * m) (ho : Odd (6263 * m))
    (hz : (6263 * m) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * m), i ^ (6263 * m - 2))
    (hmultiplicity : ∀ q ∈ m.primeFactors, 2 ≤ m.factorization q) :
    6263 * 9601 ^ 5 ≤ 6263 * m :=
  (by decide : 6263 * 9601 ^ 5 ≤ 6263 * (9613 ^ 3 * 9601 ^ 2)).trans
    (cofactor_lower_bound_of_all_prime_multiplicities_ge_two_6263_character m hn ho hz hmultiplicity)

private theorem cofactor_lower_bound_with_distinguished_prime (m q B C k e : ℕ)
    (hm0 : m ≠ 0) (hq : q ∈ m.primeFactors) (hqlo : C ≤ q)
    (hexp : e ≤ m.factorization q)
    (hmultiplicity : ∀ r ∈ m.primeFactors, k ≤ m.factorization r)
    (hfloor : ∀ r ∈ m.primeFactors, B ≤ r) :
    6263 * ((B ^ k) ^ (m.primeFactors.card - 1) * C ^ e) ≤ 6263 * m := by
  have hqpow := (Nat.pow_le_pow_left hqlo _).trans
    (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hq).pos hexp)
  have hprod : (∏ r ∈ m.primeFactors.erase q, B ^ k) ≤
      ∏ r ∈ m.primeFactors.erase q, r ^ m.factorization r := by
    apply Finset.prod_le_prod'
    intro r hr
    have hrmem := (Finset.mem_erase.mp hr).2
    have hrp := Nat.prime_of_mem_primeFactors hrmem
    exact (Nat.pow_le_pow_left (hfloor r hrmem) k).trans
      (Nat.pow_le_pow_right hrp.pos (hmultiplicity r hrmem))
  rw [Finset.prod_const, Finset.card_erase_of_mem hq] at hprod
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (∏ r ∈ m.primeFactors.erase q, r ^ m.factorization r) * q ^ m.factorization q :=
      Nat.mul_le_mul hprod hqpow
    _ = ∏ r ∈ m.primeFactors, r ^ m.factorization r := Finset.prod_erase_mul _ _ hq
    _ = m := (Nat.prod_primeFactors_pow_factorization hm0).symm

/-- Each distinct cofactor prime contributes its minimum power.
The nontrivial character at 101 forces one odd exponent at a prime
of at least 9829. -/
theorem cofactor_lower_bound_of_distinct_prime_count_6263 (m k : ℕ)
    (hn : 7 ≤ 6263 * m) (ho : Odd (6263 * m))
    (hz : (6263 * m) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * m), i ^ (6263 * m - 2))
    (hmultiplicity : ∀ q ∈ m.primeFactors, k ≤ m.factorization q) :
    6263 * ((9803 ^ k) ^ (m.primeFactors.card - 1) *
      9829 ^ (k + if 2 ∣ k then 1 else 0)) ≤ 6263 * m := by
  obtain ⟨q, hq, _, hodd, hchar⟩ := cofactor_has_odd_character_prime_ge_9613 m hn ho hz
  obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  have hqlo : 9829 ≤ q := by
    have := cofactor_prime_divisor_ge_9803 m q hn ho hqp hqd hz
    by_contra! h
    interval_cases q <;> first | exact hchar (by decide +kernel) | norm_num at hqp
  have hexp : k + (if 2 ∣ k then 1 else 0) ≤ m.factorization q := by
    have := hmultiplicity q hq
    split <;> omega
  apply cofactor_lower_bound_with_distinguished_prime m q 9803 9829 k _ (by omega)
    hq hqlo hexp hmultiplicity
  intro r hr
  obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
  exact cofactor_prime_divisor_ge_9803 m r hn ho hrp hrd hz

/-- The order-five component at 31 supplies a second multiplicity
bound. It is carried by a prime of at least 10009. -/
theorem cofactor_lower_bound_of_fifth_character_6263 (m k : ℕ)
    (hn : 7 ≤ 6263 * m) (ho : Odd (6263 * m))
    (hz : (6263 * m) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * m), i ^ (6263 * m - 2))
    (hmultiplicity : ∀ q ∈ m.primeFactors, k ≤ m.factorization q) :
    6263 * ((10007 ^ k) ^ (m.primeFactors.card - 1) *
      10009 ^ (k + if 5 ∣ k then 1 else 0)) ≤ 6263 * m := by
  obtain ⟨q, hq, hnot5, hchar⟩ := (cofactor_has_order_component_factors m hn ho hz).2.1
  obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  have hqlo : 10009 ≤ q := by
    have := cofactor_prime_divisor_ge_10007 m q hn ho hqp hqd hz
    by_contra! h
    interval_cases q
    · apply hchar
      rw [mul_comm (m.factorization 10007) 6, pow_mul,
        show ((10007 : ℕ) : ZMod 31) ^ 6 = 1 by decide +kernel, one_pow]
    · norm_num at hqp
  have hexp : k + (if 5 ∣ k then 1 else 0) ≤ m.factorization q := by
    have := hmultiplicity q hq
    split <;> omega
  apply cofactor_lower_bound_with_distinguished_prime m q 10007 10009 k _ (by omega)
    hq hqlo hexp hmultiplicity
  intro r hr
  obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
  exact cofactor_prime_divisor_ge_10007 m r hn ho hrp hrd hz

/-- If the minimum multiplicity is divisible by 2, 3 or 5, at
least one cofactor prime exceeds that minimum. -/
theorem cofactor_lower_bound_of_character_multiplicity_6263 (m k : ℕ)
    (hn : 7 ≤ 6263 * m) (ho : Odd (6263 * m))
    (hz : (6263 * m) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * m), i ^ (6263 * m - 2))
    (hmultiplicity : ∀ q ∈ m.primeFactors, k ≤ m.factorization q)
    (hk : 2 ∣ k ∨ 3 ∣ k ∨ 5 ∣ k) :
    6263 * ((10007 ^ k) ^ (m.primeFactors.card - 1) * 10007 ^ (k + 1)) ≤ 6263 * m := by
  obtain ⟨hthree, hfive, htwo⟩ := cofactor_has_order_component_factors m hn ho hz
  have advance (d q : ℕ) (hq : q ∈ m.primeFactors)
      (hd : d ∣ k) (hnq : ¬ d ∣ m.factorization q) : k + 1 ≤ m.factorization q := by
    have := hmultiplicity q hq
    by_contra! hle
    exact hnq ((show k = m.factorization q by omega) ▸ hd)
  have hwitness : ∃ q ∈ m.primeFactors, k + 1 ≤ m.factorization q := by
    rcases hk with h | h | h
    · obtain ⟨q, hq, hnq, _⟩ := htwo
      exact ⟨q, hq, advance 2 q hq h hnq⟩
    · obtain ⟨q, hq, hnq, _⟩ := hthree
      exact ⟨q, hq, advance 3 q hq h hnq⟩
    · obtain ⟨q, hq, hnq, _⟩ := hfive
      exact ⟨q, hq, advance 5 q hq h hnq⟩
  obtain ⟨q, hq, hexp⟩ := hwitness
  have hfloor (r : ℕ) (hr : r ∈ m.primeFactors) : 10007 ≤ r := by
    obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
    exact cofactor_prime_divisor_ge_10007 m r hn ho hrp hrd hz
  exact cofactor_lower_bound_with_distinguished_prime m q 10007 10007 k (k + 1)
    (by omega) hq (hfloor q hq) hexp hmultiplicity hfloor

/-- A cofactor with an even number of prime factors counted with
multiplicity must contain a prime at least 10223. -/
theorem cofactor_has_prime_ge_10223_of_even_factor_count_6263 (m : ℕ)
    (hn : 7 ≤ 6263 * m) (ho : Odd (6263 * m))
    (hz : (6263 * m) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * m), i ^ (6263 * m - 2))
    (he : Even m.primeFactorsList.length) :
    ∃ q ∈ m.primeFactorsList, 10223 ≤ q := by
  by_contra! h
  have hall : ∀ q ∈ m.primeFactorsList, ((q : ZMod 101) ^ 50 == -1) = true := by
    intro q hq
    have hp := Nat.prime_of_mem_primeFactorsList hq
    have hlo := cofactor_prime_divisor_ge_10211 m q hn ho hp (Nat.dvd_of_mem_primeFactorsList hq) hz
    have hhi := h q hq
    interval_cases q <;> first | decide +kernel | norm_num at hp
  have hfilter := List.filter_eq_self.mpr hall
  have hodd := (cofactor_prime_factor_parities_of_quartic_zero_6263 m hn ho hz).2
  rw [hfilter] at hodd
  exact (Nat.not_even_iff_odd.mpr hodd) he

/-- The factor-count bound improves when that count is even. -/
theorem cofactor_lower_bound_10223_of_even_factor_count_6263 (m : ℕ)
    (hn : 7 ≤ 6263 * m) (ho : Odd (6263 * m))
    (hz : (6263 * m) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * m), i ^ (6263 * m - 2))
    (he : Even m.primeFactorsList.length) :
    6263 * (10223 * 10211 ^ (m.primeFactorsList.length - 1)) ≤ 6263 * m := by
  obtain ⟨q, hq, hqlo⟩ := cofactor_has_prime_ge_10223_of_even_factor_count_6263 m hn ho hz he
  have hpow : 10211 ^ ((m.primeFactorsList.erase q).length) ≤ (m.primeFactorsList.erase q).prod := by
    refine List.pow_card_le_prod _ _ fun r hr => ?_
    have hrmem := List.mem_of_mem_erase hr
    exact cofactor_prime_divisor_ge_10211 m r hn ho (Nat.prime_of_mem_primeFactorsList hrmem)
      (Nat.dvd_of_mem_primeFactorsList hrmem) hz
  have hlen := List.length_erase_add_one hq
  rw [show (m.primeFactorsList.erase q).length = m.primeFactorsList.length - 1 by omega] at hpow
  apply Nat.mul_le_mul_left
  calc
    _ ≤ q * (m.primeFactorsList.erase q).prod := Nat.mul_le_mul hqlo hpow
    _ = m.primeFactorsList.prod := List.prod_erase hq
    _ = m := Nat.prod_primeFactorsList (by omega)

theorem cofactor_has_prime_ge_10067_of_even_factor_count_6263 (m : ℕ)
    (hn : 7 ≤ 6263 * m) (ho : Odd (6263 * m))
    (hz : (6263 * m) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * m), i ^ (6263 * m - 2))
    (he : Even m.primeFactorsList.length) :
    ∃ q ∈ m.primeFactorsList, 10067 ≤ q := by
  obtain ⟨q, hq, hqlo⟩ := cofactor_has_prime_ge_10223_of_even_factor_count_6263 m hn ho hz he
  exact ⟨q, hq, (by decide : 10067 ≤ 10223).trans hqlo⟩

theorem cofactor_lower_bound_of_even_factor_count_6263 (m : ℕ)
    (hn : 7 ≤ 6263 * m) (ho : Odd (6263 * m))
    (hz : (6263 * m) ^ 4 ∣ ∑ i ∈ Ico 1 (6263 * m), i ^ (6263 * m - 2))
    (he : Even m.primeFactorsList.length) :
    6263 * (10067 * 10007 ^ (m.primeFactorsList.length - 1)) ≤ 6263 * m := by
  refine (Nat.mul_le_mul_left 6263 (Nat.mul_le_mul (by decide : 10067 ≤ 10223)
    (Nat.pow_le_pow_left (by decide : 10007 ≤ 10211) _))).trans ?_
  exact cofactor_lower_bound_10223_of_even_factor_count_6263 m hn ho hz he

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
/-- The survivor class has three exponent pairs on the two smallest
possible cofactor primes. -/
theorem cofactor_two_smallest_prime_exponents_6263 (a b : ℕ)
    (hn : 7 ≤ 6263 * (10211 ^ a * 10223 ^ b))
    (ho : Odd (6263 * (10211 ^ a * 10223 ^ b)))
    (hz : (6263 * (10211 ^ a * 10223 ^ b)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (10211 ^ a * 10223 ^ b)),
        i ^ (6263 * (10211 ^ a * 10223 ^ b) - 2)) :
    (a % 60, b % 150) ∈ ([(9, 10), (29, 110), (49, 60)] : List (ℕ × ℕ)) := by
  let m := 10211 ^ a * 10223 ^ b
  have hc := quartic_zero_6263_class (6263 * m) hn ho (dvd_mul_right _ _) hz
  have hm := (ZMod.natCast_eq_natCast_iff _ _ 6262).mpr hc
  change ((↑(6263 * (10211 ^ a * 10223 ^ b) : ℕ) : ZMod 6262)) = (3289 : ℕ) at hm
  push_cast at hm
  rw [show (6263 : ZMod 6262) = 1 by decide +kernel, one_mul] at hm
  have ha : (10211 : ZMod 6262) ^ (a % 60) = 10211 ^ a := by
    conv_rhs => rw [← Nat.mod_add_div a 60, pow_add, pow_mul,
      show (10211 : ZMod 6262) ^ 60 = 1 by decide +kernel, one_pow, mul_one]
  have hb : (10223 : ZMod 6262) ^ (b % 150) = 10223 ^ b := by
    conv_rhs => rw [← Nat.mod_add_div b 150, pow_add, pow_mul,
      show (10223 : ZMod 6262) ^ 150 = 1 by decide +kernel, one_pow, mul_one]
  have htable : ∀ i : Fin 60, ∀ j : Fin 150,
      (10211 : ZMod 6262) ^ i.val * 10223 ^ j.val = 3289 →
      (i.val, j.val) ∈ ([(9, 10), (29, 110), (49, 60)] : List (ℕ × ℕ)) := by
    decide +kernel
  exact htable ⟨a % 60, Nat.mod_lt _ (by decide)⟩ ⟨b % 150, Nat.mod_lt _ (by decide)⟩
    (by simpa only [ha, hb] using hm)

theorem cofactor_two_smallest_prime_lower_bound_6263 (a b : ℕ)
    (hn : 7 ≤ 6263 * (10211 ^ a * 10223 ^ b))
    (ho : Odd (6263 * (10211 ^ a * 10223 ^ b)))
    (hz : (6263 * (10211 ^ a * 10223 ^ b)) ^ 4 ∣
      ∑ i ∈ Ico 1 (6263 * (10211 ^ a * 10223 ^ b)),
        i ^ (6263 * (10211 ^ a * 10223 ^ b) - 2)) :
    6263 * (10211 ^ 9 * 10223 ^ 10) ≤ 6263 * (10211 ^ a * 10223 ^ b) := by
  have hm := cofactor_two_smallest_prime_exponents_6263 a b hn ho hz
  simp at hm
  have ha := Nat.mod_le a 60
  have hb := Nat.mod_le b 150
  have hamin : 9 ≤ a := by omega
  have hbmin : 10 ≤ b := by omega
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) hamin) (Nat.pow_le_pow_right (by decide) hbmin))

end OMA.A284760
