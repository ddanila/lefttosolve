import Mathlib

open scoped BigOperators

namespace A228947

theorem local_sum_mod_eight (p : ZMod 8) (hp : p ^ 2 = 1) (a : ℕ) :
    (∑ j ∈ Finset.range (2 * a + 1), p ^ j) = 1 + (a : ZMod 8) * (1 + p) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have heven : p ^ (2 * a) = 1 := by rw [pow_mul, hp, one_pow]
    have hodd : p ^ (2 * a + 1) = p := by simp [pow_succ, heven]
    have hnext : p ^ (2 * a + 2) = 1 := by rw [pow_add, heven, hp, one_mul]
    rw [show 2 * (a + 1) + 1 = (2 * a + 1) + 1 + 1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hodd, hnext]
    push_cast
    ring

theorem sigma_square_mod_eight (m : ℕ) (hm : m ≠ 0)
    (hsquare : ∀ p ∈ m.primeFactors, (p : ZMod 8) ^ 2 = 1) :
    (ArithmeticFunction.sigma 1 (m ^ 2) : ZMod 8) =
      ∏ p ∈ m.primeFactors, (1 + (m.factorization p : ZMod 8) * (1 + p)) := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
    (pow_ne_zero _ hm)]
  simp only [Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, mul_one,
    Nat.primeFactors_pow m (by decide : (2 : ℕ) ≠ 0), Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul]
  exact Finset.prod_congr rfl fun p hp =>
    local_sum_mod_eight (p : ZMod 8) (hsquare p hp) (m.factorization p)

theorem odd_square_mod_eight {n : ℕ} (hn : Odd n) : (n : ZMod 8) ^ 2 = 1 := by
  obtain ⟨k, hk⟩ := hn
  have hb : n % 8 < 8 := Nat.mod_lt _ (by decide)
  have ho : n % 8 % 2 = 1 := by omega
  rw [← ZMod.natCast_mod n 8]
  generalize n % 8 = r at *
  interval_cases r <;> first | contradiction | decide

theorem totient_square_dvd_eight {m : ℕ} (hm : Odd m) (hcard : 3 ≤ m.primeFactors.card) :
    8 ∣ (m ^ 2).totient := by
  rw [Nat.totient_eq_prod_factorization (pow_ne_zero _ (show m ≠ 0 by obtain ⟨k, hk⟩ := hm; omega))]
  change 8 ∣ ∏ p ∈ (m ^ 2).primeFactors,
    p ^ ((m ^ 2).factorization p - 1) * (p - 1)
  simp only [Nat.primeFactors_pow m (by decide : (2 : ℕ) ≠ 0)]
  have hdiv : (∏ _p ∈ m.primeFactors, 2) ∣
      ∏ p ∈ m.primeFactors, p ^ ((m ^ 2).factorization p - 1) * (p - 1) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hodd : Odd p := hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨k, hk⟩ := hodd
    exact dvd_mul_of_dvd_right (show 2 ∣ p - 1 from ⟨k, by omega⟩) _
  exact (show 8 ∣ ∏ _p ∈ m.primeFactors, 2 by
    rw [Finset.prod_const]
    exact pow_dvd_pow _ hcard).trans hdiv

theorem equation_forces_mod_eight {m : ℕ} (hm : Odd m) (hcard : 3 ≤ m.primeFactors.card)
    (heq : ArithmeticFunction.sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    (∏ p ∈ m.primeFactors, (1 + (m.factorization p : ZMod 8) * (1 + p))) = 1 := by
  rw [← sigma_square_mod_eight m (show m ≠ 0 by obtain ⟨k, hk⟩ := hm; omega)
    (fun p hp => odd_square_mod_eight (hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))), heq]
  push_cast
  have hzero : (Nat.totient (m ^ 2) : ZMod 8) = 0 := by
    rw [← ZMod.natCast_mod (Nat.totient (m ^ 2)) 8,
      Nat.mod_eq_zero_of_dvd (totient_square_dvd_eight hm hcard), Nat.cast_zero]
  rw [odd_square_mod_eight hm, hzero, add_zero]

theorem supported_prime_has_divisor_source {m q : ℕ} (hm : m ≠ 0)
    (hq : q ∈ m.primeFactors)
    (heq : ArithmeticFunction.sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    ∃ p ∈ m.primeFactors, p ≠ q ∧
      q ∣ ∑ j ∈ Finset.range (2 * m.factorization p + 1), p ^ j := by
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hdvd := Nat.dvd_of_mem_primeFactors hq
  have htot : q ∣ (m ^ 2).totient := by
    apply dvd_trans _ (Nat.totient_dvd_of_dvd (pow_dvd_pow_of_dvd hdvd 2))
    rw [Nat.totient_prime_pow hprime (by decide : 0 < 2)]
    simp
  have hs : q ∣ ArithmeticFunction.sigma 1 (m ^ 2) := by
    rw [heq]
    exact dvd_add (dvd_trans hdvd (dvd_pow_self m (by decide))) htot
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
    (pow_ne_zero _ hm)] at hs
  simp only [Nat.primeFactors_pow m (by decide : (2 : ℕ) ≠ 0), Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul, mul_one] at hs
  obtain ⟨p, hp, hdiv⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hs
  refine ⟨p, hp, ?_, hdiv⟩
  rintro rfl
  have hz : ((∑ j ∈ Finset.range (2 * m.factorization p + 1), p ^ j : ℕ) :
      ZMod p) = 0 := by
    rw [← ZMod.natCast_mod _ p, Nat.mod_eq_zero_of_dvd hdiv, Nat.cast_zero]
  push_cast at hz
  simp [Finset.sum_range_succ', zero_pow (Nat.succ_ne_zero _)] at hz
  let : Fact p.Prime := ⟨hprime⟩
  exact one_ne_zero hz

theorem supported_prime_has_odd_order_source {m q : ℕ} (hm : m ≠ 0)
    (hq : q ∈ m.primeFactors)
    (heq : ArithmeticFunction.sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    ∃ p ∈ m.primeFactors, p ≠ q ∧
      Odd (orderOf (p : ZMod q)) ∧ orderOf (p : ZMod q) ∣ q - 1 := by
  obtain ⟨p, hp, hne, hdiv⟩ := supported_prime_has_divisor_source hm hq heq
  let : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
  let k := 2 * m.factorization p + 1
  have hsum : (∑ j ∈ Finset.range k, (p : ZMod q) ^ j) = 0 := by
    have hz : ((∑ j ∈ Finset.range k, p ^ j : ℕ) : ZMod q) = 0 := by
      rw [← ZMod.natCast_mod _ q, Nat.mod_eq_zero_of_dvd hdiv, Nat.cast_zero]
    exact_mod_cast hz
  have hpow : (p : ZMod q) ^ k = 1 := by
    have h := geom_sum_mul (p : ZMod q) k
    rw [hsum, zero_mul] at h
    exact sub_eq_zero.mp h.symm
  have hnonzero : (p : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (show k ≠ 0 by dsimp [k]; omega)] at hpow
    exact zero_ne_one hpow
  exact ⟨p, hp, hne, (show Odd k from ⟨m.factorization p, rfl⟩).of_dvd_nat
    (orderOf_dvd_of_pow_eq_one hpow),
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnonzero)⟩

theorem supported_prime_passes_modular_power_test {m q t r : ℕ} (hm : m ≠ 0)
    (hq : q ∈ m.primeFactors) (hr : q - 1 = 2 ^ t * r)
    (heq : ArithmeticFunction.sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    ∃ p ∈ m.primeFactors, p ≠ q ∧ (p : ZMod q) ^ r = 1 := by
  obtain ⟨p, hp, hne, hodd, hdiv⟩ := supported_prime_has_odd_order_source hm hq heq
  rw [hr] at hdiv
  have hcoprime : (orderOf (p : ZMod q)).Coprime (2 ^ t) :=
    (Nat.coprime_two_right.mpr hodd).pow_right t
  exact ⟨p, hp, hne, orderOf_dvd_iff_pow_eq_one.mp (hcoprime.dvd_of_dvd_mul_left hdiv)⟩

theorem no_solution_with_largest_fermat_prime {m q t : ℕ} (hm : m ≠ 0)
    (hq : q ∈ m.primeFactors) (hmax : ∀ p ∈ m.primeFactors, p ≤ q)
    (hpower : q - 1 = 2 ^ t) :
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2) := by
  intro heq
  obtain ⟨p, hp, hne, hcongr⟩ :=
    supported_prime_passes_modular_power_test hm hq
      (show q - 1 = 2 ^ t * 1 by simpa using hpower) heq
  rw [pow_one] at hcongr
  have hlt : p < q := lt_of_le_of_ne (hmax p hp) hne
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hmod : p % q = 1 % q := by
    have hcast : (p : ZMod q) = ((1 : ℕ) : ZMod q) := by simpa using hcongr
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hcast
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hprime.one_lt] at hmod
  exact (Nat.prime_of_mem_primeFactors hp).ne_one hmod

theorem outside_prime_excludes_exponent {m p q : ℕ} (hm : m ≠ 0)
    (hp : p ∈ m.primeFactors) (hq : q.Prime) (hout : ¬ q ∣ m) (hdiv : q ∣ p - 1)
    (heq : ArithmeticFunction.sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    ¬ q ∣ 2 * m.factorization p + 1 := by
  intro hk
  have hpprime := Nat.prime_of_mem_primeFactors hp
  have hp1 : (p : ZMod q) = 1 := by
    have hz : ((p - 1 : ℕ) : ZMod q) = 0 := by
      rw [← ZMod.natCast_mod _ q, Nat.mod_eq_zero_of_dvd hdiv, Nat.cast_zero]
    rw [Nat.cast_sub hpprime.one_lt.le, Nat.cast_one] at hz
    exact sub_eq_zero.mp hz
  have hlocal : q ∣ ∑ j ∈ Finset.range (2 * m.factorization p + 1), p ^ j := by
    apply Nat.dvd_of_mod_eq_zero
    have hz : ((∑ j ∈ Finset.range (2 * m.factorization p + 1), p ^ j : ℕ) :
        ZMod q) = 0 := by
      push_cast
      simp only [hp1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [← ZMod.natCast_mod _ q, Nat.mod_eq_zero_of_dvd hk, Nat.cast_zero]
    simpa only [ZMod.val_natCast, ZMod.val_zero] using congrArg ZMod.val hz
  have hs : q ∣ ArithmeticFunction.sigma 1 (m ^ 2) := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (pow_ne_zero _ hm)]
    simp only [Nat.primeFactors_pow m (by decide : (2 : ℕ) ≠ 0), Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul, mul_one]
    exact hlocal.trans (Finset.dvd_prod_of_mem _ hp)
  have ht : q ∣ (m ^ 2).totient := by
    have hd : p ∣ m ^ 2 := (Nat.dvd_of_mem_primeFactors hp).trans (dvd_pow_self m (by decide))
    apply dvd_trans _ (Nat.totient_dvd_of_dvd hd)
    rwa [Nat.totient_prime hpprime]
  rw [heq] at hs
  exact hout (hq.dvd_of_dvd_pow ((Nat.dvd_add_iff_left ht).mpr hs))

theorem normalized_equation_iff {m : ℕ} (hm : m ≠ 0) :
    ArithmeticFunction.sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2) ↔
      (∏ p ∈ m.primeFactors,
        ((∑ j ∈ Finset.range (2 * m.factorization p + 1), (p : ℚ) ^ j) /
          (p : ℚ) ^ (2 * m.factorization p))) =
        1 + ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹) := by
  have hn : m ^ 2 ≠ 0 := pow_ne_zero _ hm
  have hσ := congrArg (fun n : ℕ => (n : ℚ))
    (ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hn)
  have hnprod := congrArg (fun n : ℕ => (n : ℚ)) (Nat.prod_primeFactors_pow_factorization hn)
  simp only [Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, mul_one,
    Nat.primeFactors_pow m (by decide : (2 : ℕ) ≠ 0), Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul] at hσ hnprod
  have hφ := Nat.totient_eq_mul_prod_factors (m ^ 2)
  rw [Nat.primeFactors_pow m (by decide : (2 : ℕ) ≠ 0)] at hφ
  rw [Finset.prod_div_distrib, ← hσ, ← hnprod, ← Nat.cast_pow]
  rw [div_eq_iff (by exact_mod_cast hn), add_mul, one_mul, mul_comm _ (↑(m ^ 2) : ℚ)]
  rw [← hφ]
  exact_mod_cast Iff.rfl

theorem normalized_local_factor {p : ℚ} (hp : 1 < p) (e : ℕ) :
    (∑ j ∈ Finset.range (e + 1), p ^ j) / p ^ e =
      p / (p - 1) * (1 - 1 / p ^ (e + 1)) := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hsum : (∑ j ∈ Finset.range (e + 1), p ^ j) =
      (p ^ (e + 1) - 1) / (p - 1) :=
    (eq_div_iff hp1).mpr (geom_sum_mul p (e + 1))
  rw [hsum, pow_succ]
  field_simp [hp0, hp1]

theorem normalized_local_factor_upper {p : ℚ} (hp : 1 < p) (e : ℕ) :
    (∑ j ∈ Finset.range (e + 1), p ^ j) / p ^ e ≤ p / (p - 1) := by
  rw [normalized_local_factor hp]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

theorem normalized_local_factor_eq_inverse_sum {p : ℚ} (hp : 1 < p) (e : ℕ) :
    (∑ j ∈ Finset.range (e + 1), p ^ j) / p ^ e =
      ∑ j ∈ Finset.range (e + 1), (p⁻¹) ^ j := by
  rw [Finset.sum_div, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hjle : j ≤ e := by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have he : e + 1 - 1 - j + j = e := by omega
  have hp0 : p ≠ 0 := by linarith
  conv_lhs => arg 2; rw [← he, pow_add]
  rw [inv_pow]
  field_simp [hp0]

theorem inverse_sum_mono_exponent {p : ℚ} (hp : 0 ≤ p) {e f : ℕ} (hef : e ≤ f) :
    (∑ j ∈ Finset.range (e + 1), (p⁻¹) ^ j) ≤
      ∑ j ∈ Finset.range (f + 1), (p⁻¹) ^ j := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hef))
  intro j _ _
  exact pow_nonneg (inv_nonneg.mpr hp) _

theorem inverse_sum_antitone_base {p q : ℚ} (hp : 0 < p) (hpq : p ≤ q) (e : ℕ) :
    (∑ j ∈ Finset.range (e + 1), (q⁻¹) ^ j) ≤
      ∑ j ∈ Finset.range (e + 1), (p⁻¹) ^ j := by
  apply Finset.sum_le_sum
  intro j _
  exact pow_le_pow_left₀ (inv_nonneg.mpr (hp.le.trans hpq)) (inv_anti₀ hp hpq) _

theorem totient_factor_mono {p q : ℚ} (hp : 0 < p) (hpq : p ≤ q) :
    1 - p⁻¹ ≤ 1 - q⁻¹ :=
  sub_le_sub_left (inv_anti₀ hp hpq) 1

theorem inverse_sum_interval {lo p hi : ℚ} (hlo : 0 < lo) (hlp : lo ≤ p) (hph : p ≤ hi)
    {a e b : ℕ} (hae : a ≤ e) (heb : e ≤ b) :
    (∑ j ∈ Finset.range (a + 1), (hi⁻¹) ^ j) ≤
        (∑ j ∈ Finset.range (e + 1), (p⁻¹) ^ j) ∧
      (∑ j ∈ Finset.range (e + 1), (p⁻¹) ^ j) ≤
        ∑ j ∈ Finset.range (b + 1), (lo⁻¹) ^ j := by
  have hp : 0 < p := hlo.trans_le hlp
  exact ⟨(inverse_sum_antitone_base hp hph a).trans (inverse_sum_mono_exponent hp.le hae),
    (inverse_sum_antitone_base hlo hlp e).trans (inverse_sum_mono_exponent hlo.le heb)⟩

theorem interval_products_exclude {ι : Type*} (indices : Finset ι)
    (sLower s sUpper qLower q qUpper : ι → ℚ)
    (hs : ∀ i ∈ indices, 0 ≤ sLower i ∧ sLower i ≤ s i ∧ s i ≤ sUpper i)
    (hq : ∀ i ∈ indices, 0 ≤ qLower i ∧ qLower i ≤ q i ∧ q i ≤ qUpper i)
    (hdisjoint :
      (∏ i ∈ indices, sUpper i) < 1 + ∏ i ∈ indices, qLower i ∨
      1 + (∏ i ∈ indices, qUpper i) < ∏ i ∈ indices, sLower i) :
    (∏ i ∈ indices, s i) ≠ 1 + ∏ i ∈ indices, q i := by
  have hsl := Finset.prod_le_prod (fun i hi => (hs i hi).1) (fun i hi => (hs i hi).2.1)
  have hsu := Finset.prod_le_prod
    (fun i hi => (hs i hi).1.trans (hs i hi).2.1) (fun i hi => (hs i hi).2.2)
  have hql := Finset.prod_le_prod (fun i hi => (hq i hi).1) (fun i hi => (hq i hi).2.1)
  have hqu := Finset.prod_le_prod
    (fun i hi => (hq i hi).1.trans (hq i hi).2.1) (fun i hi => (hq i hi).2.2)
  intro heq
  rcases hdisjoint with h | h <;> linarith

def TupleCandidate {k : ℕ} (p a : Fin k → ℕ) : Prop :=
  StrictMono p ∧ (∀ i, (p i).Prime ∧ 3 ≤ p i ∧ 1 ≤ a i) ∧
      (¬ ((∃ i, p i = 3) ∧ ∃ i, p i = 5)) ∧
      (∀ i t r, p i - 1 = 2 ^ t * r →
        ∃ j, j ≠ i ∧ (p j : ZMod (p i)) ^ r = 1) ∧
      (∀ i q, q.Prime → (∀ j, p j ≠ q) → q ∣ p i - 1 → ¬ q ∣ 2 * a i + 1) ∧
      (3 ≤ k → (∏ i, (1 + (a i : ZMod 8) * (1 + p i))) = 1) ∧
      (∏ i, ∑ j ∈ Finset.range (2 * a i + 1), ((p i : ℚ)⁻¹) ^ j) =
        1 + ∏ i, (1 - (p i : ℚ)⁻¹)

theorem ordered_prime_candidate {m k : ℕ} (hm : Odd m) (hcard : m.primeFactors.card = k)
    (h15 : ¬ 15 ∣ m)
    (heq : ArithmeticFunction.sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    ∃ p a : Fin k → ℕ, TupleCandidate p a := by
  let p := m.primeFactors.orderEmbOfFin hcard
  have hmem (i : Fin k) : p i ∈ m.primeFactors :=
    m.primeFactors.orderEmbOfFin_mem hcard i
  have hm0 : m ≠ 0 := by obtain ⟨j, hj⟩ := hm; omega
  refine ⟨p, fun i => m.factorization (p i), p.strictMono, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hprime := Nat.prime_of_mem_primeFactors (hmem i)
    have hodd : Odd (p i) := hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hmem i))
    have htwo := hprime.two_le
    have hpos : m.factorization (p i) ≠ 0 := by
      apply Finsupp.mem_support_iff.mp
      simpa only [Nat.support_factorization] using hmem i
    have hn2 : p i ≠ 2 := by
      intro h
      rw [h] at hodd
      norm_num at hodd
    exact ⟨hprime, by omega, Nat.pos_of_ne_zero hpos⟩
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have h3 := Nat.dvd_of_mem_primeFactors (hi ▸ hmem i)
    have h5 := Nat.dvd_of_mem_primeFactors (hj ▸ hmem j)
    exact h15 ((show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd h3 h5)
  · intro i t r hr
    obtain ⟨q, hq, hne, hpow⟩ :=
      supported_prime_passes_modular_power_test hm0 (hmem i) hr heq
    have hrange : q ∈ Set.range p := by
      rw [show Set.range p = (m.primeFactors : Set ℕ) from
        m.primeFactors.range_orderEmbOfFin hcard]
      exact hq
    obtain ⟨j, rfl⟩ := hrange
    exact ⟨j, fun h => hne (congrArg (fun x => p x) h), hpow⟩
  · intro i q hq hnot hdiv
    apply outside_prime_excludes_exponent hm0 (hmem i) hq _ hdiv heq
    intro hqm
    have hmemq : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqm, hm0⟩
    have hrange : q ∈ Set.range p := by
      rw [show Set.range p = (m.primeFactors : Set ℕ) from
        m.primeFactors.range_orderEmbOfFin hcard]
      exact hmemq
    obtain ⟨j, hj⟩ := hrange
    exact hnot j hj
  · intro hk
    have h := equation_forces_mod_eight hm (by omega : 3 ≤ m.primeFactors.card) heq
    rw [← m.primeFactors.map_orderEmbOfFin_univ hcard, Finset.prod_map] at h
    exact h
  · have h := (normalized_equation_iff hm0).mp heq
    rw [← m.primeFactors.map_orderEmbOfFin_univ hcard, Finset.prod_map, Finset.prod_map] at h
    convert h using 1 <;> try rfl
    apply Finset.prod_congr rfl
    intro i _
    exact (normalized_local_factor_eq_inverse_sum (by exact_mod_cast
      (Nat.prime_of_mem_primeFactors (hmem i)).one_lt) _).symm

theorem inverse_sum_lower_one {p : ℚ} (hp : 0 ≤ p) (e : ℕ) :
    1 ≤ ∑ j ∈ Finset.range (e + 1), (p⁻¹) ^ j := by
  simpa using inverse_sum_mono_exponent hp (Nat.zero_le e)

theorem inverse_sum_upper_unbounded {p lo : ℚ} (hlo : 1 < lo) (hlp : lo ≤ p) (e : ℕ) :
    (∑ j ∈ Finset.range (e + 1), (p⁻¹) ^ j) ≤ lo / (lo - 1) := by
  calc
    _ ≤ ∑ j ∈ Finset.range (e + 1), (lo⁻¹) ^ j :=
      inverse_sum_antitone_base (by linarith) hlp e
    _ = (∑ j ∈ Finset.range (e + 1), lo ^ j) / lo ^ e :=
      (normalized_local_factor_eq_inverse_sum hlo e).symm
    _ ≤ _ := normalized_local_factor_upper hlo e

theorem totient_factor_lower_zero {p : ℚ} (hp : 1 ≤ p) : 0 ≤ 1 - p⁻¹ := by
  have h := inv_anti₀ (by norm_num : (0 : ℚ) < 1) hp
  simpa using sub_nonneg.mpr h

theorem totient_factor_upper_one {p : ℚ} (hp : 0 ≤ p) : 1 - p⁻¹ ≤ 1 :=
  sub_le_self _ (inv_nonneg.mpr hp)

def inversePowerSum (p e : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (e + 1), ((p : ℚ)⁻¹) ^ j

def sigmaLower (pUpper : Option ℕ) (eLower : ℕ) : ℚ :=
  match pUpper with
  | none => 1
  | some p => inversePowerSum p eLower

def sigmaUpper (pLower : ℕ) (eUpper : Option ℕ) : ℚ :=
  match eUpper with
  | none => (pLower : ℚ) / ((pLower : ℚ) - 1)
  | some e => inversePowerSum pLower e

theorem sigmaLower_sound {p e eLower : ℕ} {pUpper : Option ℕ}
    (hp : 0 < p) (he : eLower ≤ e)
    (hu : ∀ upper, pUpper = some upper → p ≤ upper) :
    sigmaLower pUpper eLower ≤ inversePowerSum p e := by
  cases pUpper with
  | none => exact inverse_sum_lower_one (by positivity) _
  | some upper =>
    have hpu := hu upper rfl
    exact (inverse_sum_antitone_base (by exact_mod_cast hp) (by exact_mod_cast hpu) _).trans
      (inverse_sum_mono_exponent (by positivity) he)

theorem sigmaUpper_sound {p pLower e : ℕ} {eUpper : Option ℕ}
    (hlo : 1 < pLower) (hp : pLower ≤ p)
    (hu : ∀ upper, eUpper = some upper → e ≤ upper) :
    inversePowerSum p e ≤ sigmaUpper pLower eUpper := by
  cases eUpper with
  | none => exact inverse_sum_upper_unbounded (by exact_mod_cast hlo) (by exact_mod_cast hp) _
  | some upper =>
    have hloQ : (0 : ℚ) < pLower := by exact_mod_cast (Nat.zero_lt_of_lt hlo)
    exact (inverse_sum_antitone_base hloQ (by exact_mod_cast hp) _).trans
      (inverse_sum_mono_exponent hloQ.le (hu upper rfl))

def totientUpper (pUpper : Option ℕ) : ℚ :=
  match pUpper with
  | none => 1
  | some p => 1 - (p : ℚ)⁻¹

def intervalLeaf {k : ℕ} (pLower eLower : Fin k → ℕ)
    (pUpper eUpper : Fin k → Option ℕ) : Bool :=
  decide (
    (∏ i, sigmaUpper (pLower i) (eUpper i)) < 1 + ∏ i, (1 - (pLower i : ℚ)⁻¹) ∨
    1 + (∏ i, totientUpper (pUpper i)) < ∏ i, sigmaLower (pUpper i) (eLower i))

theorem intervalLeaf_sound {k : ℕ} {p a pLower eLower : Fin k → ℕ}
    {pUpper eUpper : Fin k → Option ℕ}
    (hcheck : intervalLeaf pLower eLower pUpper eUpper = true)
    (hlo : ∀ i, 1 < pLower i ∧ pLower i ≤ p i ∧ eLower i ≤ a i)
    (hpu : ∀ i upper, pUpper i = some upper → p i ≤ upper)
    (heu : ∀ i upper, eUpper i = some upper → a i ≤ upper) :
    (∏ i, inversePowerSum (p i) (a i)) ≠ 1 + ∏ i, (1 - (p i : ℚ)⁻¹) := by
  apply interval_products_exclude Finset.univ
    (fun i => sigmaLower (pUpper i) (eLower i)) _
    (fun i => sigmaUpper (pLower i) (eUpper i))
    (fun i => 1 - (pLower i : ℚ)⁻¹) _ (fun i => totientUpper (pUpper i))
  · intro i _
    have hi := hlo i
    have hp : 0 < p i := by omega
    refine ⟨?_, sigmaLower_sound hp hi.2.2 (hpu i), sigmaUpper_sound hi.1 hi.2.1 (heu i)⟩
    cases pUpper i with
    | none => simp [sigmaLower]
    | some upper =>
      exact (by norm_num : (0 : ℚ) ≤ 1).trans (inverse_sum_lower_one (by positivity) _)
  · intro i _
    have hi := hlo i
    have hp : 0 < p i := by omega
    refine ⟨totient_factor_lower_zero (by exact_mod_cast hi.1.le),
      totient_factor_mono (by exact_mod_cast (Nat.zero_lt_of_lt hi.1))
        (by exact_mod_cast hi.2.1), ?_⟩
    cases h : pUpper i with
    | none => exact totient_factor_upper_one (by positivity)
    | some upper =>
      exact totient_factor_mono (by exact_mod_cast hp) (by exact_mod_cast hpu i upper h)
  · exact of_decide_eq_true hcheck

def splitTwos (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, n)
  | fuel + 1 =>
    if n = 0 ∨ n % 2 = 1 then (0, n)
    else
      let parts := splitTwos (n / 2) fuel
      (parts.1 + 1, parts.2)

def divisorSourceLeaf {k : ℕ} (p : Fin k → ℕ) : Bool :=
  (List.finRange k).any fun i =>
    let (t, r) := splitTwos (p i - 1) (p i).log2
    decide (p i - 1 = 2 ^ t * r) &&
      (List.finRange k).all fun j => decide (j = i ∨ (p j : ZMod (p i)) ^ r ≠ 1)

theorem divisorSourceLeaf_sound {k : ℕ} {p : Fin k → ℕ}
    (hcheck : divisorSourceLeaf p = true)
    (hsource : ∀ i t r, p i - 1 = 2 ^ t * r →
      ∃ j, j ≠ i ∧ (p j : ZMod (p i)) ^ r = 1) : False := by
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hcheck
  let t := (splitTwos (p i - 1) (p i).log2).1
  let r := (splitTwos (p i - 1) (p i).log2).2
  change (decide (p i - 1 = 2 ^ t * r) &&
    (List.finRange k).all fun j => decide (j = i ∨ (p j : ZMod (p i)) ^ r ≠ 1)) = true at hi
  have ⟨hfactor, hmissing⟩ := Bool.and_eq_true_iff.mp hi
  obtain ⟨j, hne, hpow⟩ := hsource i t r (of_decide_eq_true hfactor)
  have hbad : j = i ∨ (p j : ZMod (p i)) ^ r ≠ 1 :=
    of_decide_eq_true (List.all_eq_true.mp hmissing j (by simp))
  exact hbad.elim hne (fun h => h hpow)

theorem local_factor_mod_eight_period (p a : ℕ) (hp : Odd p) :
    1 + (a : ZMod 8) * (1 + p) = 1 + ((a % 4 : ℕ) : ZMod 8) * (1 + p) := by
  obtain ⟨j, hj⟩ := hp
  have hz : (4 : ZMod 8) * (1 + (p : ZMod 8)) = 0 := by
    rw [hj]
    push_cast
    ring_nf
    rw [show (8 : ZMod 8) = 0 by decide, mul_zero, add_zero]
  have ha : (a : ZMod 8) = ((a % 4 : ℕ) : ZMod 8) + 4 * (a / 4 : ℕ) := by
    have h := congrArg (fun n : ℕ => (n : ZMod 8)) (Nat.mod_add_div a 4).symm
    push_cast at h
    exact h
  rw [ha]
  linear_combination ((a / 4 : ℕ) : ZMod 8) * hz

def modEightLeaf {k : ℕ} (p : Fin k → ℕ) (fixed : Fin k → Option ℕ) : Bool :=
  decide (¬ ∃ r : Fin k → Fin 4,
    (∀ i e, fixed i = some e → (r i).val = e % 4) ∧
    (∏ i, (1 + ((r i).val : ZMod 8) * (1 + p i))) = 1)

theorem modEightLeaf_sound {k : ℕ} {p a : Fin k → ℕ} {fixed : Fin k → Option ℕ}
    (hcheck : modEightLeaf p fixed = true)
    (hodd : ∀ i, Odd (p i))
    (hfixed : ∀ i e, fixed i = some e → a i = e)
    (hproduct : (∏ i, (1 + (a i : ZMod 8) * (1 + p i))) = 1) : False := by
  apply of_decide_eq_true hcheck
  refine ⟨fun i => ⟨a i % 4, Nat.mod_lt _ (by decide)⟩, ?_, ?_⟩
  · intro i e he
    change a i % 4 = e % 4
    rw [hfixed i e he]
  · calc
      _ = ∏ i, (1 + (a i : ZMod 8) * (1 + p i)) :=
        Finset.prod_congr rfl fun i _ => (local_factor_mod_eight_period _ _ (hodd i)).symm
      _ = 1 := hproduct

def outsidePrimeLeaf {k : ℕ} (p : Fin k → ℕ) (fixed : Fin k → Option ℕ) : Bool :=
  (List.finRange k).any fun i =>
    match fixed i with
    | none => false
    | some e => (List.range (p i)).any fun q =>
      decide (q.Prime ∧ q ∣ p i - 1 ∧ q ∣ 2 * e + 1) && (List.finRange k).all fun j => decide (p j ≠ q)

theorem outsidePrimeLeaf_sound {k : ℕ} {p a : Fin k → ℕ} {fixed : Fin k → Option ℕ}
    (hcheck : outsidePrimeLeaf p fixed = true)
    (hfixed : ∀ i e, fixed i = some e → a i = e)
    (hconstraint : ∀ i q, q.Prime → (∀ j, p j ≠ q) → q ∣ p i - 1 →
      ¬ q ∣ 2 * a i + 1) : False := by
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hcheck
  cases h : fixed i with
  | none => simp [h] at hi
  | some e =>
    rw [h] at hi
    obtain ⟨q, _, htest⟩ := List.any_eq_true.mp hi
    have ⟨hdiv, hout⟩ := Bool.and_eq_true_iff.mp htest
    have outside (j : Fin k) : p j ≠ q :=
      of_decide_eq_true (List.all_eq_true.mp hout j (by simp))
    obtain ⟨hprime, hpred, hexp⟩ := of_decide_eq_true hdiv
    have hbad := hconstraint i q hprime outside hpred
    rw [hfixed i e h] at hbad
    exact hbad hexp

end A228947
