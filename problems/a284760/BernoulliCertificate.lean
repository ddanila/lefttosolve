import QuarticPairing
import PackedProduct
import Mathlib.Data.Nat.Prime.Factorial

namespace OMA.A284760

open Finset

private theorem ratCast_sum_zmod (q : ℕ) [Fact q.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, ¬ q ∣ (f i).den) :
    ((∑ i ∈ s, f i : ℚ) : ZMod q) = ∑ i ∈ s, (f i : ZMod q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (mem_insert_self _ _)
    have hfs : ∀ i ∈ s, ¬ q ∣ (f i).den := fun i hi => hf i (mem_insert_of_mem hi)
    have hsum : ¬ q ∣ (∑ i ∈ s, f i).den := by
      have hcop : (∏ i ∈ s, (f i).den).Coprime q :=
        Nat.Coprime.prod_left fun i hi => ((Fact.out : q.Prime).coprime_iff_not_dvd.mpr
          (hfs i hi)).symm
      exact (Fact.out : q.Prime).coprime_iff_not_dvd.mp
        (Nat.Coprime.of_dvd_left (Rat.den_sum_dvd_prod_den _ _) hcop).symm
    rw [sum_insert ha, sum_insert ha, Rat.cast_add_of_ne_zero
      (fun h => hfa ((ZMod.natCast_eq_zero_iff _ _).mp h))
      (fun h => hsum ((ZMod.natCast_eq_zero_iff _ _).mp h)), ih hfs]

private theorem bernoulli_binomial_zmod (q n : ℕ) [Fact q.Prime] (hn : n + 1 < q) :
    (∑ i ∈ range (n + 1), ((n + 1).choose i : ZMod q) * (bernoulli i : ZMod q)) =
      if n = 0 then 1 else 0 := by
  let f (i : ℕ) : ℚ := ((n + 1).choose i : ℚ) * bernoulli i
  have hb (i : ℕ) (hi : i ∈ range (n + 1)) : ¬ q ∣ (bernoulli i).den :=
    bernoulli_den_not_dvd_of_lt q i (by have := mem_range.mp hi; omega)
  have hf (i : ℕ) (hi : i ∈ range (n + 1)) : ¬ q ∣ (f i).den := by
    intro hd
    have hh := hd.trans (Rat.mul_den_dvd (((n + 1).choose i : ℕ) : ℚ) (bernoulli i))
    simp only [Rat.den_natCast, one_mul] at hh
    exact hb i hi hh
  have hs := ratCast_sum_zmod q (range (n + 1)) f hf
  have he : (∑ i ∈ range (n + 1), f i) = if n = 0 then 1 else 0 := by
    simp [f]
  rw [he] at hs
  calc
    _ = ∑ i ∈ range (n + 1), (f i : ZMod q) := by
      apply sum_congr rfl
      intro i hi
      change _ = (((((n + 1).choose i : ℕ) : ℚ) * bernoulli i : ℚ) : ZMod q)
      rw [Rat.cast_mul_of_ne_zero]
      · simp
      · simp
      · exact fun hz => hb i hi ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    _ = _ := by
      rw [← hs]
      by_cases h : n = 0 <;> simp [h]

private theorem factorial_zmod_ne_zero (q k : ℕ) [Fact q.Prime] (hk : k < q) :
    (k.factorial : ZMod q) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff, (Fact.out : q.Prime).dvd_factorial]
  omega

/-- The factorial-normalized Bernoulli coefficients modulo q. -/
noncomputable def bernoulliModCoeff (q : ℕ) [Fact q.Prime] (i : ℕ) : ZMod q :=
  (bernoulli i : ZMod q) / (i.factorial : ZMod q)

theorem bernoulliModCoeff_convolution (q n : ℕ) [Fact q.Prime] (hn : n + 1 < q) :
    (∑ i ∈ range (n + 1), bernoulliModCoeff q i *
      ((n + 1 - i).factorial : ZMod q)⁻¹) = if n = 0 then 1 else 0 := by
  have hd := factorial_zmod_ne_zero q (n + 1) hn
  apply mul_left_cancel₀ hd
  rw [mul_sum]
  calc
    _ = ∑ i ∈ range (n + 1), ((n + 1).choose i : ZMod q) * (bernoulli i : ZMod q) := by
      apply sum_congr rfl
      intro i hi
      have hil := mem_range.mp hi
      have hf := factorial_zmod_ne_zero q i (by omega)
      have hg := factorial_zmod_ne_zero q (n + 1 - i) (by omega)
      have hm : ((n + 1).choose i : ZMod q) * (i.factorial : ZMod q) *
          ((n + 1 - i).factorial : ZMod q) = ((n + 1).factorial : ZMod q) := by
        simpa only [Nat.cast_mul] using
          congrArg (fun x : ℕ => (x : ZMod q)) (Nat.choose_mul_factorial_mul_factorial hil.le)
      rw [bernoulliModCoeff, ← hm]
      field_simp
    _ = _ := by
      rw [bernoulli_binomial_zmod q n hn]
      cases n <;> simp

/-- The truncated convolution determines its unknown coefficients
successively, since the constant multiplier is 1. -/
theorem eq_bernoulliModCoeff_of_convolution (q bound : ℕ) [Fact q.Prime]
    (hbound : bound + 1 < q) (coeff : ℕ → ZMod q)
    (hconv : ∀ n ≤ bound, (∑ i ∈ range (n + 1),
      coeff i * ((n + 1 - i).factorial : ZMod q)⁻¹) = if n = 0 then 1 else 0) :
    ∀ n ≤ bound, coeff n = bernoulliModCoeff q n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have h := (hconv n hn).trans (bernoulliModCoeff_convolution q n (by omega)).symm
    rw [sum_range_succ, sum_range_succ] at h
    have hs : (∑ i ∈ range n, coeff i * ((n + 1 - i).factorial : ZMod q)⁻¹) =
        ∑ i ∈ range n, bernoulliModCoeff q i * ((n + 1 - i).factorial : ZMod q)⁻¹ := by
      apply sum_congr rfl
      intro i hi
      have hil := mem_range.mp hi
      rw [ih i hil (hil.le.trans hn)]
    rw [hs] at h
    simpa [show n + 1 - n = 1 by omega] using h

/-- A nonzero certified coefficient excludes divisibility of the Bernoulli numerator. -/
theorem bernoulli_num_not_dvd_of_convolution (q n : ℕ) [Fact q.Prime] (hn : n + 1 < q)
    (coeff : ℕ → ZMod q) (hcoeff : coeff n ≠ 0)
    (hconv : ∀ j ≤ n, (∑ i ∈ range (j + 1),
      coeff i * ((j + 1 - i).factorial : ZMod q)⁻¹) = if j = 0 then 1 else 0) :
    ¬ (q : ℤ) ∣ (bernoulli n).num := by
  intro hd
  apply hcoeff
  rw [eq_bernoulliModCoeff_of_convolution q n hn coeff hconv n le_rfl, bernoulliModCoeff,
    Rat.cast_def, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd, zero_div, zero_div]

/-- Coefficients of (exp(X) - 1) / X up to the tested degree. -/
def inverseFactorialVector (q n : ℕ) [Fact q.Prime] : Fin (n + 1) → ZMod q :=
  fun i => ((i.val + 1).factorial : ZMod q)⁻¹

/-- Recover all coefficients from the digits of a checked packed product. -/
theorem eq_bernoulliModCoeff_of_packed_product (q n base : ℕ) [Fact q.Prime]
    (hn : n + 1 < q) (hbase : (n + 1) * (q - 1) ^ 2 < base)
    (f : Fin (n + 1) → ZMod q)
    (hproduct : ∀ j ≤ n,
      (packCoefficients q (n + 1) base f *
        packCoefficients q (n + 1) base (inverseFactorialVector q n) / base ^ j % base : ℕ) % q =
          if j = 0 then 1 else 0) :
    ∀ i : Fin (n + 1), f i = bernoulliModCoeff q i.val := by
  let coeff (i : ℕ) : ZMod q := if h : i < n + 1 then f ⟨i, h⟩ else 0
  have hc : ∀ j ≤ n, (∑ i ∈ range (j + 1),
      coeff i * ((j + 1 - i).factorial : ZMod q)⁻¹) = if j = 0 then 1 else 0 := by
    intro j hj
    have hb : (j + 1) * (q - 1) ^ 2 < base :=
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ hj)).trans_lt hbase
    have hd := packed_modular_product_coeff q (n + 1) (n + 1) base j f
      (inverseFactorialVector q n) hb
    have hv := congrArg (fun t : ℕ => (t : ZMod q)) (hproduct j hj)
    rw [ZMod.natCast_mod, hd] at hv
    have he : (((Polynomial.ofFn (n + 1) f) *
        Polynomial.ofFn (n + 1) (inverseFactorialVector q n))).coeff j =
        ∑ i ∈ range (j + 1), coeff i * ((j + 1 - i).factorial : ZMod q)⁻¹ := by
      rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_map]
      change (∑ i ∈ range (j + 1), (Polynomial.ofFn (n + 1) f).coeff i *
        (Polynomial.ofFn (n + 1) (inverseFactorialVector q n)).coeff (j - i)) = _
      apply sum_congr rfl
      intro i hi
      have hil := mem_range.mp hi
      have hfi : i < n + 1 := by omega
      have hgi : j - i < n + 1 := by omega
      rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hfi, Polynomial.ofFn_coeff_eq_val_of_lt _ hgi]
      simp only [coeff, dif_pos hfi, inverseFactorialVector]
      rw [show j - i + 1 = j + 1 - i by omega]
    rw [he] at hv
    by_cases h : j = 0 <;> simpa [h] using hv
  intro i
  have hi := eq_bernoulliModCoeff_of_convolution q n hn coeff hc i.val
    (Nat.le_of_lt_succ i.isLt)
  simpa only [coeff, dif_pos i.isLt] using hi

theorem bernoulliModCoeff_eq_zero_of_num_dvd (q n : ℕ) [Fact q.Prime]
    (hd : (q : ℤ) ∣ (bernoulli n).num) : bernoulliModCoeff q n = 0 := by
  rw [bernoulliModCoeff, Rat.cast_def, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd,
    zero_div, zero_div]

/-- Verify a modular Bernoulli coefficient using the digits of one packed product. -/
theorem bernoulli_num_not_dvd_of_packed_product (q n base : ℕ) [Fact q.Prime]
    (hn : n + 1 < q) (hbase : (n + 1) * (q - 1) ^ 2 < base)
    (f : Fin (n + 1) → ZMod q) (hnonzero : f ⟨n, Nat.lt_succ_self _⟩ ≠ 0)
    (hproduct : ∀ j ≤ n,
      (packCoefficients q (n + 1) base f *
        packCoefficients q (n + 1) base (inverseFactorialVector q n) / base ^ j % base : ℕ) % q =
          if j = 0 then 1 else 0) :
    ¬ (q : ℤ) ∣ (bernoulli n).num := by
  intro hd
  apply hnonzero
  rw [eq_bernoulliModCoeff_of_packed_product q n base hn hbase f hproduct,
    bernoulliModCoeff_eq_zero_of_num_dvd q n hd]

/-- The reciprocal factorials can be proposed as data and checked by
multiplying each entry by its index plus one. -/
theorem inverseFactorialVector_eq_of_steps (q n : ℕ) [Fact q.Prime] (hn : n + 1 < q)
    (g : Fin (n + 1) → ZMod q) (hzero : g 0 = 1)
    (hstep : ∀ i : Fin n,
      g i.succ * ((i.val + 2 : ℕ) : ZMod q) = g i.castSucc) :
    g = inverseFactorialVector q n := by
  funext i
  have he (k : ℕ) (hk : k < n + 1) :
      g ⟨k, hk⟩ = inverseFactorialVector q n ⟨k, hk⟩ := by
    induction k with
    | zero => simpa [inverseFactorialVector] using hzero
    | succ k ih =>
      have hkn : k < n := by omega
      have hstep' := hstep ⟨k, hkn⟩
      change g ⟨k + 1, hk⟩ * ((k + 2 : ℕ) : ZMod q) = g ⟨k, by omega⟩ at hstep'
      rw [ih (by omega)] at hstep'
      have hfac := factorial_zmod_ne_zero q (k + 1) (by omega)
      have hd : ((k + 2 : ℕ) : ZMod q) ≠ 0 := by
        rw [ne_eq, ZMod.natCast_eq_zero_iff]
        exact fun h => (not_le_of_gt (by omega : k + 2 < q)) (Nat.le_of_dvd (by omega) h)
      apply mul_right_cancel₀ hd
      rw [hstep']
      simp only [inverseFactorialVector, Nat.factorial_succ (k + 1), Nat.cast_mul]
      field_simp
  exact he i.val i.isLt

/-- Check the convolution's constant coefficient and the remaining zero digits. -/
def bernoulliPackedCheck (q n base : ℕ) (f g : Fin (n + 1) → ZMod q) : Bool :=
  let product := packCoefficients q (n + 1) base f * packCoefficients q (n + 1) base g
  (product % base % q == 1) &&
    (zeroDigitRows q base n 1 (product / base) == List.range' 1 n)

theorem eq_bernoulliModCoeff_of_packed_check (q n base : ℕ) [Fact q.Prime]
    (hn : n + 1 < q) (hbase : (n + 1) * (q - 1) ^ 2 < base)
    (f g : Fin (n + 1) → ZMod q)
    (hzero : g 0 = 1)
    (hstep : ∀ i : Fin n, g i.succ * ((i.val + 2 : ℕ) : ZMod q) = g i.castSucc)
    (hcheck : bernoulliPackedCheck q n base f g = true) :
    ∀ i : Fin (n + 1), f i = bernoulliModCoeff q i.val := by
  have hg := inverseFactorialVector_eq_of_steps q n hn g hzero hstep
  subst g
  simp only [bernoulliPackedCheck, Bool.and_eq_true, beq_iff_eq] at hcheck
  obtain ⟨h0, hs⟩ := hcheck
  apply eq_bernoulliModCoeff_of_packed_product q n base hn hbase f
  intro j hj
  by_cases h : j = 0
  · subst j
    simpa using h0
  · have hm : j ∈ List.range' 1 n := List.mem_range'_1.mpr ⟨by omega, by omega⟩
    rw [← hs, mem_zeroDigitRows_iff] at hm
    simp only [if_neg h]
    simpa only [Nat.div_div_eq_div_mul, ← pow_succ', show j - 1 + 1 = j by omega]
      using hm.2.2

theorem bernoulli_num_not_dvd_of_packed_check (q n base : ℕ) [Fact q.Prime]
    (hn : n + 1 < q) (hbase : (n + 1) * (q - 1) ^ 2 < base)
    (f g : Fin (n + 1) → ZMod q) (hnonzero : f ⟨n, Nat.lt_succ_self _⟩ ≠ 0)
    (hzero : g 0 = 1)
    (hstep : ∀ i : Fin n, g i.succ * ((i.val + 2 : ℕ) : ZMod q) = g i.castSucc)
    (hcheck : bernoulliPackedCheck q n base f g = true) :
    ¬ (q : ℤ) ∣ (bernoulli n).num := by
  intro hd
  apply hnonzero
  rw [eq_bernoulliModCoeff_of_packed_check q n base hn hbase f g hzero hstep hcheck,
    bernoulliModCoeff_eq_zero_of_num_dvd q n hd]

end OMA.A284760
