import OMAStatements.S_oeis_a238736

namespace A238736

open OMA.S_oeis_a238736 QuadraticAlgebra

private theorem finite_cases (p : ℕ) (hp : p ≤ 31) :
    IsBalancingWieferichPrime p ↔ p = 13 ∨ p = 31 := by
  interval_cases p <;> unfold IsBalancingWieferichPrime pellQuotient <;> decide +kernel

private theorem pell_power :
    ∀ n : ℕ, ((⟨1, 1⟩ : QuadraticAlgebra ℤ 2 0) ^ n).im = pell n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    let a : QuadraticAlgebra ℤ 2 0 := ⟨1, 1⟩
    have qa : a ^ 2 = 2 * a + 1 := by
      ext <;> norm_num [a, pow_two]
    change (a ^ (n + 2)).im = _
    rw [pow_add, qa, mul_add, mul_one, mul_comm 2 a, ← mul_assoc, ← pow_succ]
    simp only [im_add, im_mul, re_ofNat, im_ofNat, mul_zero, zero_mul, add_zero, zero_add]
    change (a ^ (n + 1)).im * 2 + (a ^ n).im = _
    rw [pell_power (n+1), pell_power n, pell]
    ring

private theorem balancing_power :
    ∀ n : ℕ, ((⟨3, 2⟩ : QuadraticAlgebra ℤ 2 0) ^ n).im = 2 * balancing n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    let a : QuadraticAlgebra ℤ 2 0 := ⟨3, 2⟩
    have qa : a ^ 2 = 6 * a - 1 := by
      ext <;> norm_num [a, pow_two]
    change (a ^ (n + 2)).im = _
    rw [pow_add, qa, mul_sub, mul_one, mul_comm 6 a, ← mul_assoc, ← pow_succ]
    simp only [im_sub, im_mul, re_ofNat, im_ofNat, mul_zero, zero_mul, add_zero, zero_add]
    change (a ^ (n + 1)).im * 6 - (a ^ n).im = _
    rw [balancing_power (n+1), balancing_power n, balancing]
    ring

private theorem balancing_factor (n : ℕ) :
    balancing n = ((⟨1, 1⟩ : QuadraticAlgebra ℤ 2 0) ^ n).re * pell n := by
  let a : QuadraticAlgebra ℤ 2 0 := ⟨1, 1⟩
  have ha : a ^ 2 = (⟨3, 2⟩ : QuadraticAlgebra ℤ 2 0) := by
    ext <;> norm_num [a, pow_two]
  have h := balancing_power n
  rw [← ha, pow_right_comm, pow_two, im_mul, pell_power] at h
  change _ = (a ^ n).re * pell n
  linarith

private theorem pell_norm (n : ℕ) :
    (((⟨1, 1⟩ : QuadraticAlgebra ℤ 2 0) ^ n).re)^2 -
      2 * (pell n)^2 = (-1 : ℤ)^n := by
  let a : QuadraticAlgebra ℤ 2 0 := ⟨1, 1⟩
  have ha : a.norm = -1 := by norm_num [norm_def, a]
  have h := map_pow (norm (R := ℤ) (a := 2) (b := 0)) a n
  rw [ha, norm_def] at h
  change _ - 2 * (pell n)^2 = _
  rw [← pell_power]
  linear_combination h

end A238736
