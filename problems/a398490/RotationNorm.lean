import TwoDenominators

namespace A398490

open Function

/-- Multiplying quadratic numerators multiplies their squared norms. -/
theorem rotation_product_norm {ι : Type*} {d : ℤ}
    (s : Finset ι) (a b M : ι → ℤ)
    (hnorm : ∀ j ∈ s, (a j)^2 + d*(b j)^2 = (M j)^2) :
    let u := ∏ j ∈ s, (⟨a j,b j⟩ : Zsqrtd (-d))
    u.re^2 + d*u.im^2 = (∏ j ∈ s, M j)^2 := by
  intro u
  have hn (j : ι) (hj : j ∈ s) : (⟨a j,b j⟩ : Zsqrtd (-d)).norm = (M j)^2 := by
    simpa only [Zsqrtd.norm_def, pow_two, neg_mul, sub_neg_eq_add, mul_assoc] using hnorm j hj
  have h := map_prod (Zsqrtd.normMonoidHom (d := -d))
    (fun j => (⟨a j,b j⟩ : Zsqrtd (-d))) s
  change u.norm = ∏ j ∈ s, (⟨a j,b j⟩ : Zsqrtd (-d)).norm at h
  rw [Finset.prod_congr rfl hn, Finset.prod_pow] at h
  simpa only [Zsqrtd.norm_def, pow_two, neg_mul, sub_neg_eq_add, mul_assoc] using h

/-- Cancelling a common factor from the doubled coordinates gives
integer coordinates with the corresponding reduced norm. -/
private theorem norm_of_cancellation {d M : ℕ} {D : ℤ} (hD : D ≠ 0)
    (u : Zsqrtd (-(d : ℤ))) (hnorm : u.re^2 + (d : ℤ)*u.im^2 = (D * (M : ℤ))^2)
    (hre : D ∣ 2*u.re) (him : D ∣ 2*u.im) :
    ∃ a b : ℤ, 2*u.re = D*a ∧ 2*u.im = D*b ∧ a^2 + (d : ℤ)*b^2 = (2*(M : ℤ))^2 := by
  obtain ⟨a, ha⟩ := hre
  obtain ⟨b, hb⟩ := him
  have hscaled : D^2 * (a^2+(d : ℤ)*b^2) = D^2 * (2*(M : ℤ))^2 := by
    linear_combination -ha * (2*u.re + D*a) - (d : ℤ)*hb*(2*u.im + D*b) + 4*hnorm
  exact ⟨a, b, ha, hb, mul_left_cancel₀ (pow_ne_zero 2 hD) hscaled⟩

def cancellationPrime : Fin 4 → ℤ := ![2, 5, 17, 181]

private theorem cancellationPrime_coprime : Pairwise (IsCoprime on cancellationPrime) := by
  intro i j hij
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide

/-- The four prime cancellations combine into a single integer norm equation. -/
theorem norm_of_prime_cancellations {d M : ℕ} {den : ℤ} (e : Fin 4 → ℕ)
    (u : Zsqrtd (-(d : ℤ))) (hnorm : u.re^2 + (d : ℤ)*u.im^2 = den^2)
    (hden : den = (∏ i, cancellationPrime i ^ e i) * (M : ℤ))
    (hre : ∀ i, cancellationPrime i ^ e i ∣ 2*u.re)
    (him : ∀ i, cancellationPrime i ^ e i ∣ 2*u.im) :
    let D := ∏ i, cancellationPrime i ^ e i
    ∃ a b : ℤ, 2*u.re = D*a ∧ 2*u.im = D*b ∧ a^2 + (d : ℤ)*b^2 = (2*(M : ℤ))^2 := by
  have hcop : Pairwise (IsCoprime on (fun i => cancellationPrime i ^ e i)) :=
    fun _ _ hij => ((cancellationPrime_coprime hij).pow_left).pow_right
  have hnz : (∏ i, cancellationPrime i ^ e i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (by fin_cases i <;> decide))
  rw [hden] at hnorm
  exact norm_of_cancellation hnz u hnorm (Fintype.prod_dvd_of_coprime hcop hre)
    (Fintype.prod_dvd_of_coprime hcop him)

end A398490
