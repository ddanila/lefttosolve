import PrimeBalance

namespace A398490

/-- At a simple odd prime root, divisibility of both conjugate evaluations
forces divisibility of both quadratic coordinates to the same precision. -/
theorem prime_pow_dvd_coordinates {p a b r : ℤ} {n : ℕ}
    (hp : Prime p) (hsimple : ¬ p ∣ 2 * r)
    (hplus : p^n ∣ a + r*b) (hminus : p^n ∣ a - r*b) :
    p^n ∣ a ∧ p^n ∣ b := by
  have htwo : ¬ p ∣ 2 := fun h => hsimple (dvd_mul_of_dvd_left h r)
  constructor
  · apply hp.pow_dvd_of_dvd_mul_left n htwo
    rw [show 2*a = (a+r*b)+(a-r*b) by ring]
    exact dvd_add hplus hminus
  · apply hp.pow_dvd_of_dvd_mul_left n hsimple
    rw [show (2*r)*b = (a+r*b)-(a-r*b) by ring]
    exact dvd_sub hplus hminus

/-- The two conjugate evaluations carry products of the quadratic numerators
to products modulo any power to which the root has been lifted. -/
private theorem product_evaluation_dvd {ι : Type*} {p n : ℕ} {d r : ℤ}
    (s : Finset ι) (a b : ι → ℤ) (hroot : (p : ℤ)^n ∣ r^2+d)
    (hprod : (p : ℤ)^n ∣ ∏ j ∈ s, (a j + r*b j)) :
    let u := ∏ j ∈ s, (⟨a j, b j⟩ : Zsqrtd (-d))
    (p : ℤ)^n ∣ u.re + r*u.im := by
  let R := ZMod (p^n)
  have hzero (x : ℤ) : (x : R) = 0 ↔ (p : ℤ)^n ∣ x := by
    rw [← Int.cast_zero, ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp only [zero_sub, dvd_neg, Int.natCast_pow]
  have hsq : (r : R) * (r : R) = ((-d : ℤ) : R) := by
    have h := (hzero _).2 hroot
    push_cast at h ⊢
    linear_combination h
  let eval : Zsqrtd (-d) →+* R := Zsqrtd.lift ⟨r, hsq⟩
  have heval (u : Zsqrtd (-d)) : eval u = ((u.re + r*u.im : ℤ) : R) := by
    change (u.re : R) + (u.im : R)*(r : R) = _
    dsimp [R]
    simp only [Int.cast_add, Int.cast_mul]
    ring
  apply (hzero _).mp
  rw [← heval, map_prod]
  simp_rw [heval]
  rw [← Int.cast_prod]
  exact (hzero _).mpr hprod

/-- An exponent sum on each orientation gives a common prime-power divisor
of the product's two integer coordinates. -/
theorem prime_pow_dvd_product_coordinates {ι : Type*} {p n : ℕ} {d r : ℤ}
    (s : Finset ι) (a b : ι → ℤ) (vPlus vMinus : ι → ℕ)
    (hp : Prime (p : ℤ)) (hsimple : ¬ (p : ℤ) ∣ 2*r)
    (hroot : (p : ℤ)^n ∣ r^2+d)
    (hPlus : ∀ j ∈ s, (p : ℤ)^(vPlus j) ∣ a j + r*b j)
    (hMinus : ∀ j ∈ s, (p : ℤ)^(vMinus j) ∣ a j - r*b j)
    (hnPlus : n ≤ ∑ j ∈ s, vPlus j) (hnMinus : n ≤ ∑ j ∈ s, vMinus j) :
    let u := ∏ j ∈ s, (⟨a j, b j⟩ : Zsqrtd (-d))
    (p : ℤ)^n ∣ u.re ∧ (p : ℤ)^n ∣ u.im := by
  intro u
  have combined (v : ι → ℕ) (f : ι → ℤ)
      (hv : ∀ j ∈ s, (p : ℤ)^(v j) ∣ f j) (hn : n ≤ ∑ j ∈ s, v j) :
      (p : ℤ)^n ∣ ∏ j ∈ s, f j := by
    apply (pow_dvd_pow _ hn).trans
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ hv
  have hplus : (p : ℤ)^n ∣ u.re + r*u.im :=
    product_evaluation_dvd s a b hroot (combined vPlus _ hPlus hnPlus)
  have hroot' : (p : ℤ)^n ∣ (-r)^2+d := by simpa only [neg_sq] using hroot
  have hminus : (p : ℤ)^n ∣ u.re + (-r)*u.im :=
    product_evaluation_dvd s a b hroot'
      (combined vMinus _ (by simpa only [neg_mul, ← sub_eq_add_neg] using hMinus) hnMinus)
  exact prime_pow_dvd_coordinates hp hsimple hplus
    (by simpa only [neg_mul, ← sub_eq_add_neg] using hminus)

/-- The denominator exponent minus the magnitude of the net signed charge
is a cancellable prime exponent in the product numerator. -/
theorem cancel_product_prime {ι : Type*} {p n : ℕ} {d r : ℤ}
    (s : Finset ι) (a b M : ι → ℤ)
    (hp : p.Prime) (hsimple : ¬ (p : ℤ) ∣ 2*r)
    (hM : ∀ j ∈ s, M j ≠ 0)
    (hnorm : ∀ j ∈ s, (a j)^2 + d*(b j)^2 = (M j)^2)
    (hroot : (p : ℤ)^n ∣ r^2+d)
    (hlift : ∀ j ∈ s, (p : ℤ)^(2 * padicValInt p (M j) + 1) ∣ r^2+d)
    (hcancel : (n : ℤ) +
      |∑ j ∈ s, ((padicValInt p (a j + r*b j) : ℤ) - padicValInt p (M j))| ≤
        ∑ j ∈ s, (padicValInt p (M j) : ℤ)) :
    let u := ∏ j ∈ s, (⟨a j, b j⟩ : Zsqrtd (-d))
    (p : ℤ)^n ∣ u.re ∧ (p : ℤ)^n ∣ u.im := by
  let vPlus j := padicValInt p (a j + r*b j)
  let vMinus j := padicValInt p (a j - r*b j)
  let e j := padicValInt p (M j)
  have hsum : (∑ j ∈ s, vPlus j) + (∑ j ∈ s, vMinus j) = 2 * ∑ j ∈ s, e j := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj =>
      (chord_evaluation_valuation hp (hM j hj) (hnorm j hj) (hlift j hj)).2.2
  have hcharge : (n : ℤ) + |((∑ j ∈ s, vPlus j : ℕ) : ℤ) - (∑ j ∈ s, e j : ℕ)| ≤
      (∑ j ∈ s, e j : ℕ) := by
    push_cast
    rw [← Finset.sum_sub_distrib]
    exact hcancel
  have hbounds := abs_le.mp (le_sub_iff_add_le'.mpr hcharge)
  apply prime_pow_dvd_product_coordinates s a b vPlus vMinus (Nat.prime_iff_prime_int.mp hp) hsimple hroot
    (fun j _ => padicValInt_dvd _) (fun j _ => padicValInt_dvd _)
  · omega
  · omega

end A398490
