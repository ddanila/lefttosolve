import QuadraticDenominators

namespace A398490

private theorem half_coordinates_mul {d : ℤ} (hd : 4 ∣ d+1)
    (u v : Zsqrtd (-d)) (m n : ℕ)
    (hu : (2 : ℤ)^m ∣ u.re - u.im ∧ (2 : ℤ)^m ∣ 2*u.im)
    (hv : (2 : ℤ)^n ∣ v.re - v.im ∧ (2 : ℤ)^n ∣ 2*v.im) :
    (2 : ℤ)^(m+n) ∣ (u*v).re - (u*v).im ∧ (2 : ℤ)^(m+n) ∣ 2*(u*v).im := by
  obtain ⟨c, hc⟩ := hd
  rw [pow_add]
  constructor
  · have he : (u*v).re - (u*v).im =
        (u.re-u.im)*(v.re-v.im) - c*((2*u.im)*(2*v.im)) := by
      change u.re*v.re + (-d)*u.im*v.im - (u.re*v.im + u.im*v.re) = _
      linear_combination -(u.im*v.im) * hc
    rw [he]
    exact dvd_sub (mul_dvd_mul hu.1 hv.1) (dvd_mul_of_dvd_right (mul_dvd_mul hu.2 hv.2) c)
  · have he : 2*(u*v).im =
        (u.re-u.im)*(2*v.im) + (2*u.im)*(v.re-v.im) + (2*u.im)*(2*v.im) := by
      change 2*(u.re*v.im + u.im*v.re) = _
      ring
    rw [he]
    exact dvd_add (dvd_add (mul_dvd_mul hu.1 hv.2) (mul_dvd_mul hu.2 hv.1))
      (mul_dvd_mul hu.2 hv.2)

/-- In a squarefree class congruent to three modulo four, a product of
primitive rotations with at most one factor two per denominator still has
at most one factor two in its reduced quadratic coordinates. -/
theorem two_pow_dvd_product_coordinates {ι : Type*} {d : ℤ}
    (hd : 4 ∣ d+1) (s : Finset ι) (u : ι → Zsqrtd (-d)) (e : ι → ℕ)
    (he : ∀ j ∈ s, e j ≤ 1) (hpar : ∀ j ∈ s, e j = 1 → 2 ∣ (u j).re - (u j).im) :
    (2 : ℤ)^(∑ j ∈ s, e j) ∣ 2*(∏ j ∈ s, u j).re ∧
      (2 : ℤ)^(∑ j ∈ s, e j) ∣ 2*(∏ j ∈ s, u j).im := by
  have h : (2 : ℤ)^(∑ j ∈ s, e j) ∣ (∏ j ∈ s, u j).re - (∏ j ∈ s, u j).im ∧
      (2 : ℤ)^(∑ j ∈ s, e j) ∣ 2*(∏ j ∈ s, u j).im := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj]
      apply half_coordinates_mul hd
      · have hj' := Finset.mem_insert_self j s
        obtain h | h : e j = 0 ∨ e j = 1 := by have := he j hj'; omega
        · simp [h]
        · simp only [h, pow_one]
          exact ⟨hpar j hj' h, dvd_mul_right _ _⟩
      · exact ih (fun l hl => he l (Finset.mem_insert_of_mem hl))
          (fun l hl => hpar l (Finset.mem_insert_of_mem hl))
  refine ⟨?_, h.2⟩
  rw [show 2*(∏ j ∈ s, u j).re = 2*((∏ j ∈ s, u j).re - (∏ j ∈ s, u j).im) +
    2*(∏ j ∈ s, u j).im by ring]
  exact dvd_add (dvd_mul_of_dvd_right h.1 _) h.2

/-- A primitive chord with even denominator has odd coordinates and lies
in a squarefree class that is three modulo four. -/
theorem even_primitive_chord_parity {a b d M : ℕ} (hd : Squarefree d)
    (hcop : a.Coprime b) (heven : 2 ∣ M)
    (hnorm : a^2 + d*b^2 = M^2) : a % 2 = 1 ∧ b % 2 = 1 ∧ d % 4 = 3 := by
  have hb : b % 2 = 1 := by
    by_contra! h
    have hb2 : 2 ∣ b := Nat.dvd_of_mod_eq_zero (by omega)
    have hdiv : 2 ∣ a^2 := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right
      (dvd_pow hb2 (by decide : 2 ≠ 0)) d)).mpr (hnorm ▸ dvd_pow heven (by decide))
    exact Nat.prime_two.ne_one (Nat.eq_one_of_dvd_coprimes hcop
      (Nat.prime_two.dvd_of_dvd_pow hdiv) hb2)
  have hM : M^2 % 4 = 0 := by
    obtain ⟨c, hc⟩ := heven
    apply Nat.mod_eq_zero_of_dvd
    exact ⟨c^2, by rw [hc, mul_pow]; rfl⟩
  have hmod : ((a % 4)^2 + (d % 4)*(b % 4)^2) % 4 = 0 := by
    have h := congrArg (fun x : ℕ => x % 4) hnorm
    simp only [hM, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod] at h ⊢
    exact h
  have hd0 : d % 4 ≠ 0 := fun h =>
    (Nat.squarefree_iff_prime_squarefree.mp hd 2 Nat.prime_two)
      (Nat.dvd_of_mod_eq_zero h)
  have hab : a % 2 = 1 ∧ d % 4 = 3 := by
    have hfinite : ∀ A B D : Fin 4, B.val % 2 = 1 → D.val ≠ 0 →
        (A.val^2 + D.val*B.val^2) % 4 = 0 → A.val % 2 = 1 ∧ D.val = 3 := by decide
    have ha2 : a % 2 = (a % 4) % 2 := by omega
    have hb2 : b % 2 = (b % 4) % 2 := by omega
    rw [ha2]
    exact hfinite ⟨a%4, Nat.mod_lt _ (by decide)⟩ ⟨b%4, Nat.mod_lt _ (by decide)⟩
      ⟨d%4, Nat.mod_lt _ (by decide)⟩ (hb2 ▸ hb) hd0 hmod
  exact ⟨hab.1, hb, hab.2⟩

/-- The power of two in the product denominator divides both doubled
numerator coordinates, including when some factors are conjugated. -/
theorem cancel_product_two {ι : Type*} {d : ℕ} (hd : Squarefree d)
    (s : Finset ι) (a b M e : ι → ℕ) (conjugate : ι → Bool)
    (he : ∀ j ∈ s, e j ≤ 1) (heven : ∀ j ∈ s, e j = 1 → 2 ∣ M j)
    (hcop : ∀ j ∈ s, (a j).Coprime (b j))
    (hnorm : ∀ j ∈ s, (a j)^2 + d*(b j)^2 = (M j)^2) :
    let u := ∏ j ∈ s, (⟨a j, if conjugate j then -(b j : ℤ) else (b j : ℤ)⟩ :
      Zsqrtd (-(d : ℤ)))
    (2 : ℤ)^(∑ j ∈ s, e j) ∣ 2*u.re ∧
      (2 : ℤ)^(∑ j ∈ s, e j) ∣ 2*u.im := by
  classical
  by_cases h : ∃ j ∈ s, e j = 1
  · have parity j hj hj' :=
      even_primitive_chord_parity hd (hcop j hj) (heven j hj hj') (hnorm j hj)
    obtain ⟨j, hj, hj'⟩ := h
    have hd4 : (4 : ℤ) ∣ (d : ℤ) + 1 := by
      have hd' := (parity j hj hj').2.2
      omega
    apply two_pow_dvd_product_coordinates hd4 _ _ _ he
    intro l hl hl'
    obtain ⟨ha, hb, _⟩ := parity l hl hl'
    change (2 : ℤ) ∣ (a l : ℤ) - (if conjugate l then -(b l : ℤ) else (b l : ℤ))
    split <;> omega
  · have he0 : ∀ j ∈ s, e j = 0 := by
      intro j hj
      have hle := he j hj
      have hn : e j ≠ 1 := fun h' => h ⟨j, hj, h'⟩
      omega
    rw [Finset.sum_eq_zero he0]
    simp

end A398490
