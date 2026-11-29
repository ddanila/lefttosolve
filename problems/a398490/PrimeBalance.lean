import OMAStatements.S_oeis_a398490

namespace A398490

/-- Lift a simple root of x²+d by one p-adic digit. -/
theorem lift_quadratic_root {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) {d r : ℤ}
    (hroot : (p : ℤ)^n ∣ r^2+d) (hsimple : ¬ (p : ℤ) ∣ 2*r) :
    ∃ s : ℤ, (p : ℤ)^n ∣ s-r ∧ (p : ℤ)^(n+1) ∣ s^2+d := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq⟩ := hroot
  have hunit : (2 : ZMod p) * (r : ZMod p) ≠ 0 := by
    intro h
    apply hsimple
    have hcast : ((2*r : ℤ) : ZMod p) = (0 : ℤ) := by push_cast; exact h
    have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).1 hcast
    simpa [dvd_neg] using hdiv
  obtain ⟨t, ht⟩ := ZMod.intCast_surjective (-(q : ZMod p) / ((2 : ZMod p)*(r : ZMod p)))
  have hz : ((q+2*r*t : ℤ) : ZMod p) = (0 : ℤ) := by
    push_cast
    rw [ht, ← mul_div_assoc, mul_div_cancel_left₀ _ hunit, add_neg_cancel]
  have hlinear : (p : ℤ) ∣ q+2*r*t := by
    have hv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).1 hz
    simpa only [Int.cast_zero, zero_sub, dvd_neg] using hv
  refine ⟨r + (p : ℤ)^n*t, ?_, ?_⟩
  · exact ⟨t, by ring⟩
  · have htail : (p : ℤ) ∣ (p : ℤ)^n*t^2 :=
      dvd_trans (dvd_pow (dvd_refl (p : ℤ)) hn) (dvd_mul_right _ _)
    obtain ⟨c, hc⟩ := dvd_add hlinear htail
    use c
    calc
      _ = (r^2+d) + (p : ℤ)^n*(2*r*t + (p : ℤ)^n*t^2) := by ring
      _ = (p : ℤ)^n*(q+2*r*t+(p : ℤ)^n*t^2) := by rw [hq]; ring
      _ = _ := by rw [hc, pow_succ]; ring

/-- The root can be lifted to arbitrarily high powers with its original
orientation modulo p. -/
theorem quadratic_root_mod_pow {p : ℕ} (hp : p.Prime) {d r : ℤ}
    (hroot : (p : ℤ) ∣ r^2+d) (hsimple : ¬ (p : ℤ) ∣ 2*r) (n : ℕ) :
    ∃ s : ℤ, (p : ℤ) ∣ s-r ∧ (p : ℤ)^(n+1) ∣ s^2+d := by
  induction n with
  | zero =>
    exact ⟨r, by simp, by simpa using hroot⟩
  | succ n ih =>
    obtain ⟨s, hsr, hs⟩ := ih
    have hsimple' : ¬ (p : ℤ) ∣ 2*s := by
      intro h
      apply hsimple
      have ht := dvd_mul_of_dvd_right hsr (2 : ℤ)
      have he : 2*r = 2*s - 2*(s-r) := by ring
      rw [he]
      exact dvd_sub h ht
    obtain ⟨t, hts, ht⟩ := lift_quadratic_root hp (by omega) hs hsimple'
    refine ⟨t, ?_, ht⟩
    have hv := dvd_trans (dvd_pow (dvd_refl (p : ℤ)) (by omega : n+1 ≠ 0)) hts
    have he : t-r = (t-s)+(s-r) := by ring
    rw [he]
    exact dvd_add hv hsr

/-- Congruence beyond the valuation determines the valuation exactly. -/
theorem valuation_of_high_congruence {p n : ℕ} (hp : p.Prime) {x y : ℤ}
    (hy : y ≠ 0) (hlarge : padicValInt p y < n)
    (hcong : (p : ℤ)^n ∣ x-y) :
    x ≠ 0 ∧ padicValInt p x = padicValInt p y := by
  let _ : Fact p.Prime := ⟨hp⟩
  let k := padicValInt p y
  have hkn : k+1 ≤ n := hlarge
  have hcong' : (p : ℤ)^(k+1) ∣ x-y := dvd_trans (pow_dvd_pow _ hkn) hcong
  have hcong₀ : (p : ℤ)^k ∣ x-y :=
    dvd_trans (pow_dvd_pow _ (Nat.le_succ k)) hcong'
  have hyd : (p : ℤ)^k ∣ y := padicValInt_dvd _
  have hyn : ¬ (p : ℤ)^(k+1) ∣ y := by
    intro hd
    rcases (padicValInt_dvd_iff _ _).1 hd with hz | hv
    · exact hy hz
    · change k+1 ≤ k at hv
      omega
  have hxd : (p : ℤ)^k ∣ x := by
    rw [show x = (x-y)+y by ring]
    exact dvd_add hcong₀ hyd
  have hxn : ¬ (p : ℤ)^(k+1) ∣ x := by
    intro hd
    apply hyn
    rw [show y = x-(x-y) by ring]
    exact dvd_sub hd hcong'
  have hx : x ≠ 0 := fun h => hxn (h ▸ dvd_zero _)
  have hle := ((padicValInt_dvd_iff _ _).1 hxd).resolve_left hx
  have hlt : padicValInt p x < k+1 := by
    by_contra! h
    exact hxn ((padicValInt_dvd_iff _ _).2 (Or.inr h))
  exact ⟨hx, Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hle⟩

/-- At sufficiently high precision, the two evaluations of a primitive
chord numerator have total valuation twice that of its denominator. -/
theorem chord_evaluation_valuation {p : ℕ} (hp : p.Prime) {a b d M r : ℤ}
    (hM : M ≠ 0) (hnorm : a^2+d*b^2=M^2)
    (hroot : (p : ℤ)^(2*padicValInt p M+1) ∣ r^2+d) :
    a+r*b ≠ 0 ∧ a-r*b ≠ 0 ∧
      padicValInt p (a+r*b) + padicValInt p (a-r*b) = 2*padicValInt p M := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hval : padicValInt p (M^2) = 2*padicValInt p M := by
    rw [pow_two, padicValInt.mul hM hM, two_mul]
  have hcong : (p : ℤ)^(2*padicValInt p M+1) ∣ (a+r*b)*(a-r*b)-M^2 := by
    have he : (a+r*b)*(a-r*b)-M^2 = -(b^2*(r^2+d)) := by
      linear_combination hnorm
    rw [he, dvd_neg]
    exact dvd_mul_of_dvd_right hroot _
  obtain ⟨hne, hv⟩ := valuation_of_high_congruence hp (pow_ne_zero 2 hM)
    (by rw [hval]; omega) hcong
  have hn := mul_ne_zero_iff.mp hne
  exact ⟨hn.1, hn.2, by rw [← padicValInt.mul hn.1 hn.2, hv, hval]⟩

/-- For a primitive chord, exactly the oriented numerator can contain the
prime power. Its valuation minus the denominator valuation is the charge. -/
theorem signed_primitive_valuation {p a b M : ℕ} (hp : p.Prime) (hM : M ≠ 0)
    (hab : a.Coprime b) {d r : ℤ}
    (hnorm : (a : ℤ)^2+d*(b : ℤ)^2=(M : ℤ)^2)
    (hsimple : ¬ (p : ℤ) ∣ 2*r)
    (hroot : (p : ℤ)^(2*padicValInt p M+1) ∣ r^2+d) :
    (padicValInt p ((a : ℤ)+r*b) : ℤ) - padicValInt p M =
      if (p : ℤ) ∣ (a : ℤ)+r*b then (padicValInt p M : ℤ)
      else -(padicValInt p M : ℤ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hsum := (chord_evaluation_valuation hp (by exact_mod_cast hM) hnorm hroot).2.2
  have hnot : ¬ ((p : ℤ) ∣ (a : ℤ)+r*b) ∨ ¬ ((p : ℤ) ∣ (a : ℤ)-r*b) := by
    by_contra! h
    obtain ⟨hp₁, hp₂⟩ := h
    have hZ₁ : (a : ZMod p) + (r : ZMod p)*(b : ZMod p) = 0 := by
      have hZ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((a : ℤ)+r*b) 0 p).2
        (by simpa only [zero_sub, dvd_neg] using hp₁)
      push_cast at hZ
      exact hZ
    have hZ₂ : (a : ZMod p) - (r : ZMod p)*(b : ZMod p) = 0 := by
      have hZ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((a : ℤ)-r*b) 0 p).2
        (by simpa only [zero_sub, dvd_neg] using hp₂)
      push_cast at hZ
      exact hZ
    have hZmul : (2 : ZMod p)*(r : ZMod p)*(b : ZMod p) = 0 := by
      linear_combination hZ₁ - hZ₂
    have hZne : (2 : ZMod p)*(r : ZMod p) ≠ 0 := by
      intro hz
      apply hsimple
      have hc : ((2*r : ℤ) : ZMod p) = (0 : ℤ) := by push_cast; exact hz
      have hv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).1 hc
      simpa only [zero_sub, dvd_neg] using hv
    have hbz := (mul_eq_zero.mp hZmul).resolve_left hZne
    have haz : (a : ZMod p) = 0 := by simpa [hbz] using hZ₁
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hab
      ((ZMod.natCast_eq_zero_iff _ _).1 haz) ((ZMod.natCast_eq_zero_iff _ _).1 hbz))
  split
  · rename_i hplus
    rw [padicValInt.eq_zero_of_not_dvd (hnot.resolve_left (not_not_intro hplus)), add_zero] at hsum
    omega
  · rename_i hplus
    rw [padicValInt.eq_zero_of_not_dvd hplus]
    simp

private theorem valuation_product {p : ℕ} [Fact p.Prime] {ι : Type*}
    (set : Finset ι) (f : ι → ℤ) (hf : ∀ i ∈ set, f i ≠ 0) :
    padicValInt p (∏ i ∈ set, f i) = ∑ i ∈ set, padicValInt p (f i) := by
  classical
  induction set using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self _ _)
    have hfs : ∀ j ∈ s, f j ≠ 0 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      padicValInt.mul hfi (Finset.prod_ne_zero_iff.mpr hfs), ih hfs]

/-- A squared phase identity modulo a sufficiently high prime power forces
the sum of the numerator valuations to equal that of the denominators. -/
theorem sum_valuations_of_squared_product {p k N : ℕ} (hp : p.Prime)
    (num den : Fin k → ℤ) (hnum : ∀ i, num i ≠ 0) (hden : ∀ i, den i ≠ 0)
    {sign : ℤ} (hsign : sign = 1 ∨ sign = -1)
    (hN : 2 * (∑ i, padicValInt p (den i)) < N)
    (hcong : (p : ℤ)^N ∣ (∏ i, num i)^2 - sign * (∏ i, den i)^2) :
    (∑ i, padicValInt p (num i)) = ∑ i, padicValInt p (den i) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpnum : (∏ i, num i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hnum i)
  have hpden : (∏ i, den i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hden i)
  have hsign0 : sign ≠ 0 := by rcases hsign with rfl | rfl <;> decide
  have hsignval : padicValInt p sign = 0 := by
    rcases hsign with rfl | rfl <;> simp [padicValInt]
  have hy : sign * (∏ i, den i)^2 ≠ 0 := mul_ne_zero hsign0 (pow_ne_zero 2 hpden)
  have hyval : padicValInt p (sign * (∏ i, den i)^2) =
      2 * ∑ i, padicValInt p (den i) := by
    rw [padicValInt.mul hsign0 (pow_ne_zero 2 hpden), hsignval, zero_add, pow_two,
      padicValInt.mul hpden hpden, valuation_product Finset.univ den (fun i _ => hden i), two_mul]
  have hsame := (valuation_of_high_congruence hp hy (by rw [hyval]; exact hN) hcong).2
  rw [hyval, pow_two, padicValInt.mul hpnum hpnum,
    valuation_product Finset.univ num (fun i _ => hnum i)] at hsame
  omega

end A398490
