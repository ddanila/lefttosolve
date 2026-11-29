import RotationNorm
import BlockBalance

namespace A398490

def orientedChordCharge (p : ℕ) (r : ℤ) (a b M : ℕ) (conjugate : Bool) : ℤ :=
  if conjugate then -valuationCharge p r a b M else valuationCharge p r a b M

private theorem charge_at_lift {p a b M : ℕ} {d r t : ℤ}
    (hp : p.Prime) (hM : M ≠ 0) (hcop : a.Coprime b)
    (hnorm : (a : ℤ)^2 + d*(b : ℤ)^2 = (M : ℤ)^2)
    (htr : (p : ℤ) ∣ t-r) (hsimple : ¬ (p : ℤ) ∣ 2*t)
    (hroot : (p : ℤ)^(2*padicValInt p (M : ℤ)+1) ∣ t^2+d)
    (conjugate : Bool) :
    (padicValInt p ((a : ℤ) + t*(if conjugate then -(b : ℤ) else (b : ℤ))) : ℤ) -
      padicValInt p (M : ℤ) = orientedChordCharge p r a b M conjugate := by
  have hdiff : (p : ℤ) ∣ (t-r)*(b : ℤ) := dvd_mul_of_dvd_left htr _
  have hsame : (p : ℤ) ∣ (a : ℤ)+t*b ↔ (p : ℤ) ∣ (a : ℤ)+r*b := by
    constructor
    · intro h
      rw [show (a : ℤ)+r*b = ((a : ℤ)+t*b)-(t-r)*b by ring]
      exact dvd_sub h hdiff
    · intro h
      rw [show (a : ℤ)+t*b = ((a : ℤ)+r*b)+(t-r)*b by ring]
      exact dvd_add h hdiff
  have hval : (padicValInt p ((a : ℤ)+t*b) : ℤ) - padicValInt p (M : ℤ) =
      valuationCharge p r a b M := by
    simpa only [valuationCharge, hsame] using
      signed_primitive_valuation hp hM hcop hnorm hsimple hroot
  cases conjugate
  · simpa [orientedChordCharge] using hval
  · simp only [orientedChordCharge, if_true, mul_neg, ← sub_eq_add_neg]
    rw [← hval]
    have hsum := (chord_evaluation_valuation hp (by exact_mod_cast hM) hnorm hroot).2.2
    omega

/-- Charges at a fixed root determine how much of a prime cancels and
whether a product with nonzero net charge has a nonzero imaginary coordinate. -/
theorem product_reduction_at_root {ι : Type*} {p d : ℕ} {r : ℤ}
    (s : Finset ι) (a b M : ι → ℕ) (conjugate : ι → Bool)
    (hp : p.Prime) (hroot : (p : ℤ) ∣ r^2+d) (hsimple : ¬ (p : ℤ) ∣ 2*r)
    (hM : ∀ j ∈ s, M j ≠ 0) (hcop : ∀ j ∈ s, (a j).Coprime (b j))
    (hnorm : ∀ j ∈ s, (a j)^2+d*(b j)^2=(M j)^2) :
    let u := ∏ j ∈ s, (⟨a j, if conjugate j then -(b j : ℤ) else (b j : ℤ)⟩ :
      Zsqrtd (-(d : ℤ)))
    let D := ∑ j ∈ s, padicValInt p (M j : ℤ)
    let C := ∑ j ∈ s, orientedChordCharge p r (a j) (b j) (M j) (conjugate j)
    (∀ n : ℕ, (n : ℤ) + |C| ≤ D → (p : ℤ)^n ∣ u.re ∧ (p : ℤ)^n ∣ u.im) ∧
      (C ≠ 0 → u.im ≠ 0) := by
  intro u D C
  let : Fact p.Prime := ⟨hp⟩
  let A : ι → ℤ := fun j => a j
  let B : ι → ℤ := fun j => if conjugate j then -(b j : ℤ) else (b j : ℤ)
  let N : ι → ℤ := fun j => M j
  obtain ⟨t, htr, hlarge⟩ := quadratic_root_mod_pow hp hroot hsimple (2*D)
  have hsimple' : ¬ (p : ℤ) ∣ 2*t := by
    intro h
    apply hsimple
    rw [show 2*r = 2*t - 2*(t-r) by ring]
    exact dvd_sub h (dvd_mul_of_dvd_right htr _)
  have hlift j (hj : j ∈ s) : (p : ℤ)^(2*padicValInt p (N j)+1) ∣ t^2+d := by
    have hle : padicValInt p (N j) ≤ D :=
      Finset.single_le_sum (fun l _ => Nat.zero_le (padicValInt p (N l))) hj
    exact (pow_dvd_pow _ (by omega)).trans hlarge
  have hn j (hj : j ∈ s) : (A j)^2 + (d : ℤ)*(B j)^2 = (N j)^2 := by
    have h : (a j : ℤ)^2 + (d : ℤ)*(b j : ℤ)^2 = (M j : ℤ)^2 := by exact_mod_cast hnorm j hj
    cases hc : conjugate j <;> simpa [A, B, N, hc] using h
  have hN j (hj : j ∈ s) : N j ≠ 0 := by
    dsimp [N]
    exact_mod_cast hM j hj
  let vp : ι → ℕ := fun j => padicValInt p (A j+t*B j)
  let vm : ι → ℕ := fun j => padicValInt p (A j-t*B j)
  have hC : (∑ j ∈ s, (vp j : ℤ)) - (D : ℤ) = C := by
    change (∑ j ∈ s, (vp j : ℤ)) - (↑(∑ j ∈ s, padicValInt p (N j)) : ℤ) = _
    push_cast
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j hj =>
      charge_at_lift hp (hM j hj) (hcop j hj) (by exact_mod_cast hnorm j hj)
        htr hsimple' (hlift j hj) (conjugate j))
  have hsum : (∑ j ∈ s, vp j) + (∑ j ∈ s, vm j) = 2*D := by
    change _ = 2*∑ j ∈ s, padicValInt p (N j)
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j hj =>
      (chord_evaluation_valuation hp (hN j hj) (hn j hj) (hlift j hj)).2.2)
  constructor
  · intro n h
    apply cancel_product_prime s A B N hp hsimple' hN hn
      ((pow_dvd_pow _ (by have := abs_nonneg C; omega)).trans hlarge) hlift
    change (n : ℤ) + |∑ j ∈ s, ((vp j : ℤ) - padicValInt p (N j))| ≤
      ∑ j ∈ s, (padicValInt p (N j) : ℤ)
    have hD : (∑ j ∈ s, (padicValInt p (N j) : ℤ)) = (D : ℤ) := by
      dsimp [D, N]
      push_cast
      rfl
    rw [Finset.sum_sub_distrib, hD, hC]
    exact h
  · intro h
    have hval : padicValInt p (∏ j ∈ s, N j) = D := valuation_product s N hN
    have hden : (∏ j ∈ s, N j) ≠ 0 := Finset.prod_ne_zero_iff.mpr hN
    have hprecision : D + 1 ≤ 2*D+1 := by omega
    have hl : (p : ℤ)^(D+1) ∣ t^2+d := (pow_dvd_pow _ hprecision).trans hlarge
    have hln : (p : ℤ)^(D+1) ∣ (-t)^2+d := by simpa only [neg_sq] using hl
    have hC' : ((∑ j ∈ s, vp j : ℕ) : ℤ) - (D : ℤ) = C := by exact_mod_cast hC
    have hexcess (f : ι → ℤ) (hf : D+1 ≤ ∑ j ∈ s, padicValInt p (f j)) :
        (p : ℤ)^(D+1) ∣ ∏ j ∈ s, f j := by
      apply (pow_dvd_pow _ hf).trans
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun j _ => padicValInt_dvd (f j))
    rcases lt_or_gt_of_ne h with hneg | hpos
    · apply product_nonreal_of_excess_valuation s A B hp hden (by rw [hval]; exact hln)
        (by rw [hval]; simpa only [neg_mul, ← sub_eq_add_neg] using
          hexcess (fun j => A j-t*B j) (by change D+1 ≤ ∑ j ∈ s, vm j; omega))
        (rotation_product_norm s A B N hn)
    · have hsum' : D+1 ≤ ∑ j ∈ s, vp j := by omega
      exact product_nonreal_of_excess_valuation s A B hp hden (by rw [hval]; exact hl)
        (by rw [hval]; exact hexcess (fun j => A j+t*B j) hsum')
        (rotation_product_norm s A B N hn)

end A398490
