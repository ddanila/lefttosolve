import Mathlib

open scoped BigOperators

namespace A362729Audit

open Polynomial

private theorem contributing_degree {p i : ℕ} (hp : 7 ≤ p) (hi : i < 2 * p - 1) :
    p - 1 ∣ i + (p - 3) ↔ i = 2 ∨ i = p + 1 := by
  constructor
  · rintro ⟨k, hk⟩
    have hklo : 1 ≤ k := by
      by_contra! h
      obtain rfl : k = 0 := by omega
      simp at hk
      omega
    have hkhi : k ≤ 2 := by
      by_contra! h
      have hh := Nat.mul_le_mul_left (p - 1) (show 3 ≤ k by omega)
      have h3 : (p - 1) * 3 = 3 * p - 3 := by omega
      omega
    interval_cases k <;> simp only [Nat.mul_succ, Nat.mul_zero, zero_add] at hk <;> omega
  · rintro (rfl | rfl)
    · exact ⟨1, by omega⟩
    · exact ⟨2, by omega⟩

/-- Only two polynomial coefficients contribute to the weighted unit sum. -/
theorem weighted_sum_eq_coefficients {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (R : (ZMod p)[X]) (hR : R.natDegree ≤ 2 * p - 2) :
    (∑ x : (ZMod p)ˣ, (x : ZMod p) ^ (p - 3) * R.eval (x : ZMod p)) =
      -(R.coeff 2 + R.coeff (p + 1)) := by
  classical
  have hn : R.natDegree < 2 * p - 1 := by omega
  simp_rw [R.eval_eq_sum_range' hn, Finset.mul_sum]
  rw [Finset.sum_comm]
  have rewriteTerm (i : ℕ) :
      (∑ x : (ZMod p)ˣ, (x : ZMod p) ^ (p - 3) *
        (R.coeff i * (x : ZMod p) ^ i)) =
      R.coeff i * (if p - 1 ∣ i + (p - 3) then -1 else 0) := by
    calc
      _ = ∑ x : (ZMod p)ˣ, R.coeff i * (x : ZMod p) ^ (i + (p - 3)) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [pow_add]
        ring
      _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        simpa [ZMod.card] using (FiniteField.sum_pow_units (K := ZMod p) (i + (p - 3)))
  simp_rw [rewriteTerm]
  let term (i : ℕ) := R.coeff i * (if p - 1 ∣ i + (p - 3) then -1 else 0)
  change (∑ i ∈ Finset.range (2 * p - 1), term i) = _
  have sub : ({2, p + 1} : Finset ℕ) ⊆ Finset.range (2 * p - 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_subset sub]
  · have dif : (2 : ℕ) ≠ p + 1 := by omega
    have h2 := (contributing_degree hp (i := 2) (by omega)).2 (Or.inl rfl)
    have hp1 := (contributing_degree hp (i := p + 1) (by omega)).2 (Or.inr rfl)
    simp [term, dif, h2, hp1, add_comm]
  · intro i hi hnot
    have hne : ¬ (i = 2 ∨ i = p + 1) := by simpa using hnot
    simp [term, (contributing_degree hp (Finset.mem_range.mp hi)).not.mpr hne]

/-- After the quadratic coefficient cancels, just one coefficient remains. -/
theorem inverse_square_sum_eq_zero_iff {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (R : (ZMod p)[X]) (hR : R.natDegree ≤ 2 * p - 2) (h2 : R.coeff 2 = 0) :
    (∑ x : (ZMod p)ˣ, R.eval (x : ZMod p) / (x : ZMod p) ^ 2) = 0 ↔
      R.coeff (p + 1) = 0 := by
  have equate :
      (∑ x : (ZMod p)ˣ, R.eval (x : ZMod p) / (x : ZMod p) ^ 2) =
      ∑ x : (ZMod p)ˣ, (x : ZMod p) ^ (p - 3) * R.eval (x : ZMod p) := by
    apply Finset.sum_congr rfl
    intro x _
    have nonzero : (x : ZMod p) ≠ 0 := Units.ne_zero x
    have product : (x : ZMod p) ^ (p - 3) * (x : ZMod p) ^ 2 = 1 := by
      rw [← pow_add, show p - 3 + 2 = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one nonzero
    apply (div_eq_iff (pow_ne_zero 2 nonzero)).mpr
    rw [mul_right_comm, product, one_mul]
  rw [equate, weighted_sum_eq_coefficients hp R hR, h2, zero_add, neg_eq_zero]

/-- Bridge from the index range in H2 to the unit-sum calculation. -/
theorem convolution_eq_zero_iff {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (c : ℕ → ℕ) (R : (ZMod p)[X]) (hR : R.natDegree ≤ 2 * p - 2)
    (h2 : R.coeff 2 = 0)
    (hEval : ∀ s ∈ Finset.Ico 1 p,
      R.eval (s : ZMod p) = (↑(c (s - 1) * c (p - s - 1)) : ZMod p)) :
    (∑ s ∈ Finset.Ico 1 p, (↑(c (s - 1) * c (p - s - 1)) : ZMod p) *
      ((s : ZMod p) ^ 2)⁻¹) = 0 ↔ R.coeff (p + 1) = 0 := by
  have indexed :
      (∑ x : (ZMod p)ˣ, R.eval (x : ZMod p) / (x : ZMod p) ^ 2) =
      ∑ s ∈ Finset.Ico 1 p, (↑(c (s - 1) * c (p - s - 1)) : ZMod p) *
        ((s : ZMod p) ^ 2)⁻¹ := by
    refine Finset.sum_bij (fun x _ => (x : ZMod p).val) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_Ico.mpr
        ⟨Nat.one_le_iff_ne_zero.mpr (fun z => Units.ne_zero x ((ZMod.val_eq_zero _).mp z)),
          ZMod.val_lt _⟩
    · intro x _ y _ eq
      apply Units.val_injective
      simpa only [ZMod.natCast_zmod_val] using
        congrArg (fun n : ℕ => (n : ZMod p)) eq
    · intro s hs
      obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp hs
      have nz : (s : ZMod p) ≠ 0 := by
        intro z
        have vv := congrArg ZMod.val z
        rw [ZMod.val_cast_of_lt hi, ZMod.val_zero] at vv
        omega
      exact ⟨Units.mk0 (s : ZMod p) nz, Finset.mem_univ _, ZMod.val_cast_of_lt hi⟩
    · intro x _
      have mem : (x : ZMod p).val ∈ Finset.Ico 1 p :=
        Finset.mem_Ico.mpr
          ⟨Nat.one_le_iff_ne_zero.mpr (fun z => Units.ne_zero x ((ZMod.val_eq_zero _).mp z)),
            ZMod.val_lt _⟩
      rw [← hEval _ mem, ZMod.natCast_zmod_val, div_eq_mul_inv]
  rw [← indexed, inverse_square_sum_eq_zero_iff hp R hR h2]

end A362729Audit

#print axioms A362729Audit.convolution_eq_zero_iff
