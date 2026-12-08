import Mathlib

open scoped BigOperators

namespace A362729Audit

open Polynomial

/-- Binomial coefficients as polynomials with denominators invertible for indices below p. -/
noncomputable def choosePoly (p k : ℕ) [Fact p.Prime] : (ZMod p)[X] :=
  descPochhammer (ZMod p) k * C ((k.factorial : ZMod p)⁻¹)

private theorem choosePoly_eval {p : ℕ} [Fact p.Prime] (n k : ℕ) (hk : k < p) :
    (choosePoly p k).eval (n : ZMod p) = (n.choose k : ZMod p) := by
  have hnz : (k.factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial]
    omega
  rw [choosePoly, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp

noncomputable def summandPoly (p k : ℕ) [Fact p.Prime] : (ZMod p)[X] :=
  (choosePoly p k).comp (X - 1) * choosePoly p k *
    (choosePoly p k).comp (X + C (k : ZMod p))

private theorem summandPoly_eval {p : ℕ} [Fact p.Prime] (s k : ℕ)
    (hs : 1 ≤ s) (hk : k < p) :
    (summandPoly p k).eval (s : ZMod p) =
      (↑((s - 1).choose k * s.choose k * (s + k).choose k) : ZMod p) := by
  simp only [summandPoly, eval_mul, eval_comp, eval_sub, eval_X, eval_one,
    eval_add, eval_C, Nat.cast_mul]
  rw [← Nat.cast_one, ← Nat.cast_sub hs, ← Nat.cast_add]
  simp only [choosePoly_eval _ k hk]

/-- The triangular polynomial whose evaluations give the H2 convolution. -/
noncomputable def convolutionPoly (p : ℕ) [Fact p.Prime] : (ZMod p)[X] :=
  ∑ k ∈ Finset.range (p - 1), ∑ l ∈ Finset.range (p - 1 - k),
    summandPoly p k * (summandPoly p l).comp (-X)

def binomialSequence (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.choose k * (n + 1).choose k * (n + k + 1).choose k

theorem convolutionPoly_eval {p : ℕ} [Fact p.Prime] {s : ℕ}
    (hs : s ∈ Finset.Ico 1 p) :
    (convolutionPoly p).eval (s : ZMod p) =
      (↑(binomialSequence (s - 1) * binomialSequence (p - s - 1)) : ZMod p) := by
  obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp hs
  have subt : 1 ≤ p - s := by omega
  have negCast : -(s : ZMod p) = (↑(p - s) : ZMod p) := by
    rw [Nat.cast_sub (by omega : s ≤ p), ZMod.natCast_self, zero_sub]
  simp only [convolutionPoly, eval_finsetSum, eval_mul, eval_comp, eval_neg, eval_X]
  rw [negCast]
  have subk : Finset.range s ⊆ Finset.range (p - 1) := Finset.range_subset_range.mpr (by omega)
  rw [← Finset.sum_subset subk]
  · trans (∑ k ∈ Finset.range s, (summandPoly p k).eval (s : ZMod p)) *
        ∑ l ∈ Finset.range (p - s), (summandPoly p l).eval (↑(p - s) : ZMod p)
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      have ik : k < s := Finset.mem_range.mp hk
      rw [Finset.mul_sum]
      apply Eq.symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
      intro l hl hnot
      have il : l < p - 1 - k := Finset.mem_range.mp hl
      have iz : p - s - 1 < l := by
        simp only [Finset.mem_range, not_lt] at hnot
        omega
      rw [summandPoly_eval (p - s) l subt (by omega), Nat.choose_eq_zero_of_lt iz]
      simp
    · simp only [binomialSequence, Nat.cast_mul, Nat.cast_sum]
      congr 1
      · rw [show s - 1 + 1 = s by omega]
        apply Finset.sum_congr rfl
        intro k hk
        have ik := Finset.mem_range.mp hk
        rw [summandPoly_eval s k lo (by omega)]
        simp [show s - 1 + k + 1 = s + k by omega]
      · rw [show p - s - 1 + 1 = p - s by omega]
        apply Finset.sum_congr rfl
        intro l hl
        have il := Finset.mem_range.mp hl
        rw [summandPoly_eval (p - s) l subt (by omega)]
        simp [show p - s - 1 + l + 1 = p - s + l by omega]
  · intro k hk hnot
    have ik := Finset.mem_range.mp hk
    have iz : s - 1 < k := by
      simp only [Finset.mem_range, not_lt] at hnot
      omega
    simp [summandPoly_eval (p := p) s k lo (by omega), Nat.choose_eq_zero_of_lt iz]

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

/-- The remaining coefficient criterion for the concrete binomial sequence. -/
theorem binomial_convolution_eq_zero_iff {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (degree : (convolutionPoly p).natDegree ≤ 2 * p - 2)
    (quadratic : (convolutionPoly p).coeff 2 = 0) :
    (∑ s ∈ Finset.Ico 1 p,
      (↑(binomialSequence (s - 1) * binomialSequence (p - s - 1)) : ZMod p) *
        ((s : ZMod p) ^ 2)⁻¹) = 0 ↔
      (convolutionPoly p).coeff (p + 1) = 0 :=
  convolution_eq_zero_iff hp binomialSequence (convolutionPoly p) degree quadratic
    (fun _ hs => convolutionPoly_eval hs)

end A362729Audit

#print axioms A362729Audit.binomial_convolution_eq_zero_iff
