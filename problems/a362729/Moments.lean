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

private theorem choosePoly_degree {p : ℕ} [Fact p.Prime] (k : ℕ) :
    (choosePoly p k).natDegree ≤ k := by
  unfold choosePoly
  exact natDegree_mul_le.trans (by simp [descPochhammer_natDegree])

private theorem choosePoly_succ (p k : ℕ) [Fact p.Prime] :
    choosePoly p (k + 1) =
      choosePoly p k * (X - C (k : ZMod p)) * C ((↑(k + 1) : ZMod p)⁻¹) := by
  simp only [choosePoly, descPochhammer_succ_right, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, mul_inv_rev, C_mul, ← C_eq_natCast]
  ring

private theorem choosePoly_rising_succ (p k : ℕ) [Fact p.Prime] :
    (choosePoly p (k + 1)).comp (X + C (↑(k + 1) : ZMod p)) =
      (choosePoly p k).comp (X + C (k : ZMod p)) *
        (X + C (↑(k + 1) : ZMod p)) * C ((↑(k + 1) : ZMod p)⁻¹) := by
  have shift : (X - 1 : (ZMod p)[X]).comp (X + C (↑(k + 1) : ZMod p)) =
      X + C (k : ZMod p) := by
    simp [C_add]
    ring
  simp only [choosePoly, descPochhammer_succ_left, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, mul_inv_rev, C_mul, mul_comp, X_comp, C_comp, comp_assoc]
  push_cast at shift
  rw [shift]
  ring

private theorem summandPoly_succ (p k : ℕ) [Fact p.Prime] :
    summandPoly p (k + 1) =
      summandPoly p k *
        (((X ^ 2 - C ((↑(k + 1) : ZMod p) ^ 2)) * (X - C (k : ZMod p))) *
          C (((↑(k + 1) : ZMod p)⁻¹) ^ 3)) := by
  rw [summandPoly, choosePoly_rising_succ]
  simp only [summandPoly, choosePoly_succ, mul_comp, sub_comp,
    X_comp, C_comp, Nat.cast_add, Nat.cast_one, C_add, C_1, map_pow]
  ring

private theorem summandPoly_zero (p : ℕ) [Fact p.Prime] : summandPoly p 0 = 1 := by
  simp [summandPoly, choosePoly]

private theorem summandPoly_coeff_zero {p k : ℕ} [Fact p.Prime] (hk : k ≠ 0) :
    (summandPoly p k).coeff 0 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  induction k with
  | zero =>
      rw [summandPoly_succ, summandPoly_zero]
      simp [coeff_zero_eq_eval_zero]
  | succ k ih =>
      rw [summandPoly_succ, mul_coeff_zero, ih (Nat.succ_ne_zero _), zero_mul]

theorem summandPoly_coeff_one {p k : ℕ} [Fact p.Prime] (hk : k ≠ 0) (hlt : k < p) :
    (summandPoly p k).coeff 1 = -(k : ZMod p)⁻¹ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  induction k with
  | zero =>
      rw [summandPoly_succ, summandPoly_zero]
      simp [sub_mul, ← pow_succ]
  | succ k ih =>
      have lo : k + 1 < p := by omega
      have nz : (↑(k + 1) : ZMod p) ≠ 0 := by
        intro z
        have v := congrArg ZMod.val z
        rw [ZMod.val_cast_of_lt lo, ZMod.val_zero] at v
        omega
      have nz' : (↑(k + 1 + 1) : ZMod p) ≠ 0 := by
        intro z
        have v := congrArg ZMod.val z
        rw [ZMod.val_cast_of_lt hlt, ZMod.val_zero] at v
        omega
      rw [summandPoly_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
        Nat.sub_self]
      rw [summandPoly_coeff_zero (Nat.succ_ne_zero _), zero_mul, zero_add,
        ih (Nat.succ_ne_zero _) lo]
      simp only [coeff_zero_eq_eval_zero, eval_mul, eval_sub, eval_pow, eval_X, eval_C,
        zero_pow (by decide : 2 ≠ 0), zero_sub, neg_mul_neg]
      change -(↑(k+1) : ZMod p)⁻¹ *
        ((↑(k+1+1) : ZMod p)^2 * (↑(k+1) : ZMod p) * (↑(k+1+1) : ZMod p)⁻¹ ^ 3) =
        -(↑(k+1+1) : ZMod p)⁻¹
      field_simp

noncomputable def harmonic (p k : ℕ) [Fact p.Prime] : ZMod p :=
  ∑ i ∈ Finset.range k, (↑(i + 1) : ZMod p)⁻¹

theorem summandPoly_coeff_two {p k : ℕ} [Fact p.Prime] (hlt : k + 1 < p) :
    (summandPoly p (k + 1)).coeff 2 = harmonic p k / (↑(k + 1) : ZMod p) := by
  induction k with
  | zero =>
      rw [summandPoly_succ, summandPoly_zero]
      simp [harmonic, sub_mul, ← pow_succ, coeff_X]
  | succ k ih =>
      have lo : k + 1 < p := by omega
      have nz : (↑(k + 1) : ZMod p) ≠ 0 := by
        intro z
        have v := congrArg ZMod.val z
        rw [ZMod.val_cast_of_lt lo, ZMod.val_zero] at v
        omega
      have nz' : (↑(k + 1 + 1) : ZMod p) ≠ 0 := by
        intro z
        have v := congrArg ZMod.val z
        rw [ZMod.val_cast_of_lt hlt, ZMod.val_zero] at v
        omega
      rw [summandPoly_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero]
      rw [summandPoly_coeff_zero (Nat.succ_ne_zero _), zero_mul, zero_add,
        summandPoly_coeff_one (Nat.succ_ne_zero _) lo, ih lo]
      simp only [show 2 - 1 = 1 by decide, Nat.sub_self]
      let z : ZMod p := ↑(k + 1 + 1)
      let w : ZMod p := ↑(k + 1)
      have factor : (X ^ 2 - C (z ^ 2)) * (X - C w) =
          X ^ 3 - X ^ 2 * C w - X * C (z ^ 2) + C (z ^ 2 * w) := by
        rw [C_mul]
        ring
      change -(w⁻¹) * (((X ^ 2 - C (z ^ 2)) * (X - C w)) * C (z⁻¹ ^ 3)).coeff 1 +
        harmonic p k / w * (((X ^ 2 - C (z ^ 2)) * (X - C w)) * C (z⁻¹ ^ 3)).coeff 0 =
        harmonic p (k + 1) / z
      rw [factor]
      simp only [coeff_mul_C, coeff_sub, coeff_add, coeff_X_pow, coeff_X, coeff_C]
      norm_num
      have hstep : harmonic p (k + 1) = harmonic p k + w⁻¹ := by
        simp [harmonic, Finset.sum_range_succ, w]
      change w⁻¹ * (z^2 * (z^3)⁻¹) + harmonic p k / w * (z^2*w*(z^3)⁻¹) =
        harmonic p (k + 1) / z
      rw [hstep]
      field_simp [show w ≠ 0 from nz, show z ≠ 0 from nz']
      ring

private theorem coeff_reflect {p : ℕ} [Fact p.Prime] (P : (ZMod p)[X]) (n : ℕ) :
    (P.comp (-X)).coeff n = (-1 : ZMod p) ^ n * P.coeff n := by
  classical
  have term (k : ℕ) (c : ZMod p) :
      (C c * (-X : (ZMod p)[X]) ^ k).coeff n =
        c * (-1 : ZMod p) ^ k * (if n = k then 1 else 0) := by
    rw [show (-X : (ZMod p)[X]) = C (-1 : ZMod p) * X by simp,
      mul_pow, ← map_pow, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow]
  by_cases hn : n ∈ P.support
  · rw [comp_eq_sum_left, Polynomial.sum, finsetSum_coeff]
    rw [Finset.sum_eq_single_of_mem n hn]
    · rw [term]
      simp [mul_comm]
    · intro k _ hkn
      simp [term, Ne.symm hkn]
  · have zero : P.coeff n = 0 := notMem_support_iff.mp hn
    rw [comp_eq_sum_left, Polynomial.sum, finsetSum_coeff, zero, mul_zero]
    apply Finset.sum_eq_zero
    intro k hk
    have hkn : n ≠ k := fun he => hn (he.symm ▸ hk)
    simp [term, hkn]

private theorem harmonicPair {p n : ℕ} [Fact p.Prime] (hn : n + 1 < p) :
    (∑ i ∈ Finset.range n, ((↑(i + 1) : ZMod p)⁻¹ * (↑(n - i) : ZMod p)⁻¹)) =
      2 * harmonic p n / (↑(n + 1) : ZMod p) := by
  have inv_ne (i : ℕ) (lo : 0 < i) (hi : i < p) : (i : ZMod p) ≠ 0 := by
    intro z
    have v := congrArg ZMod.val z
    rw [ZMod.val_cast_of_lt hi, ZMod.val_zero] at v
    omega
  have reflect :
      (∑ i ∈ Finset.range n, (↑(n - i) : ZMod p)⁻¹) = harmonic p n := by
    unfold harmonic
    rw [← Finset.sum_range_reflect (fun i => (↑(i + 1) : ZMod p)⁻¹) n]
    apply Finset.sum_congr rfl
    intro i hi
    have il := Finset.mem_range.mp hi
    rw [show n - 1 - i + 1 = n - i by omega]
  calc
    _ = ∑ i ∈ Finset.range n,
        (((↑(i + 1) : ZMod p)⁻¹ + (↑(n - i) : ZMod p)⁻¹) / (↑(n + 1) : ZMod p)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have il := Finset.mem_range.mp hi
      have sumCast : (↑(i + 1) : ZMod p) + (↑(n - i) : ZMod p) = (↑(n + 1) : ZMod p) := by
        rw [← Nat.cast_add, show i + 1 + (n - i) = n + 1 by omega]
      apply (eq_div_iff (inv_ne (n+1) (by omega) hn)).mpr
      rw [← sumCast, mul_add]
      have hleft := inv_ne (i+1) (by omega) (by omega)
      have hright := inv_ne (n-i) (by omega) (by omega)
      rw [mul_right_comm, inv_mul_cancel₀ hleft, one_mul, mul_assoc,
        inv_mul_cancel₀ hright, mul_one, add_comm]

    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, reflect]
      change (harmonic p n + harmonic p n) / (↑(n + 1) : ZMod p) = _
      rw [two_mul]

theorem shell_coeff_two_zero {p n : ℕ} [Fact p.Prime] (hn : n + 1 < p) :
    (∑ k ∈ Finset.range (n + 2),
      summandPoly p k * (summandPoly p (n + 1 - k)).comp (-X)).coeff 2 = 0 := by
  rw [finsetSum_coeff, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.sub_self, summandPoly_zero, one_mul, one_comp, mul_one,
    coeff_reflect, summandPoly_coeff_two hn]
  norm_num
  have middle :
      (∑ i ∈ Finset.range n,
        (summandPoly p (i + 1) * (summandPoly p (n + 1 - (i + 1))).comp (-X)).coeff 2) =
      -(2 * harmonic p n / (↑(n + 1) : ZMod p)) := by
    rw [← harmonicPair hn, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have il := Finset.mem_range.mp hi
    rw [show n + 1 - (i + 1) = n - i by omega, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero]
    norm_num
    simp [coeff_reflect, summandPoly_coeff_zero (p := p) (show i + 1 ≠ 0 by omega),
      summandPoly_coeff_zero (p := p) (show n - i ≠ 0 by omega),
      summandPoly_coeff_one (p := p) (show i + 1 ≠ 0 by omega) (show i + 1 < p by omega),
      summandPoly_coeff_one (p := p) (show n - i ≠ 0 by omega) (show n - i < p by omega)]
  rw [middle]
  push_cast
  ring

private theorem summandPoly_eval {p : ℕ} [Fact p.Prime] (s k : ℕ)
    (hs : 1 ≤ s) (hk : k < p) :
    (summandPoly p k).eval (s : ZMod p) =
      (↑((s - 1).choose k * s.choose k * (s + k).choose k) : ZMod p) := by
  simp only [summandPoly, eval_mul, eval_comp, eval_sub, eval_X, eval_one,
    eval_add, eval_C, Nat.cast_mul]
  rw [← Nat.cast_one, ← Nat.cast_sub hs, ← Nat.cast_add]
  simp only [choosePoly_eval _ k hk]

private noncomputable def triangle (p N : ℕ) [Fact p.Prime] : (ZMod p)[X] :=
  ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range (N - k),
    summandPoly p k * (summandPoly p l).comp (-X)

/-- The triangular polynomial whose evaluations give the H2 convolution. -/
noncomputable def convolutionPoly (p : ℕ) [Fact p.Prime] : (ZMod p)[X] :=
  triangle p (p - 1)

private theorem triangle_succ (p N : ℕ) [Fact p.Prime] :
    triangle p (N + 1) = triangle p N +
      ∑ k ∈ Finset.range (N + 1), summandPoly p k * (summandPoly p (N - k)).comp (-X) := by
  unfold triangle
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel_left, Nat.sub_self, Finset.sum_range_one]
  rw [← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have ik := Finset.mem_range.mp hk
  rw [show N + 1 - k = (N - k) + 1 by omega, Finset.sum_range_succ]

theorem convolutionPoly_coeff_two_zero {p : ℕ} [Fact p.Prime] :
    (convolutionPoly p).coeff 2 = 0 := by
  have aux (N : ℕ) (hN : N ≤ p - 1) : (triangle p N).coeff 2 = 0 := by
    induction N with
    | zero => simp [triangle]
    | succ N ih =>
        rw [triangle_succ, coeff_add, ih (by omega), zero_add]
        cases N with
        | zero => simp [summandPoly_zero, coeff_one]
        | succ n => exact shell_coeff_two_zero (by omega)
  exact aux (p - 1) le_rfl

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
  simp only [convolutionPoly, triangle, eval_finsetSum, eval_mul, eval_comp, eval_neg, eval_X]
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

/-- The immediate degree bound before the finite-field cancellations. -/
theorem convolutionPoly_degree_le {p : ℕ} [Fact p.Prime] :
    (convolutionPoly p).natDegree ≤ 3 * (p - 2) := by
  have summandDegree (k : ℕ) : (summandPoly p k).natDegree ≤ 3 * k := by
    have d₁ : ((choosePoly p k).comp (X - 1)).natDegree ≤ k := by
      exact natDegree_comp_le.trans (by
        rw [← C_1, natDegree_X_sub_C, mul_one]
        exact choosePoly_degree k)
    have d₂ : ((choosePoly p k).comp (X + C (k : ZMod p))).natDegree ≤ k := by
      exact natDegree_comp_le.trans (by
        rw [natDegree_X_add_C, mul_one]
        exact choosePoly_degree k)
    unfold summandPoly
    apply natDegree_mul_le.trans
    have d₀ := natDegree_mul_le (p := (choosePoly p k).comp (X - 1))
      (q := choosePoly p k)
    have h := choosePoly_degree (p := p) k
    omega
  unfold convolutionPoly triangle
  apply natDegree_sum_le_of_forall_le
  intro k hk
  apply natDegree_sum_le_of_forall_le
  intro l hl
  have ik := Finset.mem_range.mp hk
  have il := Finset.mem_range.mp hl
  have d₂ : ((summandPoly p l).comp (-X)).natDegree ≤ 3 * l := by
    exact natDegree_comp_le.trans (by simpa using summandDegree l)
  have d₁ := summandDegree k
  exact natDegree_mul_le.trans (by omega)

private theorem sum_eval_low_degree_zero {p : ℕ} [Fact p.Prime]
    (P : (ZMod p)[X]) (degree : P.natDegree < p - 1) :
    (∑ x : ZMod p, P.eval x) = 0 := by
  simp_rw [P.eval_eq_sum_range' degree]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  rw [← Finset.mul_sum]
  have zero : ∑ x : ZMod p, x ^ i = 0 :=
    FiniteField.sum_pow_lt_card_sub_one (ZMod p) i (by simpa only [ZMod.card] using Finset.mem_range.mp hi)
  rw [zero, mul_zero]

/-- The binomial weight in a shell annihilates sufficiently low-degree polynomials. -/
theorem weighted_shell_sum_zero {p t : ℕ} [Fact p.Prime] (ht : t < p)
    (V : (ZMod p)[X]) (hV : 3 * (p - t - 1) + V.natDegree < p - 1) :
    (∑ k ∈ Finset.range (t + 1),
      (↑((k + (p - t - 1)).choose (p - t - 1)) : ZMod p) ^ 3 * V.eval (k : ZMod p)) = 0 := by
  let u := p - t - 1
  let W := (choosePoly p u).comp (X + C (u : ZMod p))
  have hu : u < p := by dsimp [u]; omega
  have Wdeg : W.natDegree ≤ u := by
    exact natDegree_comp_le.trans (by
      rw [natDegree_X_add_C, mul_one]
      exact choosePoly_degree u)
  have degree : (W ^ 3 * V).natDegree < p - 1 := by
    have hpw := natDegree_pow_le (p := W) (n := 3)
    exact natDegree_mul_le.trans_lt (by omega)
  have Wval (k : ℕ) : W.eval (k : ZMod p) = (↑((k + u).choose u) : ZMod p) := by
    simp only [W, eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add]
    exact choosePoly_eval (k + u) u hu
  have reindex : (∑ x : ZMod p, (W ^ 3 * V).eval x) =
      ∑ k ∈ Finset.range p, (W ^ 3 * V).eval (k : ZMod p) := by
    refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_range.mpr (ZMod.val_lt x)
    · intro x _ y _ eq
      simpa only [ZMod.natCast_zmod_val] using
        congrArg (fun n : ℕ => (n : ZMod p)) eq
    · intro k hk
      exact ⟨(k : ZMod p), Finset.mem_univ _, ZMod.val_cast_of_lt (Finset.mem_range.mp hk)⟩
    · intro x _
      rw [ZMod.natCast_zmod_val]
  have whole : (∑ k ∈ Finset.range p, (W ^ 3 * V).eval (k : ZMod p)) = 0 :=
    reindex.symm.trans (sum_eval_low_degree_zero _ degree)
  rw [← whole, ← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : t + 1 ≤ p))]
  · simp only [eval_mul, eval_pow, Wval, u]
  · intro k hk outside
    have hi := Finset.mem_range.mp hk
    have lo : t + 1 ≤ k := Nat.le_of_not_gt (fun h => outside (Finset.mem_range.mpr h))
    have cast : (↑(k + u) : ZMod p) = (↑(k + u - p) : ZMod p) := by
      rw [Nat.cast_sub (by dsimp [u]; omega : p ≤ k + u), ZMod.natCast_self, sub_zero]
    have small : k + u - p < u := by omega
    rw [eval_mul, eval_pow]
    have zero : W.eval (k : ZMod p) = 0 := by
      simp only [W, eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add]
      rw [cast, choosePoly_eval _ u hu, Nat.choose_eq_zero_of_lt small, Nat.cast_zero]
    simp [zero]

/-- Newton's recurrence preserves polynomial degree bounds on the coefficients. -/
theorem newton_coefficients_have_degree {p h : ℕ} [Fact p.Prime] (hh : h < p)
    (power : ℕ → (ZMod p)[X]) (powerDegree : ∀ j ≤ h, (power j).natDegree ≤ j)
    (coefficient : ℕ → ZMod p → ZMod p) (base : ∀ x, coefficient 0 x = 1)
    (newton : ∀ j, 0 < j → j ≤ h → ∀ x,
      (j : ZMod p) * coefficient j x =
        -∑ i ∈ Finset.range j, coefficient i x * (power (j - i)).eval x) :
    ∃ V : (ZMod p)[X], V.natDegree ≤ h ∧ ∀ x, V.eval x = coefficient h x := by
  classical
  have build (j : ℕ) (hj : j ≤ h) :
      ∃ V : (ZMod p)[X], V.natDegree ≤ j ∧ ∀ x, V.eval x = coefficient j x := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
        by_cases pos : j = 0
        · subst j
          exact ⟨1, by simp, fun x => by simp [base]⟩
        have jpos : 0 < j := Nat.pos_of_ne_zero pos
        have available (i : ℕ) (hi : i < j) :=
          ih i hi (Nat.le_of_lt hi |>.trans hj)
        let lower (i : ℕ) : (ZMod p)[X] :=
          if hi : i < j then Classical.choose (available i hi) else 0
        have below (i : ℕ) (hi : i < j) :
            (lower i).natDegree ≤ i ∧ ∀ x, (lower i).eval x = coefficient i x := by
          simpa only [lower, dif_pos hi] using Classical.choose_spec (available i hi)
        let V := C (-(j : ZMod p)⁻¹) *
          ∑ i ∈ Finset.range j, lower i * power (j - i)
        refine ⟨V, ?_, ?_⟩
        · unfold V
          have ds : (∑ i ∈ Finset.range j, lower i * power (j - i)).natDegree ≤ j := by
            apply natDegree_sum_le_of_forall_le
            intro i hi
            have il := Finset.mem_range.mp hi
            have d₁ := (below i il).1
            have d₂ := powerDegree (j - i) (by omega)
            exact natDegree_mul_le.trans (by omega)
          exact natDegree_mul_le.trans (by simp; exact ds)
        · intro x
          have nz : (j : ZMod p) ≠ 0 := by
            intro z
            have vv := congrArg ZMod.val z
            rw [ZMod.val_cast_of_lt (by omega : j < p), ZMod.val_zero] at vv
            omega
          simp only [V, eval_mul, eval_C, eval_finsetSum]
          have substitute :
              (∑ i ∈ Finset.range j, (lower i).eval x * (power (j - i)).eval x) =
                ∑ i ∈ Finset.range j, coefficient i x * (power (j - i)).eval x := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [(below i (Finset.mem_range.mp hi)).2 x]
          rw [substitute, neg_mul, ← mul_neg, ← newton j jpos hj x, ← mul_assoc,
            inv_mul_cancel₀ nz, one_mul]
  exact build h le_rfl

/-- Newton degree bounds are sufficient for vanishing against the binomial shell weight. -/
theorem weighted_newton_shell_sum_zero {p t h : ℕ} [Fact p.Prime] (ht : t < p)
    (degree : 3 * (p - t - 1) + h < p - 1)
    (power : ℕ → (ZMod p)[X]) (powerDegree : ∀ j ≤ h, (power j).natDegree ≤ j)
    (coefficient : ℕ → ZMod p → ZMod p) (base : ∀ x, coefficient 0 x = 1)
    (newton : ∀ j, 0 < j → j ≤ h → ∀ x,
      (j : ZMod p) * coefficient j x =
        -∑ i ∈ Finset.range j, coefficient i x * (power (j - i)).eval x) :
    (∑ k ∈ Finset.range (t + 1),
      (↑((k + (p - t - 1)).choose (p - t - 1)) : ZMod p) ^ 3 *
        coefficient h (k : ZMod p)) = 0 := by
  obtain ⟨V, hV, evaluations⟩ :=
    newton_coefficients_have_degree (by omega : h < p) power powerDegree coefficient base newton
  simp_rw [← evaluations]
  exact weighted_shell_sum_zero ht V (by omega)

/-- A sum of powers has the expected top term over a prime field. -/
theorem prefix_power_sum_poly {p j : ℕ} [Fact p.Prime] (hj : j + 1 < p) :
    ∃ Q : (ZMod p)[X], Q.natDegree ≤ j ∧
      ∀ n : ℕ, (∑ i ∈ Finset.range n, (i : ZMod p) ^ j) =
        (C ((↑(j + 1) : ZMod p)⁻¹) * X ^ (j + 1) + Q).eval (n : ZMod p) := by
  classical
  induction j using Nat.strong_induction_on with
  | h j ih =>
      have lower (i : ℕ) (hi : i < j) :=
        ih i hi (by omega)
      let Q (i : ℕ) : (ZMod p)[X] :=
        if hi : i < j then Classical.choose (lower i hi) else 0
      have Qspec (i : ℕ) (hi : i < j) :
          (Q i).natDegree ≤ i ∧ ∀ n : ℕ, (∑ k ∈ Finset.range n, (k : ZMod p) ^ i) =
            (C ((↑(i + 1) : ZMod p)⁻¹) * X ^ (i + 1) + Q i).eval (n : ZMod p) := by
        simpa only [Q, dif_pos hi] using Classical.choose_spec (lower i hi)
      let L : (ZMod p)[X] := ∑ i ∈ Finset.range j,
        C ((j + 1).choose i : ZMod p) *
          (C ((↑(i + 1) : ZMod p)⁻¹) * X ^ (i + 1) + Q i)
      let c : ZMod p := (j + 1 : ℕ)
      have nz : c ≠ 0 := by
        intro z
        have v := congrArg ZMod.val z
        change (↑(j + 1) : ZMod p).val = (0 : ZMod p).val at v
        rw [ZMod.val_cast_of_lt hj, ZMod.val_zero] at v
        omega
      refine ⟨-(C c⁻¹ * L), ?_, ?_⟩
      · rw [natDegree_neg]
        apply natDegree_mul_le.trans
        simp only [natDegree_C, zero_add]
        unfold L
        apply natDegree_sum_le_of_forall_le
        intro i hi
        have il := Finset.mem_range.mp hi
        apply natDegree_mul_le.trans
        simp only [natDegree_C, zero_add]
        refine (natDegree_add_le_of_le (m := j) (n := j) ?_ ?_).trans (max_self _).le
        · exact natDegree_mul_le.trans (by simp; omega)
        · exact (Qspec i il).1.trans (by omega)
      · intro n
        have step (i : ℕ) : ((i : ZMod p) + 1) ^ (j + 1) - (i : ZMod p) ^ (j + 1) =
            c * (i : ZMod p) ^ j +
              ∑ k ∈ Finset.range j, ((j + 1).choose k : ZMod p) * (i : ZMod p) ^ k := by
          rw [add_pow]
          simp only [one_pow, mul_one]
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          simp only [Nat.choose_self, Nat.cast_one, mul_one, Nat.choose_succ_self_right]
          simp only [c, mul_comm, add_comm]
          ring
        have telescope : (∑ i ∈ Finset.range n,
            (((i : ZMod p) + 1) ^ (j + 1) - (i : ZMod p) ^ (j + 1))) =
            (n : ZMod p) ^ (j + 1) := by
          induction n with
          | zero => simp
          | succ n ih =>
              rw [Finset.sum_range_succ, ih, Nat.cast_succ]
              ring
        simp_rw [step] at telescope
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at telescope
        simp_rw [← Finset.mul_sum] at telescope
        have evalL : L.eval (n : ZMod p) =
            ∑ k ∈ Finset.range j, ((j + 1).choose k : ZMod p) *
              ∑ i ∈ Finset.range n, (i : ZMod p) ^ k := by
          unfold L
          simp only [eval_finsetSum, eval_mul, eval_C]
          apply Finset.sum_congr rfl
          intro k hk
          rw [← (Qspec k (Finset.mem_range.mp hk)).2 n]
        rw [← evalL] at telescope
        simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_neg]
        change _ = c⁻¹ * (n : ZMod p) ^ (j + 1) + -(c⁻¹ * L.eval (n : ZMod p))
        rw [← sub_eq_add_neg, ← mul_sub, ← telescope, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ nz,
          one_mul]

/-- Pairing the two prefix sums in a shell cancels their degree-`j + 1` terms. -/
theorem paired_prefix_power_sum_poly {p j : ℕ} [Fact p.Prime] (hj : j + 1 < p)
    (t : ℕ) :
    ∃ P : (ZMod p)[X], P.natDegree ≤ j ∧
      ∀ k ≤ t, (∑ i ∈ Finset.range k, (i : ZMod p) ^ j) +
        (-1 : ZMod p) ^ j * (∑ i ∈ Finset.range (t - k), (i : ZMod p) ^ j) =
        P.eval (k : ZMod p) := by
  obtain ⟨Q, hQ, evalQ⟩ := prefix_power_sum_poly hj
  let c : (ZMod p)[X] := C ((↑(j + 1) : ZMod p)⁻¹)
  let a : (ZMod p)[X] := C (t : ZMod p)
  let s : (ZMod p)[X] := C ((-1 : ZMod p) ^ j)
  have hc : c.natDegree = 0 := natDegree_C _
  have hs : s.natDegree = 0 := natDegree_C _
  have ha : (a - X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp [a])
  have hd : (X ^ (j + 1) - (X - a) ^ (j + 1)).natDegree ≤ j := by
    exact Nat.le_of_lt_succ ((isMonicOfDegree_X_pow (R := ZMod p) (j + 1)).natDegree_sub_lt
      (Nat.succ_ne_zero j) (by simpa [a] using (isMonicOfDegree_X_sub_one (t : ZMod p)).pow (j + 1)))
  have sign : s * (a - X) ^ (j + 1) = -((X - a) ^ (j + 1)) := by
    have swap : a - X = - (X - a) := by ring
    rw [swap, neg_pow, pow_succ (-1)]
    simp only [s, map_pow, map_neg, map_one, mul_neg_one]
    rw [← mul_assoc, mul_neg, ← mul_pow]
    simp
  refine ⟨c * (X ^ (j + 1) - (X - a) ^ (j + 1)) + Q + s * Q.comp (a - X), ?_, ?_⟩
  · have hcomp : (Q.comp (a - X)).natDegree ≤ j :=
      natDegree_comp_le.trans (by simpa using Nat.mul_le_mul hQ ha)
    have hmul {f g : (ZMod p)[X]} (hf : f.natDegree = 0) (hg : g.natDegree ≤ j) :
        (f * g).natDegree ≤ j :=
      natDegree_mul_le.trans (by simpa [hf] using hg)
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le (hmul hc hd) hQ)) (hmul hs hcomp))
  · intro k hk
    have he : (a - X).eval (k : ZMod p) = (↑(t - k) : ZMod p) := by
      simp [a, Nat.cast_sub hk]
    have hrewrite :
        c * (X ^ (j + 1) - (X - a) ^ (j + 1)) + Q + s * Q.comp (a - X) =
          (c * X ^ (j + 1) + Q) + s * (c * (a - X) ^ (j + 1) + Q.comp (a - X)) := by
      rw [mul_add, mul_left_comm s c, sign]
      ring
    rw [hrewrite, evalQ, evalQ, eval_add, eval_mul]
    simp only [s, c, eval_C, eval_add, eval_mul, eval_pow, eval_X, eval_comp, he]

/-- Power sum of the three root ranges of a binomial summand. -/
def summandRootPower (p j k : ℕ) : ZMod p :=
  ∑ i ∈ Finset.range k,
    (((i : ZMod p) + 1) ^ j + (i : ZMod p) ^ j + (-((i : ZMod p) + 1)) ^ j)

private theorem summandRootPower_eq {p j : ℕ} [Fact p.Prime] (hj : j ≠ 0) (k : ℕ) :
    summandRootPower p j k =
      (2 + (-1 : ZMod p) ^ j) * (∑ i ∈ Finset.range k, (i : ZMod p) ^ j) +
      (1 + (-1 : ZMod p) ^ j) * (k : ZMod p) ^ j := by
  have shift : (∑ i ∈ Finset.range k, ((i : ZMod p) + 1) ^ j) =
      (∑ i ∈ Finset.range k, (i : ZMod p) ^ j) + (k : ZMod p) ^ j := by
    induction k with
    | zero => simp [hj]
    | succ k ih => simp only [Finset.sum_range_succ, ih, Nat.cast_succ]
  have negSum : (∑ i ∈ Finset.range k, (-((i : ZMod p) + 1)) ^ j) =
      (-1 : ZMod p) ^ j * ∑ i ∈ Finset.range k, ((i : ZMod p) + 1) ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => neg_pow ((i : ZMod p) + 1) j
  simp only [summandRootPower, Finset.sum_add_distrib, negSum, shift]
  ring

/-- On a fixed shell the paired root power of order j has degree at most j. -/
theorem paired_root_power_poly {p j : ℕ} [Fact p.Prime] (hj : j + 1 < p)
    (hj0 : j ≠ 0) (t : ℕ) :
    ∃ P : (ZMod p)[X], P.natDegree ≤ j ∧
      ∀ k ≤ t, summandRootPower p j k +
        (-1 : ZMod p) ^ j * summandRootPower p j (t - k) = P.eval (k : ZMod p) := by
  obtain ⟨Q, hQ, evalQ⟩ := paired_prefix_power_sum_poly hj t
  let a : (ZMod p)[X] := C (t : ZMod p) - X
  let s : ZMod p := (-1 : ZMod p) ^ j
  have ha : a.natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have hpow : (a ^ j).natDegree ≤ j := natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left j ha)
  have hscale (c : ZMod p) {f : (ZMod p)[X]} (hf : f.natDegree ≤ j) :
      (C c * f).natDegree ≤ j := natDegree_mul_le.trans (by simpa using hf)
  refine ⟨C (2 + s) * Q + C (1 + s) * (X ^ j + C s * a ^ j), ?_, ?_⟩
  · exact (natDegree_add_le _ _).trans (max_le (hscale _ hQ) (hscale _
      ((natDegree_add_le _ _).trans (max_le (by simp) (hscale _ hpow)))))
  · intro k hk
    have he : a.eval (k : ZMod p) = (↑(t - k) : ZMod p) := by simp [a, Nat.cast_sub hk]
    simp only [summandRootPower_eq hj0, eval_add, eval_mul, eval_C, eval_pow, eval_X, he,
      ← evalQ k hk, s]
    ring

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
    (degree : (convolutionPoly p).natDegree ≤ 2 * p - 2) :
    (∑ s ∈ Finset.Ico 1 p,
      (↑(binomialSequence (s - 1) * binomialSequence (p - s - 1)) : ZMod p) *
        ((s : ZMod p) ^ 2)⁻¹) = 0 ↔
      (convolutionPoly p).coeff (p + 1) = 0 :=
  convolution_eq_zero_iff hp binomialSequence (convolutionPoly p) degree convolutionPoly_coeff_two_zero
    (fun _ hs => convolutionPoly_eval hs)

end A362729Audit

#print axioms A362729Audit.binomial_convolution_eq_zero_iff
