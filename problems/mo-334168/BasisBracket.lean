import QuantumTorus

namespace MO334168

theorem determinant_swap (a b : Degree) : determinant b a = -determinant a b := by
  simp only [determinant]
  ring

theorem parameter_intDegree_zpow (n : ℤ) : (parameter ^ n).intDegree = n := by
  have hp : parameter.intDegree = 1 := by
    rw [parameter, RatFunc.intDegree_polynomial, Polynomial.natDegree_X]
    rfl
  have hn (m : ℕ) : (parameter ^ m).intDegree = (m : ℤ) := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ parameter_ne_zero)
          parameter_ne_zero, ih, hp]
        push_cast
        rfl
  cases n with
  | ofNat m => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hn m
  | negSucc m =>
      rw [zpow_negSucc, RatFunc.intDegree_inv, hn]
      rfl

noncomputable def bracketCoefficient (d : ℤ) : K := parameter ^ d - parameter ^ (-d)

theorem bracketCoefficient_ne_zero {d : ℤ} (h : d ≠ 0) : bracketCoefficient d ≠ 0 := by
  intro hz
  have hd := congrArg RatFunc.intDegree (sub_eq_zero.mp hz)
  rw [parameter_intDegree_zpow, parameter_intDegree_zpow] at hd
  omega

theorem bracketCoefficient_degree_pos {d : ℤ} (hd : 0 < d) :
    (bracketCoefficient d).intDegree = d := by
  let n := (2*d).toNat
  have hn : (n : ℤ) = 2*d := Int.toNat_of_nonneg (by omega)
  have hf : bracketCoefficient d = (parameter ^ (-d)) * (parameter ^ n - 1) := by
    rw [bracketCoefficient, mul_sub, mul_one, ← zpow_natCast parameter n,
      ← zpow_add₀ parameter_ne_zero, hn, show -d + 2*d = d by omega]
  have hmap : parameter ^ n - 1 =
      algebraMap (Polynomial (ZMod 2)) K (Polynomial.X ^ n - Polynomial.C 1) := by
    simp [parameter]
  have hpoly : (Polynomial.X ^ n - Polynomial.C 1 : Polynomial (ZMod 2)).natDegree = n :=
    Polynomial.natDegree_X_pow_sub_C
  rw [hf, RatFunc.intDegree_mul (zpow_ne_zero _ parameter_ne_zero), parameter_intDegree_zpow,
    hmap, RatFunc.intDegree_polynomial, hpoly, hn]
  · omega
  · intro h
    exact bracketCoefficient_ne_zero (ne_of_gt hd) (by rw [hf, h, mul_zero])

theorem bracketCoefficient_degree {d : ℤ} (hd : d ≠ 0) :
    (bracketCoefficient d).intDegree = |d| := by
  by_cases hp : 0 < d
  · rw [bracketCoefficient_degree_pos hp, abs_of_pos hp]
  · have hn : 0 < -d := by omega
    have h : bracketCoefficient d = -bracketCoefficient (-d) := by
      simp only [bracketCoefficient, neg_neg, neg_sub]
    rw [h, RatFunc.intDegree_neg, bracketCoefficient_degree_pos hn, abs_of_neg (by omega)]

noncomputable def lieBasis (a : Degree) (h : a ≠ 0) : ZeroConstant :=
  ⟨basisVector a, by
    change constantCoeff (basisVector a) = 0
    simp [constantCoeff_basis, h]⟩

theorem lieBasis_bracket (a b : Degree) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a + b ≠ 0) :
    ⁅lieBasis a ha, lieBasis b hb⁆ =
      bracketCoefficient (determinant a b) • lieBasis (a + b) hab := by
  apply Subtype.ext
  change twistedMul (basisVector a) (basisVector b) -
    twistedMul (basisVector b) (basisVector a) =
      bracketCoefficient (determinant a b) • basisVector (a + b)
  rw [twistedMul_basis, twistedMul_basis, add_comm b a, determinant_swap a b,
    bracketCoefficient, sub_smul]

theorem basis_mem_of_nonparallel (I : LieIdeal K ZeroConstant) {a b : Degree}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : determinant a b ≠ 0)
    (hmem : lieBasis a ha ∈ I) : lieBasis b hb ∈ I := by
  have heq : a + (b - a) = b := by abel
  have hsum : a + (b - a) ≠ 0 := by rw [heq]; exact hb
  have hdet : determinant a (b - a) = determinant a b := by
    simp only [determinant, Prod.fst_sub, Prod.snd_sub]
    ring
  have hc : b - a ≠ 0 := by
    intro hz
    rw [hz] at hdet
    exact hab (by simpa [determinant] using hdet.symm)
  have hbr := lie_mem_left K ZeroConstant I (lieBasis a ha) (lieBasis (b - a) hc) hmem
  rw [lieBasis_bracket _ _ _ _ hsum, hdet] at hbr
  have hz := bracketCoefficient_ne_zero hab
  have hm := I.smul_mem (bracketCoefficient (determinant a b))⁻¹ hbr
  rw [smul_smul, inv_mul_cancel₀ hz, one_smul] at hm
  have hL : lieBasis (a + (b - a)) hsum = lieBasis b hb :=
    Subtype.ext (congrArg basisVector heq)
  rwa [hL] at hm

theorem diagonal_eigenvector {v a : Degree} (hv : v ≠ 0) (ha : a ≠ 0)
    (hd : determinant v a ≠ 0) :
    ⁅lieBasis (-v) (neg_ne_zero.mpr hv), ⁅lieBasis v hv, lieBasis a ha⁆⁆ =
      -(bracketCoefficient (determinant v a) ^ 2) • lieBasis a ha := by
  have hva : v + a ≠ 0 := by
    intro h
    have h' : a = -v := calc
      a = -v + (v + a) := by abel
      _ = -v := by simp [h]
    apply hd
    rw [h']
    simp [determinant]
    ring
  have heq : -v + (v + a) = a := by abel
  have hsum : -v + (v + a) ≠ 0 := by rw [heq]; exact ha
  have hdet : determinant (-v) (v + a) = -determinant v a := by
    simp [determinant]
    ring
  have hb : lieBasis (-v + (v + a)) hsum = lieBasis a ha :=
    Subtype.ext (congrArg basisVector heq)
  have hc : bracketCoefficient (-determinant v a) = -bracketCoefficient (determinant v a) := by
    simp only [bracketCoefficient, neg_neg, neg_sub]
  rw [lieBasis_bracket _ _ _ _ hva, lie_smul, lieBasis_bracket _ _ _ _ hsum,
    hdet, hb, hc, smul_smul, mul_neg, pow_two]

theorem diagonal_eigenvalue_degree {d : ℤ} (hd : d ≠ 0) :
    (-(bracketCoefficient d ^ 2)).intDegree = 2 * |d| := by
  have hn := bracketCoefficient_ne_zero hd
  rw [RatFunc.intDegree_neg, pow_two, RatFunc.intDegree_mul hn hn,
    bracketCoefficient_degree hd]
  omega

end MO334168
