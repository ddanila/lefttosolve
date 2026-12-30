import Mathlib

/-!
Limit comparison for the unitriangular class number.

The definitions and the question below are from Left to Solve, by
@cenyejinxi. The two one-sided targets are from @kkvirani's R1.
Pinned at c380ee027efe6e59f6a1fbffdd0f4bbd2c4534ab.

The only external mathematical input is the estimate in Eren Ercan's
Theorem C (https://doi.org/10.5281/zenodo.25773738). We multiply the
error estimate by q to cover exponent zero without natural subtraction.
No formal proof of that input is asserted here.
-/

namespace OMA.S_unitriangular_conjugacy_class_asymptotics

/-- The upper unitriangular group `UT_n(F)`: the elements of `GL (Fin n) F` that are upper
triangular with every diagonal entry equal to `1`. -/
def UT (n : ℕ) (F : Type) [Field F] : Subgroup (Matrix.GeneralLinearGroup (Fin n) F) where
  carrier := {g | (g : Matrix (Fin n) (Fin n) F).IsUpperTriangular ∧
    ∀ i, (g : Matrix (Fin n) (Fin n) F) i i = 1}
  one_mem' := by
    refine ⟨?_, fun i => ?_⟩
    · rw [Units.val_one]
      exact Matrix.blockTriangular_one
    · rw [Units.val_one, Matrix.one_apply_eq]
  mul_mem' := by
    intro a b ha hb
    obtain ⟨ha, ha'⟩ := ha
    obtain ⟨hb, hb'⟩ := hb
    refine ⟨?_, fun i => ?_⟩
    · rw [Units.val_mul]
      exact ha.mul hb
    · rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [ha' i, hb' i, one_mul]
      · intro k _ hk
        rcases hk.lt_or_gt with h | h
        · rw [ha h, zero_mul]
        · rw [hb h, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ i) h
  inv_mem' := by
    intro a ha
    obtain ⟨ha, ha'⟩ := ha
    have hinv : ((a⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) :
        Matrix (Fin n) (Fin n) F).IsUpperTriangular := by
      rw [Matrix.coe_units_inv]
      exact Matrix.blockTriangular_inv_of_blockTriangular ha
    refine ⟨hinv, fun i => ?_⟩
    have h1 : ((a⁻¹ * a : Matrix.GeneralLinearGroup (Fin n) F) :
        Matrix (Fin n) (Fin n) F) i i = 1 := by
      rw [inv_mul_cancel, Units.val_one, Matrix.one_apply_eq]
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i, ha' i, mul_one] at h1
    · exact h1
    · intro k _ hk
      rcases hk.lt_or_gt with h | h
      · rw [hinv h, zero_mul]
      · rw [ha h, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h

/-- `ν(n) = ⌊n(n+6)/12⌋` (division in `ℕ` rounds down). -/
def nu (n : ℕ) : ℕ := n * (n + 6) / 12

/-- `K_n = n / gcd(n, 6)` for `n ≠ 7`, and `K_7 = 8` (Theorem 1.3 of the source). -/
def K (n : ℕ) : ℕ := if n = 7 then 8 else n / Nat.gcd n 6

def Claim : Prop :=
    ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ,
      ∀ (F : Type) [Field F] [Fintype F], Q ≤ Fintype.card F →
        |(Nat.card (ConjClasses (UT n F)) : ℝ) / ((K n : ℝ) * (Fintype.card F : ℝ) ^ nu n) - 1|
          < ε

end OMA.S_unitriangular_conjugacy_class_asymptotics

namespace OMA.R_unitriangular_conjugacy_class_asymptotics_R1

open OMA.S_unitriangular_conjugacy_class_asymptotics

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ,
    ∀ (F : Type) [Field F] [Fintype F], Q ≤ Fintype.card F →
      (Nat.card (ConjClasses (UT n F)) : ℝ) ≤
        (1 + ε) * ((K n : ℝ) * (Fintype.card F : ℝ) ^ nu n)

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ,
    ∀ (F : Type) [Field F] [Fintype F], Q ≤ Fintype.card F →
      (1 - ε) * ((K n : ℝ) * (Fintype.card F : ℝ) ^ nu n) ≤
        (Nat.card (ConjClasses (UT n F)) : ℝ)

end OMA.R_unitriangular_conjugacy_class_asymptotics_R1

namespace UnitriangularCheck

open OMA.S_unitriangular_conjugacy_class_asymptotics
open OMA.R_unitriangular_conjugacy_class_asymptotics_R1

/-- Uniform in the field and characteristic once n is fixed. -/
def TheoremC : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, 0 ≤ C ∧ ∃ q₀ : ℕ,
    ∀ (F : Type) [Field F] [Fintype F], q₀ ≤ Fintype.card F →
      let q := (Fintype.card F : ℝ)
      q * |(Nat.card (ConjClasses (UT n F)) : ℝ) - K n * q ^ nu n| ≤ C * q ^ nu n

theorem coeff_pos {n : ℕ} (hn : 1 ≤ n) : 0 < K n := by
  unfold K
  split
  · norm_num
  · exact Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n 6))
      (Nat.gcd_pos_of_pos_right n (by decide))

theorem error {x q k C ε : ℝ} {a : ℕ}
    (hq : 0 < q) (hk : 1 ≤ k) (hε : 0 < ε) (hc : C / ε < q)
    (bound : q * |x - k * q ^ a| ≤ C * q ^ a) :
    |x / (k * q ^ a) - 1| < ε := by
  have hp : 0 < q ^ a := pow_pos hq a
  have hd : 0 < k * q ^ a := mul_pos (by linarith) hp
  have e : C < q * ε := (div_lt_iff₀ hε).mp hc
  rw [div_sub_one hd.ne', abs_div, abs_of_pos hd, div_lt_iff₀ hd]
  apply lt_of_mul_lt_mul_left _ hq.le
  calc
    _ ≤ C * q ^ a := bound
    _ < q * ε * q ^ a := mul_lt_mul_of_pos_right e hp
    _ ≤ q * ε * (k * q ^ a) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hp.le hk) (by positivity)
    _ = _ := by ring

theorem fromEstimate (h : TheoremC) : Claim := by
  intro n hn ε hε
  obtain ⟨C, _, q₀, hC⟩ := h n hn
  obtain ⟨m, hm⟩ := exists_nat_gt (C / ε)
  refine ⟨max q₀ m, fun F _ _ hq => ?_⟩
  have hr : C / ε < (Fintype.card F : ℝ) := hm.trans_le
    (Nat.cast_le.mpr ((le_max_right q₀ m).trans hq))
  have hk : (1 : ℝ) ≤ K n := by exact_mod_cast (show 1 ≤ K n from coeff_pos hn)
  exact error (by exact_mod_cast Fintype.card_pos) hk hε hr
    (hC F ((le_max_left q₀ m).trans hq))

theorem both (h : TheoremC) : H1 ∧ H2 := by
  have bounds : ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ,
      ∀ (F : Type) [Field F] [Fintype F], Q ≤ Fintype.card F →
        let D := (K n : ℝ) * (Fintype.card F : ℝ) ^ nu n
        (1 - ε) * D ≤ (Nat.card (ConjClasses (UT n F)) : ℝ) ∧
        (Nat.card (ConjClasses (UT n F)) : ℝ) ≤ (1 + ε) * D := by
    intro n hn ε hε
    obtain ⟨Q,hQ⟩ := fromEstimate h n hn ε hε
    refine ⟨Q, fun F _ _ hf => ?_⟩
    have hk : (0 : ℝ) < K n := by exact_mod_cast coeff_pos hn
    have hd : 0 < (K n : ℝ) * (Fintype.card F : ℝ) ^ nu n := by positivity
    obtain ⟨lo, hi⟩ := abs_lt.mp (hQ F hf)
    exact ⟨(le_div_iff₀ hd).mp (by linarith), (div_le_iff₀ hd).mp (by linarith)⟩
  constructor
  · intro n hn ε hε
    obtain ⟨Q, hQ⟩ := bounds n hn ε hε
    exact ⟨Q, fun F _ _ hF => (hQ F hF).2⟩
  · intro n hn ε hε
    obtain ⟨Q, hQ⟩ := bounds n hn ε hε
    exact ⟨Q, fun F _ _ hF => (hQ F hF).1⟩

example : nu 1 = 0 ∧ K 1 = 1 ∧ nu 7 = 7 ∧ K 7 = 8 := by decide

end UnitriangularCheck

#print axioms UnitriangularCheck.fromEstimate
#print axioms UnitriangularCheck.both
