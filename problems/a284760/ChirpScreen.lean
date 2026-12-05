import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.Ring

namespace OMA.A284760

open Finset Polynomial

private theorem choose_two_add (i j : ℕ) :
    (i + j).choose 2 = i.choose 2 + j.choose 2 + i * j := by
  rw [Nat.add_choose_eq, Finset.Nat.antidiagonal_eq_map, Finset.sum_map]
  change (∑ k ∈ range 3, i.choose k * j.choose (2 - k)) = _
  simp [sum_range_succ]
  omega

private theorem inv_pow_mul_pow_eq_one {R : Type*} [CommRing R] (u : Rˣ) (k : ℕ) :
    (↑(u⁻¹) : R) ^ k * (u : R) ^ k = 1 := by
  rw [← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]

/-- A row of the exponent transform is a coefficient of a single
polynomial product, multiplied by an invertible factor. -/
theorem chirp_transform_coeff {R : Type*} [CommRing R] [DecidableEq R]
    (u : Rˣ) (m j : ℕ) (hj : j < m) (w : ℕ → R) :
    let a : R[X] := ∑ i ∈ range m, monomial (m - 1 - i)
      (w i * (↑(u⁻¹) : R) ^ (i.choose 2))
    let b : R[X] := ofFn (2 * m - 1) (fun i => (u : R) ^ (i.val.choose 2))
    (∑ i ∈ range m, w i * (u : R) ^ (i * j)) =
      (↑(u⁻¹) : R) ^ (j.choose 2) * (a * b).coeff (m - 1 + j) := by
  let a : R[X] := ∑ i ∈ range m, monomial (m - 1 - i)
    (w i * (↑(u⁻¹) : R) ^ (i.choose 2))
  let b : R[X] := ofFn (2 * m - 1) (fun i => (u : R) ^ (i.val.choose 2))
  change _ = _ * (a * b).coeff (m - 1 + j)
  have hc : (a * b).coeff (m - 1 + j) =
      ∑ i ∈ range m, w i * (↑(u⁻¹) : R) ^ (i.choose 2) * (u : R) ^ ((i + j).choose 2) := by
    rw [show a * b = ∑ i ∈ range m, monomial (m - 1 - i)
      (w i * (↑(u⁻¹) : R) ^ (i.choose 2)) * b by unfold a; rw [sum_mul],
      Polynomial.finsetSum_coeff]
    apply sum_congr rfl
    intro i hi
    have hil := mem_range.mp hi
    rw [show m - 1 + j = i + j + (m - 1 - i) by omega, coeff_monomial_mul]
    rw [show b.coeff (i + j) = (u : R) ^ ((i + j).choose 2) by
      have h : i + j < 2 * m - 1 := by omega
      unfold b
      exact ofFn_coeff_eq_val_of_lt _ h]
  rw [hc, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [choose_two_add, pow_add, pow_add]
  calc
    _ = w i * ((↑(u⁻¹) : R) ^ (i.choose 2) * (u : R) ^ (i.choose 2)) *
        ((↑(u⁻¹) : R) ^ (j.choose 2) * (u : R) ^ (j.choose 2)) *
        (u : R) ^ (i * j) := by rw [inv_pow_mul_pow_eq_one, inv_pow_mul_pow_eq_one, mul_one, mul_one]
    _ = _ := by ring

private theorem cast_pow_mul_eq_of_modEq (p : ℕ) (a b : ℤ)
    (h : a ≡ b [ZMOD (p : ℤ)]) (k : ℕ) :
    (a : ZMod (p ^ 2)) ^ (p * k) = (b : ZMod (p ^ 2)) ^ (p * k) := by
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp h
  have hb : b = a + (p : ℤ) * c := by omega
  have hd := sq_dvd_add_pow_sub_sub ((p : ℤ) * c) a (p * k)
  have he : (p : ℤ) ^ 2 ∣ b ^ (p * k) - a ^ (p * k) := by
    have hfirst : (p : ℤ) ^ 2 ∣
        b ^ (p * k) - a ^ (p * k - 1) * ((p : ℤ) * c) * (p * k : ℕ) -
          a ^ (p * k) := by
      rw [hb]
      exact (pow_dvd_pow_of_dvd (dvd_mul_right (p : ℤ) c) 2).trans hd
    have hlinear : (p : ℤ) ^ 2 ∣
        a ^ (p * k - 1) * ((p : ℤ) * c) * (p * k : ℕ) := by
      refine ⟨a ^ (p * k - 1) * c * (k : ℤ), ?_⟩
      push_cast
      ring
    have hsum := dvd_add hfirst hlinear
    rwa [show b ^ (p * k) - a ^ (p * k - 1) * ((p : ℤ) * c) * (p * k : ℕ) -
        a ^ (p * k) + a ^ (p * k - 1) * ((p : ℤ) * c) * (p * k : ℕ) =
        b ^ (p * k) - a ^ (p * k) by ring] at hsum
  rw [← Int.cast_pow, ← Int.cast_pow, ZMod.intCast_eq_intCast_iff_dvd_sub]
  simpa using he

/-- One paired weight produces the two corresponding terms of the prime moment.
The generator is represented by an integer coprime to the modulus. -/
theorem paired_prime_chirp_term (p x i j r : ℕ) (hx : x ≤ p) (g : ℤ)
    (h : (x : ℤ) ≡ g ^ i [ZMOD (p : ℤ)]) :
    let R := ZMod (p ^ 2)
    (x : R) ^ (r + 2 * p * j) + ((p - x : ℕ) : R) ^ (r + 2 * p * j) =
      ((x : R) ^ r + ((p - x : ℕ) : R) ^ r) * ((g : R) ^ (2 * p)) ^ (i * j) := by
  let R := ZMod (p ^ 2)
  change (x : R) ^ _ + ((p - x : ℕ) : R) ^ _ = _
  have hneg : ((p - x : ℕ) : ℤ) ≡ -(g ^ i) [ZMOD (p : ℤ)] := by
    rw [Int.natCast_sub hx]
    have hz : (p : ℤ) ≡ 0 [ZMOD (p : ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
    simpa using hz.sub h
  have hpow (z : ℤ) :
      ((z ^ i : ℤ) : R) ^ (p * (2 * j)) = ((z : R) ^ (2 * p)) ^ (i * j) := by
    simp only [Int.cast_pow, ← pow_mul]
    congr 1
    ring
  have hpos' := cast_pow_mul_eq_of_modEq p _ _ h (2 * j)
  have hneg' := cast_pow_mul_eq_of_modEq p _ _ hneg (2 * j)
  have hn : ((-(g ^ i) : ℤ) : R) ^ (p * (2 * j)) = ((g : R) ^ (2 * p)) ^ (i * j) := by
    rw [show p * (2 * j) = 2 * (p * j) by ring, pow_mul, Int.cast_neg, neg_sq, ← pow_mul,
      show 2 * (p * j) = p * (2 * j) by ring]
    exact hpow g
  simp only [Int.cast_natCast] at hpos' hneg'
  rw [show 2 * p * j = p * (2 * j) by ring, pow_add, pow_add, hpos', hneg', hpow, hn,
    add_mul]

/-- Distinct paired representatives of the right cardinality cover exactly the
nonzero residue interval, so a separate surjectivity check is unnecessary. -/
theorem sum_paired_residues {R : Type*} [AddCommMonoid R] (p m : ℕ)
    (hcard : 2 * m + 1 = p) (x : ℕ → ℕ)
    (hx : ∀ i < m, 0 < x i ∧ x i < p)
    (hinj : Function.Injective (fun a : Fin m × Bool =>
      if a.2 then x a.1.val else p - x a.1.val)) (f : ℕ → R) :
    (∑ i ∈ range m, (f (x i) + f (p - x i))) = ∑ i ∈ Ico 1 p, f i := by
  let y (a : Fin m × Bool) : ℕ := if a.2 then x a.1.val else p - x a.1.val
  have hy (a : Fin m × Bool) : 0 < y a ∧ y a < p := by
    obtain ⟨hl, hh⟩ := hx a.1.val a.1.isLt
    cases hb : a.2 <;> simp only [y, hb, Bool.false_eq_true, if_false, if_true] <;> omega
  let z (a : Fin m × Bool) : Fin (p - 1) := ⟨y a - 1, by have := hy a; omega⟩
  have hz (a : Fin m × Bool) : 1 + (z a).val = y a := by
    have := hy a
    change 1 + (y a - 1) = y a
    omega
  have hbij : Function.Bijective z := by
    apply (Fintype.bijective_iff_injective_and_card z).mpr
    constructor
    · intro a b hab
      apply hinj
      change y a = y b
      rw [← hz a, ← hz b, hab]
    · simp
      omega
  let e := Equiv.ofBijective z hbij
  calc
    _ = ∑ a : Fin m × Bool, f (y a) := by
      rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
      simp [y]
    _ = ∑ a : Fin m × Bool, f (1 + (e a).val) := by
      apply Fintype.sum_congr
      intro a
      rw [show (e a).val = (z a).val from rfl, hz]
    _ = ∑ i ∈ Ico 1 p, f i := by
      rw [e.sum_comp (fun b => f (1 + b.val)), Fin.sum_univ_eq_sum_range (fun i => f (1 + i)),
        sum_Ico_eq_sum_range]

/-- The full nonzero-residue moment vanishes modulo p² precisely when the test coefficient does. -/
theorem prime_chirp_coeff_eq_zero (p m j r g : ℕ) (hj : j < m)
    (hg : g.Coprime (p ^ 2)) (x : ℕ → ℕ)
    (hcard : 2 * m + 1 = p) (hx : ∀ i < m, 0 < x i ∧ x i < p)
    (hinj : Function.Injective (fun a : Fin m × Bool =>
      if a.2 then x a.1.val else p - x a.1.val))
    (hgen : ∀ i < m, (x i : ℤ) ≡ (g : ℤ) ^ i [ZMOD (p : ℤ)]) :
    let R := ZMod (p ^ 2)
    let u : Rˣ := ZMod.unitOfCoprime g hg ^ (2 * p)
    let w : ℕ → R := fun i => (x i : R) ^ r + ((p - x i : ℕ) : R) ^ r
    let a : R[X] := ∑ i ∈ range m, monomial (m - 1 - i)
      (w i * (↑(u⁻¹) : R) ^ (i.choose 2))
    let b : R[X] := ofFn (2 * m - 1) (fun i => (u : R) ^ (i.val.choose 2))
    (∑ i ∈ Ico 1 p, (i : R) ^ (r + 2 * p * j)) = 0 ↔
      (a * b).coeff (m - 1 + j) = 0 := by
  dsimp only
  let R := ZMod (p ^ 2)
  let u : Rˣ := ZMod.unitOfCoprime g hg ^ (2 * p)
  let w : ℕ → R := fun i => (x i : R) ^ r + ((p - x i : ℕ) : R) ^ r
  have hsum : (∑ i ∈ range m, ((x i : R) ^ (r + 2 * p * j) +
      ((p - x i : ℕ) : R) ^ (r + 2 * p * j))) =
      ∑ i ∈ range m, w i * (u : R) ^ (i * j) := by
    apply sum_congr rfl
    intro i hi
    have hlt := mem_range.mp hi
    simpa only [w, u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Int.cast_natCast] using
      paired_prime_chirp_term p (x i) i j r (hx i hlt).2.le (g : ℤ) (hgen i hlt)
  rw [← sum_paired_residues p m hcard x hx hinj (fun i => (i : R) ^ (r + 2 * p * j)),
    hsum, chirp_transform_coeff u m j hj w]
  exact ((u⁻¹ ^ (j.choose 2)).isUnit).mul_right_eq_zero

end OMA.A284760
