import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Finite.Basic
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

/-- Use binary recursion even during kernel reduction. -/
theorem npowBinRec_eq_pow {M : Type*} [Monoid M] (n : ℕ) (x : M) :
    npowBinRec n x = x ^ n := by
  induction n with
  | zero => rw [npowBinRec_zero, pow_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

/-- The left coefficient vector is indexed in reverse exponent order. -/
def chirpLeft {R : Type*} [CommRing R] (u : Rˣ) (m : ℕ) (w : ℕ → R) :
    Fin m → R := fun i =>
  w i.rev.val * npowBinRec (i.rev.val * (i.rev.val - 1) / 2) (↑(u⁻¹) : R)

def chirpRight {R : Type*} [CommRing R] (u : Rˣ) (m : ℕ) :
    Fin (2 * m - 1) → R := fun i => npowBinRec (i.val * (i.val - 1) / 2) (u : R)

theorem chirp_left_polynomial {R : Type*} [CommRing R] [DecidableEq R]
    (u : Rˣ) (m : ℕ) (w : ℕ → R) :
    ofFn m (chirpLeft u m w) = ∑ i ∈ range m, monomial (m - 1 - i)
      (w i * (↑(u⁻¹) : R) ^ (i.choose 2)) := by
  rw [ofFn_eq_sum_monomial, ← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ i : Fin m, monomial i.rev.val (chirpLeft u m w i.rev) :=
      (Equiv.sum_comp (Fin.revPerm : Fin m ≃ Fin m) (fun i => monomial i.val (chirpLeft u m w i))).symm
    _ = _ := by simp [chirpLeft, npowBinRec_eq_pow, Nat.choose_two_right, Fin.val_rev, Nat.sub_sub, Nat.add_comm]

/-- A row of the exponent transform is a coefficient of a single
polynomial product, multiplied by an invertible factor. -/
theorem chirp_transform_coeff {R : Type*} [CommRing R] [DecidableEq R]
    (u : Rˣ) (m j : ℕ) (hj : j < m) (w : ℕ → R) :
    let a : R[X] := ∑ i ∈ range m, monomial (m - 1 - i)
      (w i * (↑(u⁻¹) : R) ^ (i.choose 2))
    let b : R[X] := ofFn (2 * m - 1) (chirpRight u m)
    (∑ i ∈ range m, w i * (u : R) ^ (i * j)) =
      (↑(u⁻¹) : R) ^ (j.choose 2) * (a * b).coeff (m - 1 + j) := by
  let a : R[X] := ∑ i ∈ range m, monomial (m - 1 - i)
    (w i * (↑(u⁻¹) : R) ^ (i.choose 2))
  let b : R[X] := ofFn (2 * m - 1) (chirpRight u m)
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
      rw [ofFn_coeff_eq_val_of_lt _ h]
      simp [chirpRight, npowBinRec_eq_pow, Nat.choose_two_right]]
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
    let b : R[X] := ofFn (2 * m - 1) (chirpRight u m)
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

/-- Powers of a generator up to half its order represent the pairs {x,p-x}. -/
theorem prime_chirp_generator (p m g : ℕ) [Fact p.Prime] (hm : 0 < m)
    (hcard : 2 * m + 1 = p) (horder : orderOf (g : ZMod p) = p - 1) :
    let x : ℕ → ℕ := fun i => ((g : ZMod p) ^ i).val
    g.Coprime (p ^ 2) ∧ (∀ i < m, 0 < x i ∧ x i < p) ∧
      (∀ i < m, (x i : ℤ) ≡ (g : ℤ) ^ i [ZMOD (p : ℤ)]) ∧
      Function.Injective (fun a : Fin m × Bool =>
        if a.2 then x a.1.val else p - x a.1.val) := by
  let x : ℕ → ℕ := fun i => ((g : ZMod p) ^ i).val
  have hg : (g : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, orderOf_zero] at horder
    omega
  have hx (i : ℕ) : 0 < x i ∧ x i < p :=
    ⟨Nat.pos_of_ne_zero (fun hz => (pow_ne_zero i hg) ((ZMod.val_eq_zero _).mp hz)),
      ZMod.val_lt _⟩
  have hcast (i : ℕ) : (x i : ZMod p) = (g : ZMod p) ^ i := ZMod.natCast_zmod_val _
  have hreflect (i : ℕ) : ((p - x i : ℕ) : ZMod p) = -((g : ZMod p) ^ i) := by
    rw [Nat.cast_sub (hx i).2.le, ZMod.natCast_self, zero_sub, hcast]
  have hcop := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (fun hd => hg ((ZMod.natCast_eq_zero_iff g p).mpr hd))).symm.pow_right 2
  have hsquare : orderOf ((g : ZMod p) ^ 2) = m := by
    have hlen : p - 1 = 2 * m := by omega
    rw [orderOf_pow_of_dvd (by decide : 2 ≠ 0) (by rw [horder, hlen]; exact dvd_mul_right _ _),
      horder, hlen, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  refine ⟨hcop, fun i _ => hx i, fun i _ => ?_, ?_⟩
  · apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    push_cast
    exact hcast i
  · let y (a : Fin m × Bool) : ℕ := if a.2 then x a.1.val else p - x a.1.val
    change Function.Injective y
    have hy (a : Fin m × Bool) : (y a : ZMod p) ^ 2 = ((g : ZMod p) ^ 2) ^ a.1.val := by
      cases hb : a.2 <;> simp [y, hb, hcast, hreflect, pow_right_comm]
    rintro ⟨a, s⟩ ⟨b, t⟩ hab
    have hpow := congrArg (fun n : ℕ => (n : ZMod p) ^ 2) hab
    rw [hy, hy] at hpow
    have hab' : a = b := by
      apply Fin.ext
      apply pow_injOn_Iio_orderOf (x := (g : ZMod p) ^ 2) _ _ hpow
      · exact show a.val < orderOf ((g : ZMod p) ^ 2) by rw [hsquare]; exact a.isLt
      · exact show b.val < orderOf ((g : ZMod p) ^ 2) by rw [hsquare]; exact b.isLt
    subst b
    cases s <;> cases t <;> simp [y] at hab ⊢
    all_goals have := hx a.val; omega

/-- The scan starts at class 3. Its final row wraps to class 1. -/
theorem admissible_class_has_chirp_exponent (p m t : ℕ) (hm : 0 < m)
    (hcard : 2 * m + 1 = p) (ht : t < p) (hodd : Odd t) :
    ∃ j < m, p * t - 3 ≡ 3 * (p - 1) + 2 * p * j [MOD p * (p - 1)] := by
  obtain ⟨a, ha⟩ := hodd
  cases a with
  | zero =>
    have ht1 : t = 1 := by omega
    refine ⟨m - 1, by omega, ?_⟩
    rw [ht1, mul_one, show 3 * (p - 1) + 2 * p * (m - 1) =
      (p - 3) + p * (p - 1) by
        have hmul := Nat.mul_sub_left_distrib (2 * p) m 1
        have hcard' : p - 1 = 2 * m := by omega
        rw [hmul, hcard', show 2 * p * m = p * (2 * m) by ring, mul_one]
        have hle : 2 * p ≤ p * (2 * m) := by
          calc
            2 * p = p * 2 := by ring
            _ ≤ p * (2 * m) := Nat.mul_le_mul_left _ (by omega)
        omega]
    exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by simp)
  | succ a =>
    refine ⟨a, by omega, ?_⟩
    have ht' : t = 2 * a + 3 := by omega
    have heq : p * t - 3 = 3 * (p - 1) + 2 * p * a := by
      rw [ht', Nat.mul_add, show p * (2 * a) = 2 * p * a by ring]
      omega
    rw [heq]

/-- Replacing an admissible exponent with its scan row preserves the square test. -/
theorem prime_square_moment_eq_of_modEq (p k l : ℕ) [Fact p.Prime]
    (h : k ≡ l [MOD p * (p - 1)]) :
    (∑ i ∈ Ico 1 p, (i : ZMod (p ^ 2)) ^ k) =
      ∑ i ∈ Ico 1 p, (i : ZMod (p ^ 2)) ^ l := by
  let R := ZMod (p ^ 2)
  have hp : p.Prime := Fact.out
  have htot : (p ^ 2).totient = p * (p - 1) := by
    rw [show (2 : ℕ) = 1 + 1 by decide, Nat.totient_prime_pow_succ hp 1, pow_one]
  rw [← htot] at h
  apply sum_congr rfl
  intro i hi
  obtain ⟨hl, hu⟩ := mem_Ico.mp hi
  have hcop : i.Coprime p := (hp.coprime_iff_not_dvd.mpr (fun hd =>
    (not_lt_of_ge (Nat.le_of_dvd (by omega) hd)) hu)).symm
  let u : Rˣ := ZMod.unitOfCoprime i (hcop.pow_right 2)
  have hpow (n : ℕ) : (i : R) ^ n = (i : R) ^ (n % (p ^ 2).totient) := by
    have hu := congrArg Units.val (ZMod.pow_totient u)
    simp only [u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at hu
    conv_lhs => rw [← Nat.mod_add_div n (p ^ 2).totient, pow_add, pow_mul,
      hu, one_pow, mul_one]
  rw [hpow k, hpow l, h]

end OMA.A284760
