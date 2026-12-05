import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace OMA.A284760

open Finset

private theorem mul_add_pow_truncated {R : Type*} [CommRing R] (a b c : R)
    {k l : ℕ} (hl : l ≤ k + 1) (hzero : c * a ^ l = 0) :
    c * (a + b) ^ k = ∑ i ∈ range l, c * (a ^ i * b ^ (k - i) * (k.choose i : R)) := by
  rw [add_pow, mul_sum]
  symm
  apply sum_subset (range_mono hl)
  intro i _ hi
  have hli : l ≤ i := Nat.le_of_not_gt (fun h => hi (mem_range.mpr h))
  have hz : c * a ^ i = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hli
    rw [pow_add, ← mul_assoc, hzero, zero_mul]
  rw [← mul_assoc, ← mul_assoc, hz, zero_mul, zero_mul]

private theorem sum_reflected {R : Type*} [CommRing R] (n k : ℕ) :
    (∑ i ∈ Ico 1 n, ((n : R) - (i : R)) ^ k) = ∑ i ∈ Ico 1 n, (i : R) ^ k := by
  calc
    _ = ∑ i ∈ Ico 1 n, ((n - i : ℕ) : R) ^ k := by
      apply sum_congr rfl
      intro i hi
      rw [Nat.cast_sub (mem_Ico.mp hi).2.le]
    _ = _ := by
      simpa using sum_Ico_reflect (fun j => (j : R) ^ k) 1 (m := n) (n := n) (by omega)

private theorem paired_cubic {R : Type*} [CommRing R]
    (q x : R) {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) (hzero : q ^ 4 = 0) :
    x ^ k + (q - x) ^ k =
      (k : R) * q * x ^ (k - 1) - (k.choose 2 : R) * q ^ 2 * x ^ (k - 2) +
        (k.choose 3 : R) * q ^ 3 * x ^ (k - 3) := by
  obtain ⟨j, hj⟩ := ho
  have ho : Odd k := ⟨j, hj⟩
  have h1 : Even (k - 1) := ⟨j, by omega⟩
  have h2 : Odd (k - 2) := ⟨j - 1, by omega⟩
  have h3 : Even (k - 3) := ⟨j - 1, by omega⟩
  rw [sub_eq_add_neg, ← one_mul ((q + -x) ^ k)]
  rw [mul_add_pow_truncated q (-x) 1 (k := k) (l := 4) (by omega) (by simpa)]
  simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, Nat.sub_zero,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, mul_one, zero_add,
    ho.neg_pow, h1.neg_pow, h2.neg_pow, h3.neg_pow]
  ring

private theorem paired_linear_scaled {R : Type*} [CommRing R]
    (q x : R) {k : ℕ} (hk : 1 ≤ k) (ho : Odd k) (hzero : q ^ 4 = 0) :
    q ^ 2 * (x ^ k + (q - x) ^ k) = (k : R) * q ^ 3 * x ^ (k - 1) := by
  obtain ⟨j, hj⟩ := ho
  have he : Even (k - 1) := ⟨j, by omega⟩
  have ho : Odd k := ⟨j, hj⟩
  have hz : q ^ 2 * q ^ 2 = 0 := by rw [← pow_add]; exact hzero
  rw [mul_add, sub_eq_add_neg, mul_add_pow_truncated q (-x) (q ^ 2) (l := 2) (by omega) hz]
  simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, Nat.sub_zero,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, mul_one, zero_add,
    ho.neg_pow, he.neg_pow]
  ring

def powerSum (R : Type*) [CommRing R] (n k : ℕ) : R :=
  ∑ i ∈ Ico 1 n, (i : R) ^ k

/-- Pair opposite residues twice to remove the remaining odd moment
from the cubic truncation. -/
theorem quartic_pairing {R : Type*} [CommRing R] (n k : ℕ)
    (hk : 3 ≤ k) (ho : Odd k) (hn : (n : R) ^ 4 = 0) :
    4 * powerSum R n k =
      2 * (k : R) * (n : R) * powerSum R n (k - 1) -
        (k.choose 3 : R) * (n : R) ^ 3 * powerSum R n (k - 3) := by
  have hc := sum_congr (s₁ := Ico 1 n) rfl
    (fun i _ => paired_cubic (n : R) (i : R) hk ho hn)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_reflected] at hc
  have hl := sum_congr (s₁ := Ico 1 n) rfl
    (fun i _ => paired_linear_scaled (n : R) (i : R)
      (k := k - 2) (by omega) (by
        obtain ⟨j, hj⟩ := ho
        exact ⟨j - 1, by omega⟩) hn)
  simp only [mul_add, ← mul_sum, sum_add_distrib, sum_reflected,
    show k - 2 - 1 = k - 3 by omega] at hl
  have hab : (k.choose 2 : R) * (↑(k - 2) : R) = 3 * (k.choose 3 : R) := by
    have hnat : k.choose 2 * (k - 2) = 3 * k.choose 3 :=
      (Nat.choose_succ_right_eq k 2).symm.trans (Nat.mul_comm _ _)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using congrArg (fun x : ℕ => (x : R)) hnat
  unfold powerSum
  linear_combination 2 * hc - (k.choose 2 : R) * hl -
    (n : R) ^ 3 * (∑ i ∈ Ico 1 n, (i : R) ^ (k - 3)) * hab

/-- The quartic divisibility test for A284760 is equivalent to the vanishing
of a linear combination of two even moments at any divisor of n^4. -/
theorem quartic_dvd_iff_even_moments (n m : ℕ) (hn : 5 ≤ n) (ho : Odd n)
    (hm : m ∣ n ^ 4) :
    m ∣ (∑ i ∈ Ico 1 n, i ^ (n - 2)) ↔
      2 * (↑(n - 2) : ZMod m) * (n : ZMod m) *
          powerSum (ZMod m) n (n - 3) -
        ((n - 2).choose 3 : ZMod m) * (n : ZMod m) ^ 3 *
          powerSum (ZMod m) n (n - 5) = 0 := by
  have hnzero : (n : ZMod m) ^ 4 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact hm
  have hodd : Odd (n - 2) := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j - 1, by omega⟩
  have hpair := quartic_pairing (R := ZMod m) n (n - 2) (by omega) hodd hnzero
  rw [show n - 2 - 1 = n - 3 by omega, show n - 2 - 3 = n - 5 by omega] at hpair
  rw [← hpair, ← ZMod.natCast_eq_zero_iff]
  push_cast
  change powerSum (ZMod m) n (n - 2) = 0 ↔
    4 * powerSum (ZMod m) n (n - 2) = 0
  have hc : Nat.Coprime 4 m := Nat.Coprime.of_dvd_right hm (ho.coprime_two_left.pow 2 4)
  have hu : IsUnit (4 : ZMod m) := (ZMod.isUnit_iff_coprime 4 _).mpr hc
  exact ⟨fun h => by rw [h, mul_zero], fun h => hu.mul_left_cancel (h.trans (mul_zero _).symm)⟩

private theorem sum_range_blocks {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (q t : ℕ) :
    (∑ i ∈ range (q * t), f i) = ∑ j ∈ range t, ∑ i ∈ range q, f (j * q + i) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, Nat.mul_comm q t]

def rangeMoment (R : Type*) [CommRing R] (q k : ℕ) : R :=
  ∑ i ∈ range q, (i : R) ^ k

theorem powerSum_eq_rangeMoment {R : Type*} [CommRing R] {n k : ℕ}
    (hn : 0 < n) (hk : k ≠ 0) : powerSum R n k = rangeMoment R n k := by
  unfold powerSum rangeMoment
  rw [sum_range_eq_add_Ico _ hn]
  simp [hk]

/-- Decompose a scaled power sum into blocks and keep terms through
quadratic degree in the block shifts. -/
theorem scaled_rangeMoment_blocks {R : Type*} [CommRing R] (q t k : ℕ) (c : R)
    (hk : 2 ≤ k) (hq : c * (q : R) ^ 3 = 0) :
    c * rangeMoment R (q * t) k =
      c * ((t : R) * rangeMoment R q k) +
      c * ((k : R) * (q : R) * rangeMoment R t 1 * rangeMoment R q (k - 1)) +
      c * ((k.choose 2 : R) * (q : R) ^ 2 * rangeMoment R t 2 * rangeMoment R q (k - 2)) := by
  unfold rangeMoment
  rw [sum_range_blocks]
  have hterm (j i : ℕ) : c * (((j * q + i : ℕ) : R)) ^ k =
      c * (i : R) ^ k + c * ((k : R) * (q : R) * (j : R) * (i : R) ^ (k - 1)) +
        c * ((k.choose 2 : R) * (q : R) ^ 2 * (j : R) ^ 2 * (i : R) ^ (k - 2)) := by
    have hz : c * ((j : R) * (q : R)) ^ 3 = 0 := by
      rw [mul_pow, mul_left_comm, hq, mul_zero]
    rw [Nat.cast_add, Nat.cast_mul]
    rw [mul_add_pow_truncated _ _ c (l := 3) (by omega) hz]
    simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, Nat.sub_zero,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, mul_one, zero_add]
    ring
  conv_lhs => simp only [mul_sum, hterm]
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, pow_one, sum_const,
    card_range, nsmul_eq_mul]

private theorem block_indices {R : Type*} [CommRing R] (t : ℕ) :
    3 * (rangeMoment R t 1 + rangeMoment R t 2) = (t : R) ^ 3 - (t : R) := by
  induction t with
  | zero => simp [rangeMoment]
  | succ t ih =>
    simp only [rangeMoment, sum_range_succ, Nat.cast_succ, pow_one] at *
    linear_combination ih

private theorem scaled_odd_moment {R : Type*} [CommRing R] (q k : ℕ)
    (hqpos : 0 < q) (hk : 2 ≤ k) (ho : Odd k) (hq : (q : R) ^ 4 = 0) :
    2 * (q : R) ^ 2 * rangeMoment R q k =
      (k : R) * (q : R) ^ 3 * rangeMoment R q (k - 1) := by
  rw [← powerSum_eq_rangeMoment hqpos (by omega : k ≠ 0),
    ← powerSum_eq_rangeMoment hqpos (by omega : k - 1 ≠ 0)]
  have hs := sum_congr (s₁ := Ico 1 q) rfl
    (fun i _ => paired_linear_scaled (q : R) (i : R) (k := k) (by omega) ho hq)
  simp only [mul_add, sum_add_distrib, ← mul_sum, sum_reflected] at hs
  unfold powerSum
  linear_combination hs

private theorem scaled_constant_moment {R : Type*} [CommRing R] (q t k : ℕ)
    (hk : 2 ≤ k) (hq : (q : R) ^ 4 = 0) :
    (q : R) ^ 3 * rangeMoment R (q * t) k =
      (q : R) ^ 3 * (t : R) * rangeMoment R q k := by
  have hz (i : ℕ) : (q : R) ^ 3 * (q : R) ^ (i + 1) = 0 := by
    rw [← pow_add, show 3 + (i + 1) = 4 + i by omega, pow_add, hq, zero_mul]
  have hs := scaled_rangeMoment_blocks q t k ((q : R) ^ 3) hk (hz 2)
  have hz0 : (q : R) ^ 3 * (q : R) = 0 := by simpa using hz 0
  linear_combination hs + (k : R) * rangeMoment R t 1 * rangeMoment R q (k - 1) * hz0 +
    (k.choose 2 : R) * rangeMoment R t 2 * rangeMoment R q (k - 2) * hz 1

private theorem local_even_moment {R : Type*} [CommRing R] (q t k : ℕ)
    (hqpos : 0 < q) (hk : 5 ≤ k) (ho : Odd k) (hq : (q : R) ^ 4 = 0) :
    6 * (q : R) * rangeMoment R (q * t) (k - 1) =
      6 * (q : R) * (t : R) * rangeMoment R q (k - 1) +
        (↑(k - 1) : R) * (↑(k - 2) : R) * (q : R) ^ 3 *
          ((t : R) ^ 3 - t) * rangeMoment R q (k - 3) := by
  have hblock := scaled_rangeMoment_blocks q t (k - 1) (q : R) (by omega)
    (by simpa only [← pow_succ'] using hq)
  rw [show k - 1 - 1 = k - 2 by omega, show k - 1 - 2 = k - 3 by omega] at hblock
  have hod : Odd (k - 2) := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j - 1, by omega⟩
  have hodd := scaled_odd_moment q (k - 2) hqpos (by omega) hod hq
  rw [show k - 2 - 1 = k - 3 by omega] at hodd
  have hi := block_indices (R := R) t
  have hc : 2 * ((k - 1).choose 2 : R) = (↑(k - 1) : R) * (↑(k - 2) : R) := by
    have hh := Nat.choose_succ_right_eq (k - 1) 1
    rw [Nat.choose_one_right, show k - 1 - 1 = k - 2 by omega, Nat.mul_comm _ (1 + 1)] at hh
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.reduceAdd] using
      congrArg (fun n : ℕ => (n : R)) hh
  linear_combination 6 * hblock + 3 * (↑(k - 1) : R) * rangeMoment R t 1 * hodd +
    3 * (q : R) ^ 3 * rangeMoment R t 2 * rangeMoment R q (k - 3) * hc +
    (↑(k - 1) : R) * (↑(k - 2) : R) * (q : R) ^ 3 * rangeMoment R q (k - 3) * hi

/-- Local quartic pairing identity at q, with n = q t. The integer
factor 6 avoids division in the coefficient ring. -/
theorem local_quartic_pairing {R : Type*} [CommRing R] (q t k : ℕ)
    (hqpos : 0 < q) (htpos : 0 < t) (hk : 5 ≤ k) (ho : Odd k)
    (hq : (q : R) ^ 4 = 0) :
    24 * rangeMoment R (q * t) k =
      6 * (t : R) ^ 2 * (q : R) *
        (2 * (k : R) * rangeMoment R q (k - 1) +
          (k.choose 3 : R) * ((t : R) ^ 2 - 2) * (q : R) ^ 2 * rangeMoment R q (k - 3)) := by
  have hn := Nat.mul_pos hqpos htpos
  have hp := quartic_pairing (R := R) (q * t) k (by omega) ho
    (by rw [Nat.cast_mul, mul_pow, hq, zero_mul])
  rw [powerSum_eq_rangeMoment hn (by omega : k ≠ 0),
    powerSum_eq_rangeMoment hn (by omega : k - 1 ≠ 0),
    powerSum_eq_rangeMoment hn (by omega : k - 3 ≠ 0), Nat.cast_mul] at hp
  have he := local_even_moment q t k hqpos hk ho hq
  have hd := scaled_constant_moment q t (k - 3) (by omega) hq
  have h2 : 2 * (k.choose 2 : R) = (k : R) * (↑(k - 1) : R) := by
    have hh := Nat.choose_succ_right_eq k 1
    rw [Nat.choose_one_right, Nat.mul_comm _ (1 + 1)] at hh
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.reduceAdd] using
      congrArg (fun n : ℕ => (n : R)) hh
  have h3 : 3 * (k.choose 3 : R) = (k.choose 2 : R) * (↑(k - 2) : R) := by
    have hh := Nat.choose_succ_right_eq k 2
    rw [Nat.mul_comm _ (2 + 1)] at hh
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.reduceAdd] using
      congrArg (fun n : ℕ => (n : R)) hh
  have hcoef : (k : R) * (↑(k - 1) : R) * (↑(k - 2) : R) = 6 * (k.choose 3 : R) := by
    linear_combination -(↑(k - 2) : R) * h2 - 2 * h3
  linear_combination 6 * hp + 2 * (k : R) * (t : R) * he -
    6 * (k.choose 3 : R) * (t : R) ^ 3 * hd +
    2 * (q : R) ^ 3 * (t : R) * ((t : R) ^ 3 - t) *
      rangeMoment R q (k - 3) * hcoef

def localEvenBracket (q t k : ℕ) : ℤ :=
  2 * (k : ℤ) * rangeMoment ℤ q (k - 1) +
    (k.choose 3 : ℤ) * ((t : ℤ) ^ 2 - 2) * (q : ℤ) ^ 2 * rangeMoment ℤ q (k - 3)

/-- For a factor q of n coprime to both n/q and 6, test q^4-divisibility
using two moments of length q modulo q^3. -/
theorem local_quartic_dvd_iff (q t k : ℕ)
    (hqpos : 0 < q) (htpos : 0 < t) (hk : 5 ≤ k) (ho : Odd k)
    (hc : Nat.Coprime 24 q) (htq : t.Coprime q) :
    q ^ 4 ∣ (∑ i ∈ Ico 1 (q * t), i ^ k) ↔
      (q : ℤ) ^ 3 ∣ localEvenBracket q t k := by
  let R := ZMod (q ^ 4)
  have hz : (q : R) ^ 4 = 0 := by
    change (q : ZMod (q ^ 4)) ^ 4 = 0
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  have hp := local_quartic_pairing (R := R) q t k hqpos htpos hk ho hz
  have hb : (↑(localEvenBracket q t k) : R) =
      2 * (k : R) * rangeMoment R q (k - 1) +
        (k.choose 3 : R) * ((t : R) ^ 2 - 2) * (q : R) ^ 2 * rangeMoment R q (k - 3) := by
    change Int.castRingHom R (localEvenBracket q t k) = _
    simp only [localEvenBracket, rangeMoment, map_add, map_mul, map_sub, map_pow, map_sum,
      map_natCast, map_ofNat]
  rw [← hb, mul_assoc (6 * (t : R) ^ 2)] at hp
  have hu : IsUnit (24 : R) := (ZMod.isUnit_iff_coprime _ _).mpr (hc.pow_right 4)
  have h6 := Nat.Coprime.of_dvd_left (by decide : 6 ∣ 24) hc
  have hu6 : IsUnit (6 : R) := (ZMod.isUnit_iff_coprime _ _).mpr (h6.pow_right 4)
  have hut : IsUnit (t : R) := (ZMod.isUnit_iff_coprime _ _).mpr (htq.pow_right 4)
  have hs : (q ^ 4 ∣ (∑ i ∈ Ico 1 (q * t), i ^ k)) ↔ rangeMoment R (q * t) k = 0 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    change powerSum R (q * t) k = 0 ↔ _
    rw [powerSum_eq_rangeMoment (Nat.mul_pos hqpos htpos) (by omega : k ≠ 0)]
  have heq : rangeMoment R (q * t) k = 0 ↔
      (q : R) * (↑(localEvenBracket q t k) : R) = 0 := by
    constructor
    · intro h
      rw [h, mul_zero] at hp
      exact (hu6.mul (hut.pow _)).mul_left_cancel (hp.symm.trans (mul_zero _).symm)
    · intro h
      rw [h, mul_zero] at hp
      exact hu.mul_left_cancel (hp.trans (mul_zero _).symm)
  rw [hs, heq]
  change ((q : ℕ) : ZMod (q ^ 4)) * (↑(localEvenBracket q t k) : ZMod (q ^ 4)) = 0 ↔ _
  rw [← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_pow, pow_succ', mul_dvd_mul_iff_left (by positivity : (q : ℤ) ≠ 0)]

/-- A positive complete residue moment over a prime field vanishes
unless the exponent is divisible by the size of the unit group. -/
theorem rangeMoment_prime (p k : ℕ) [Fact p.Prime] (hk : k ≠ 0) :
    rangeMoment (ZMod p) p k = if p - 1 ∣ k then -1 else 0 := by
  classical
  have he (i : Fin p) : ZMod.finEquiv p i = (i.val : ZMod p) := by
    have hv : (ZMod.finEquiv p i).val = i.val := by
      cases p with
      | zero => exact Fin.elim0 i
      | succ _ => rfl
    rw [← hv, ZMod.natCast_zmod_val]
  have hs : rangeMoment (ZMod p) p k = ∑ x : ZMod p, x ^ k := by
    unfold rangeMoment
    rw [← Fin.sum_univ_eq_sum_range (fun i => (i : ZMod p) ^ k)]
    have hh := (ZMod.finEquiv p).toEquiv.sum_comp (fun x : ZMod p => x ^ k)
    change (∑ i : Fin p, (ZMod.finEquiv p i) ^ k) = _ at hh
    simpa only [he] using hh
  rw [hs]
  let e : (ZMod p)ˣ ↪ ZMod p := ⟨fun x => x, Units.val_injective⟩
  have hmap : univ.map e = univ \ {(0 : ZMod p)} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, e] using! isUnit_iff_ne_zero
  rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ, sum_singleton, zero_pow hk, add_zero,
    ← hmap, sum_map]
  simpa [e, ZMod.card] using FiniteField.sum_pow_units (ZMod p) k

end OMA.A284760
