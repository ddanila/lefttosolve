import Mathlib.NumberTheory.Bernoulli
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Squarefree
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

/-- Binomial expansion of a complete power sum in residue blocks,
truncated when a power of the block length vanishes. -/
theorem rangeMoment_blocks_truncated {R : Type*} [CommRing R] (q t k l : ℕ)
    (hl : l ≤ k + 1) (hq : (q : R) ^ l = 0) :
    rangeMoment R (q * t) k =
      ∑ a ∈ range l, (k.choose a : R) * (q : R) ^ a *
        rangeMoment R t a * rangeMoment R q (k - a) := by
  unfold rangeMoment
  rw [sum_range_blocks]
  have hterm (j i : ℕ) :
      (((j * q + i : ℕ) : R)) ^ k =
        ∑ a ∈ range l, (k.choose a : R) * (q : R) ^ a *
          (j : R) ^ a * (i : R) ^ (k - a) := by
    have hz : (1 : R) * ((j : R) * (q : R)) ^ l = 0 := by
      rw [mul_pow, hq, mul_zero, mul_zero]
    rw [Nat.cast_add, Nat.cast_mul, ← one_mul (((j : R) * (q : R) + (i : R)) ^ k),
      mul_add_pow_truncated _ _ 1 hl hz]
    apply sum_congr rfl
    intro a _
    rw [one_mul, mul_pow]
    ring
  simp only [hterm]
  conv_lhs =>
    enter [2, j]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp only [← mul_sum, ← sum_mul]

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

private theorem map_rangeMoment {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (n k : ℕ) : f (rangeMoment R n k) = rangeMoment S n k := by
  simp [rangeMoment, map_sum]

private theorem prime_dvd_rangeMoment (p k : ℕ) [Fact p.Prime] (hk : k ≠ 0)
    (hdiv : ¬ p - 1 ∣ k) : (p : ℤ) ∣ rangeMoment ℤ p k := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change Int.castRingHom (ZMod p) (rangeMoment ℤ p k) = 0
  rw [map_rangeMoment, rangeMoment_prime p k hk, if_neg hdiv]

/-- One step in the lift from a complete residue block of length p^(a+1)
to one of length p^(a+2), without restricting the parity of the exponent. -/
theorem rangeMoment_primePow_step (p a k : ℕ) [Fact p.Prime]
    (hp : 3 ≤ p) (hk : 2 ≤ k) :
    (p : ℤ) ^ (a + 2) ∣
      rangeMoment ℤ (p ^ (a + 2)) k - (p : ℤ) * rangeMoment ℤ (p ^ (a + 1)) k := by
  let q := p ^ (a + 1)
  let R := ZMod (p ^ (a + 2))
  have hqprod : q * p = p ^ (a + 2) := (pow_succ p (a + 1)).symm
  have hq2 : (q : R) ^ 2 = 0 := by
    change (↑(p ^ (a + 1)) : ZMod (p ^ (a + 2))) ^ 2 = 0
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, ← pow_mul]
    exact pow_dvd_pow p (by omega)
  have hq3 : (q : R) ^ 3 = 0 := by rw [pow_succ _ 2, hq2, zero_mul]
  have hlin : (p : ℤ) ∣ rangeMoment ℤ p 1 :=
    prime_dvd_rangeMoment p 1 (by decide) (fun h => by
      have hh := Nat.le_of_dvd Nat.zero_lt_one h
      omega)
  obtain ⟨z, hz⟩ := hlin
  have hlinzero : (q : R) * rangeMoment R p 1 = 0 := by
    have hc := congrArg (Int.castRingHom R) hz
    simp only [map_rangeMoment, map_mul, map_natCast] at hc
    rw [hc, ← mul_assoc, ← Nat.cast_mul, hqprod]
    change (↑(p ^ (a + 2)) : ZMod (p ^ (a + 2))) * _ = 0
    rw [ZMod.natCast_self, zero_mul]
  have hstep := scaled_rangeMoment_blocks q p k (1 : R) hk (by simpa using hq3)
  simp only [one_mul, hq2, mul_zero, zero_mul, add_zero, hqprod] at hstep
  have hstep' : rangeMoment R (p ^ (a + 2)) k =
      (p : R) * rangeMoment R (p ^ (a + 1)) k := by
    change rangeMoment R (p ^ (a + 2)) k = (p : R) * rangeMoment R q k
    linear_combination hstep + (k : R) * rangeMoment R q (k - 1) * hlinzero
  rw [← Nat.cast_pow]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change Int.castRingHom R _ = 0
  simp only [map_sub, map_mul, map_rangeMoment, map_natCast, sub_eq_zero]
  exact hstep'

/-- A complete moment modulo a prime power is the prime moment times
the number of lifts, at the same precision as that prime power. -/
theorem rangeMoment_primePow_congr (p a k : ℕ) [Fact p.Prime]
    (hp : 3 ≤ p) (hk : 2 ≤ k) :
    (p : ℤ) ^ (a + 1) ∣
      rangeMoment ℤ (p ^ (a + 1)) k - (p : ℤ) ^ a * rangeMoment ℤ p k := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hstep := rangeMoment_primePow_step p a k hp hk
    have hmul := mul_dvd_mul_left (p : ℤ) ih
    rw [← pow_succ'] at hmul
    convert dvd_add hstep hmul using 1 <;> first | rfl | rw [pow_succ']; ring

/-- The nonexceptional moments vanish modulo the full prime power. -/
theorem primePow_dvd_rangeMoment (p a k : ℕ) [Fact p.Prime]
    (hp : 3 ≤ p) (hk : 2 ≤ k) (hdiv : ¬ p - 1 ∣ k) :
    (p : ℤ) ^ (a + 1) ∣ rangeMoment ℤ (p ^ (a + 1)) k := by
  have hbase := prime_dvd_rangeMoment p k (by omega) hdiv
  have hmul := mul_dvd_mul_left ((p : ℤ) ^ a) hbase
  rw [← pow_succ] at hmul
  have hh := dvd_add (rangeMoment_primePow_congr p a k hp hk) hmul
  rwa [sub_add_cancel] at hh

/-- Away from the exceptional lower exponents, the local criterion
requires only the upper even moment, at precision q^3 for q = p^(a+1). -/
theorem local_quartic_dvd_iff_upper_moment (p a t k : ℕ) [Fact p.Prime]
    (hp : 3 ≤ p) (ht : 0 < t) (hk : 5 ≤ k) (ho : Odd k)
    (h24 : Nat.Coprime 24 p) (htp : t.Coprime p)
    (hkp : (2 * k).Coprime p) (hexp : ¬ p - 1 ∣ k - 3) :
    let q := p ^ (a + 1)
    q ^ 4 ∣ (∑ i ∈ Ico 1 (q * t), i ^ k) ↔
      (q : ℤ) ^ 3 ∣ rangeMoment ℤ q (k - 1) := by
  let q := p ^ (a + 1)
  change q ^ 4 ∣ _ ↔ _
  have hq : 0 < q := pow_pos (by omega) _
  rw [local_quartic_dvd_iff q t k hq ht hk ho (h24.pow_right _) (htp.pow_right _)]
  have hd : (q : ℤ) ∣ rangeMoment ℤ q (k - 3) := by
    simpa only [q, Nat.cast_pow] using
      primePow_dvd_rangeMoment p a (k - 3) hp (by omega) hexp
  have hc : (q : ℤ) ^ 3 ∣
      (k.choose 3 : ℤ) * ((t : ℤ) ^ 2 - 2) * (q : ℤ) ^ 2 * rangeMoment ℤ q (k - 3) := by
    obtain ⟨z, hz⟩ := hd
    refine ⟨(k.choose 3 : ℤ) * ((t : ℤ) ^ 2 - 2) * z, ?_⟩
    rw [hz]
    ring
  unfold localEvenBracket
  rw [Int.dvd_add_left hc]
  simp only [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  let R := ZMod (q ^ 3)
  change Int.castRingHom R (2 * (k : ℤ) * rangeMoment ℤ q (k - 1)) = 0 ↔
    Int.castRingHom R (rangeMoment ℤ q (k - 1)) = 0
  simp only [map_mul, map_natCast, map_ofNat, map_rangeMoment]
  have hu : IsUnit (↑(2 * k : ℕ) : R) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((hkp.pow_right (a + 1)).pow_right 3)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hu
  exact ⟨fun h => hu.mul_left_cancel (h.trans (mul_zero _).symm), fun h => by rw [h, mul_zero]⟩

/-- The linear pairing formula for a positive odd exponent, in any
coefficient ring where the square of the block length vanishes. -/
theorem odd_rangeMoment_linear {R : Type*} [CommRing R] (q k : ℕ)
    (hqpos : 0 < q) (hk : 3 ≤ k) (ho : Odd k) (hq : (q : R) ^ 2 = 0) :
    2 * rangeMoment R q k = (k : R) * (q : R) * rangeMoment R q (k - 1) := by
  obtain ⟨j, hj⟩ := ho
  have he : Even (k - 1) := ⟨j, by omega⟩
  have ho : Odd k := ⟨j, hj⟩
  have hterm (x : R) : x ^ k + ((q : R) - x) ^ k =
      (k : R) * (q : R) * x ^ (k - 1) := by
    rw [sub_eq_add_neg, ← one_mul (((q : R) + -x) ^ k)]
    rw [mul_add_pow_truncated _ _ 1 (l := 2) (by omega) (by simpa)]
    simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, Nat.sub_zero,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, mul_one, zero_add,
      ho.neg_pow, he.neg_pow]
    ring
  rw [← powerSum_eq_rangeMoment hqpos (by omega : k ≠ 0),
    ← powerSum_eq_rangeMoment hqpos (by omega : k - 1 ≠ 0)]
  have hs := sum_congr (s₁ := Ico 1 q) rfl (fun i _ => hterm (i : R))
  simp only [sum_add_distrib, ← mul_sum, sum_reflected] at hs
  unfold powerSum
  linear_combination hs

/-- A nonexceptional lower even moment forces one additional factor
of the block length in the odd moment. -/
theorem square_dvd_odd_rangeMoment (q k : ℕ) (hq : 0 < q)
    (hqodd : Odd q) (hk : 3 ≤ k) (hodd : Odd k)
    (he : (q : ℤ) ∣ rangeMoment ℤ q (k - 1)) :
    (q : ℤ) ^ 2 ∣ rangeMoment ℤ q k := by
  let R := ZMod (q ^ 2)
  have hz : (q : R) ^ 2 = 0 := by
    change (q : ZMod (q ^ 2)) ^ 2 = 0
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  obtain ⟨z, hz'⟩ := he
  have heq := congrArg (Int.castRingHom R) hz'
  simp only [map_rangeMoment, map_mul, map_natCast] at heq
  have hpair := odd_rangeMoment_linear (R := R) q k hq hk hodd hz
  have hmul : 2 * rangeMoment R q k = 0 := by
    rw [hpair, heq]
    linear_combination (k : R) * (z : R) * hz
  have hu : IsUnit (2 : R) :=
    (ZMod.isUnit_iff_coprime 2 _).mpr (hqodd.coprime_two_left.pow_right 2)
  rw [← Nat.cast_pow]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change Int.castRingHom R (rangeMoment ℤ q k) = 0
  rw [map_rangeMoment]
  exact hu.mul_left_cancel (hmul.trans (mul_zero _).symm)

private theorem rangeMoment_blocks_cubic {R : Type*} [CommRing R] (q t k : ℕ)
    (hk : 3 ≤ k) (hq : (q : R) ^ 4 = 0) :
    rangeMoment R (q * t) k =
      (t : R) * rangeMoment R q k +
      (k : R) * (q : R) * rangeMoment R t 1 * rangeMoment R q (k - 1) +
      (k.choose 2 : R) * (q : R) ^ 2 * rangeMoment R t 2 * rangeMoment R q (k - 2) +
      (k.choose 3 : R) * (q : R) ^ 3 * rangeMoment R t 3 * rangeMoment R q (k - 3) := by
  unfold rangeMoment
  rw [sum_range_blocks]
  have hterm (j i : ℕ) : (((j * q + i : ℕ) : R)) ^ k =
      (i : R) ^ k + (k : R) * (q : R) * (j : R) * (i : R) ^ (k - 1) +
        (k.choose 2 : R) * (q : R) ^ 2 * (j : R) ^ 2 * (i : R) ^ (k - 2) +
        (k.choose 3 : R) * (q : R) ^ 3 * (j : R) ^ 3 * (i : R) ^ (k - 3) := by
    have hz : ((j : R) * (q : R)) ^ 4 = 0 := by rw [mul_pow, hq, mul_zero]
    rw [Nat.cast_add, Nat.cast_mul, ← one_mul (((j : R) * (q : R) + (i : R)) ^ k)]
    rw [mul_add_pow_truncated _ _ 1 (l := 4) (by omega) (by simpa)]
    simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, Nat.sub_zero,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, mul_one, zero_add]
    ring
  simp only [hterm, sum_add_distrib, ← mul_sum, ← sum_mul, pow_one, sum_const,
    card_range, nsmul_eq_mul]

private theorem rangeMoment_primePow_step_sharp_to (p a k m : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hk : 4 ≤ k) (he : Even k) (hexp : ¬ p - 1 ∣ k - 2)
    (h4 : m ≤ (a + 1) * 4) (h3bound : m ≤ (a + 1) * 3 + 1) :
    (p : ℤ) ^ m ∣
      rangeMoment ℤ (p ^ (a + 2)) k - (p : ℤ) * rangeMoment ℤ (p ^ (a + 1)) k := by
  let q := p ^ (a + 1)
  let R := ZMod (p ^ m)
  have hqprod : q * p = p ^ (a + 2) := (pow_succ p (a + 1)).symm
  have hq : 0 < q := pow_pos (by omega) _
  have hqodd : Odd q := ((Fact.out : p.Prime).odd_of_ne_two (by omega)).pow
  have hq4 : (q : R) ^ 4 = 0 := by
    change (↑(p ^ (a + 1)) : ZMod (p ^ m)) ^ 4 = 0
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, ← pow_mul]
    exact pow_dvd_pow p h4
  have hlower : (q : ℤ) ∣ rangeMoment ℤ q (k - 2) := by
    simpa only [q, Nat.cast_pow] using
      primePow_dvd_rangeMoment p a (k - 2) (by omega) (by omega) hexp
  have hodd : Odd (k - 1) := by
    obtain ⟨j, hj⟩ := he
    exact ⟨j - 1, by omega⟩
  have hmid : (q : ℤ) ^ 2 ∣ rangeMoment ℤ q (k - 1) :=
    square_dvd_odd_rangeMoment q (k - 1) hq hqodd (by omega) hodd
      (by rwa [show k - 1 - 1 = k - 2 by omega])
  have hind (i : ℕ) (hi : 0 < i) (hi' : i ≤ 3) : (p : ℤ) ∣ rangeMoment ℤ p i :=
    prime_dvd_rangeMoment p i hi.ne' (fun h => by
      have hh := Nat.le_of_dvd hi h
      omega)
  have hn : (↑(p ^ m) : ℤ) ∣ (p : ℤ) * (q : ℤ) ^ 3 := by
    simp only [q, Nat.cast_pow, ← pow_mul, ← pow_succ']
    exact pow_dvd_pow (p : ℤ) h3bound
  have vanish (x : ℤ) (hx : (p : ℤ) * (q : ℤ) ^ 3 ∣ x) : Int.castRingHom R x = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hn.trans hx)
  have h1 := vanish ((k : ℤ) * (q : ℤ) * rangeMoment ℤ p 1 * rangeMoment ℤ q (k - 1)) (by
    obtain ⟨u, hu⟩ := hind 1 (by decide) (by decide)
    obtain ⟨v, hv⟩ := hmid
    refine ⟨(k : ℤ) * u * v, ?_⟩
    rw [hu, hv]
    ring)
  have h2 := vanish ((k.choose 2 : ℤ) * (q : ℤ) ^ 2 *
      rangeMoment ℤ p 2 * rangeMoment ℤ q (k - 2)) (by
    obtain ⟨u, hu⟩ := hind 2 (by decide) (by decide)
    obtain ⟨v, hv⟩ := hlower
    refine ⟨(k.choose 2 : ℤ) * u * v, ?_⟩
    rw [hu, hv]
    ring)
  have h3 := vanish ((k.choose 3 : ℤ) * (q : ℤ) ^ 3 *
      rangeMoment ℤ p 3 * rangeMoment ℤ q (k - 3)) (by
    obtain ⟨u, hu⟩ := hind 3 (by decide) (by decide)
    refine ⟨(k.choose 3 : ℤ) * u * rangeMoment ℤ q (k - 3), ?_⟩
    rw [hu]
    ring)
  simp only [map_mul, map_pow, map_natCast, map_rangeMoment] at h1 h2 h3
  have hstep := rangeMoment_blocks_cubic q p k (by omega) hq4
  rw [h1, h2, h3, add_zero, add_zero, add_zero, hqprod] at hstep
  rw [← Nat.cast_pow]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change Int.castRingHom R _ = 0
  simp only [map_sub, map_mul, map_rangeMoment, map_natCast, sub_eq_zero]
  exact hstep

/-- The nonexceptional lower moment makes the lift of an even moment
accurate to two extra p-adic digits. -/
theorem rangeMoment_primePow_step_sharp (p a k : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hk : 4 ≤ k) (he : Even k) (hexp : ¬ p - 1 ∣ k - 2) :
    (p : ℤ) ^ (a + 4) ∣
      rangeMoment ℤ (p ^ (a + 2)) k - (p : ℤ) * rangeMoment ℤ (p ^ (a + 1)) k :=
  rangeMoment_primePow_step_sharp_to p a k (a + 4) hp hk he hexp (by omega) (by omega)

theorem rangeMoment_primePow_congr_sharp (p a k : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hk : 4 ≤ k) (he : Even k) (hexp : ¬ p - 1 ∣ k - 2) :
    (p : ℤ) ^ (a + 3) ∣
      rangeMoment ℤ (p ^ (a + 1)) k - (p : ℤ) ^ a * rangeMoment ℤ p k := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hstep := rangeMoment_primePow_step_sharp p a k hp hk he hexp
    have hmul := mul_dvd_mul_left (p : ℤ) ih
    rw [← pow_succ'] at hmul
    convert dvd_add hstep hmul using 1 <;> first | rfl | rw [pow_succ']; ring

/-- At every prime-power factor in the nonexceptional case, quartic
divisibility forces the prime moment itself to vanish modulo p^3. -/
theorem prime_cube_dvd_of_local_quartic (p a t k : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (ht : 0 < t) (hk : 5 ≤ k) (ho : Odd k)
    (h24 : Nat.Coprime 24 p) (htp : t.Coprime p)
    (hkp : (2 * k).Coprime p) (hexp : ¬ p - 1 ∣ k - 3)
    (hd : (p ^ (a + 1)) ^ 4 ∣ (∑ i ∈ Ico 1 (p ^ (a + 1) * t), i ^ k)) :
    (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (k - 1) := by
  have hlocal := (local_quartic_dvd_iff_upper_moment p a t k (by omega) ht hk ho
    h24 htp hkp hexp).mp hd
  rw [Nat.cast_pow, ← pow_mul] at hlocal
  have hprec : (p : ℤ) ^ (a + 3) ∣ rangeMoment ℤ (p ^ (a + 1)) (k - 1) :=
    (pow_dvd_pow (p : ℤ) (by omega : a + 3 ≤ (a + 1) * 3)).trans hlocal
  have he : Even (k - 1) := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j, by omega⟩
  have hsharp := rangeMoment_primePow_congr_sharp p a (k - 1) hp (by omega) he
    (by rwa [show k - 1 - 2 = k - 3 by omega])
  have hmul := dvd_sub hprec hsharp
  rw [sub_sub_cancel, pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ (by positivity : (p : ℤ) ≠ 0))]
    at hmul
  exact hmul

private theorem quartic_coprime_coefficients (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (hp : 5 ≤ p) (hpn : p ∣ n) :
    Nat.Coprime 24 p ∧ (2 * (n - 2)).Coprime p := by
  have hprime : p.Prime := Fact.out
  have hp2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hp3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
  have h24 : Nat.Coprime 24 p := (hprime.coprime_iff_not_dvd.mpr (by
    intro h
    change p ∣ 2 ^ 3 * 3 at h
    rcases hprime.dvd_mul.mp h with h | h
    · exact hp2 (hprime.dvd_of_dvd_pow h)
    · exact hp3 h)).symm
  have hkp : (2 * (n - 2)).Coprime p := (hprime.coprime_iff_not_dvd.mpr (by
    intro h
    rcases hprime.dvd_mul.mp h with h | h
    · exact hp2 h
    · apply hp2
      have hh := Nat.dvd_sub hpn h
      rwa [show n - (n - 2) = 2 by omega] at hh)).symm
  exact ⟨h24, hkp⟩

/-- A284760's original vanishing premise implies the prime-cube test
at each exact prime-power factor with a nonexceptional lower exponent. -/
private theorem prime_cube_dvd_of_quartic_zero_of_nonexceptional (n p a t : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (ht : 0 < t)
    (hfactor : n = p ^ (a + 1) * t) (htp : t.Coprime p)
    (hexp : ¬ p - 1 ∣ n - 5)
    (hd : n ^ 4 ∣ (∑ i ∈ Ico 1 n, i ^ (n - 2))) :
    (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (n - 3) := by
  let q := p ^ (a + 1)
  have hqn : q ∣ n := ⟨t, hfactor⟩
  have hpq : p ∣ q := by simp [q, pow_succ]
  have hpn : p ∣ n := hpq.trans hqn
  obtain ⟨h24, hkp⟩ := quartic_coprime_coefficients n p hn hp hpn
  have hodd : Odd (n - 2) := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j - 1, by omega⟩
  have hlocal : q ^ 4 ∣ (∑ i ∈ Ico 1 (q * t), i ^ (n - 2)) := by
    rw [← hfactor]
    exact (pow_dvd_pow_of_dvd hqn 4).trans hd
  have hres := prime_cube_dvd_of_local_quartic p a t (n - 2) hp ht (by omega)
    hodd h24 htp hkp (by rwa [show n - 2 - 3 = n - 5 by omega]) hlocal
  rwa [show n - 2 - 1 = n - 3 by omega] at hres

private theorem dvd_odd_rangeMoment (q k : ℕ) (hq : 0 < q)
    (hqodd : Odd q) (hk : 3 ≤ k) (ho : Odd k) :
    (q : ℤ) ∣ rangeMoment ℤ q k := by
  have hp := odd_rangeMoment_linear (R := ZMod q) q k hq hk ho (by simp)
  have hzero : (2 : ZMod q) * rangeMoment (ZMod q) q k = 0 := by
    simpa [ZMod.natCast_self] using hp
  have hu : IsUnit (2 : ZMod q) :=
    (ZMod.isUnit_iff_coprime 2 q).mpr hqodd.coprime_two_left
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change Int.castRingHom (ZMod q) (rangeMoment ℤ q k) = 0
  rw [map_rangeMoment]
  exact hu.mul_left_cancel (hzero.trans (mul_zero _).symm)

/-- In an even moment, one extra digit survives a prime-power lift,
including at the exceptional lower exponents. -/
theorem rangeMoment_primePow_step_two_digits (p a k : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hk : 4 ≤ k) (he : Even k) :
    (p : ℤ) ^ (a + 3) ∣
      rangeMoment ℤ (p ^ (a + 2)) k - (p : ℤ) * rangeMoment ℤ (p ^ (a + 1)) k := by
  let q := p ^ (a + 1)
  let R := ZMod (p ^ (a + 3))
  have hqprod : q * p = p ^ (a + 2) := (pow_succ p (a + 1)).symm
  have hq : 0 < q := pow_pos (by omega) _
  have hqodd : Odd q := ((Fact.out : p.Prime).odd_of_ne_two (by omega)).pow
  have hq3 : (q : R) ^ 3 = 0 := by
    change (↑(p ^ (a + 1)) : ZMod (p ^ (a + 3))) ^ 3 = 0
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, ← pow_mul]
    exact pow_dvd_pow p (by omega)
  have ho : Odd (k - 1) := by
    obtain ⟨j, hj⟩ := he
    exact ⟨j - 1, by omega⟩
  have hmid := dvd_odd_rangeMoment q (k - 1) hq hqodd (by omega) ho
  have hind (i : ℕ) (hi : 0 < i) (hi' : i ≤ 2) : (p : ℤ) ∣ rangeMoment ℤ p i :=
    prime_dvd_rangeMoment p i hi.ne' (fun h => by
      have hh := Nat.le_of_dvd hi h
      omega)
  have hn : (↑(p ^ (a + 3)) : ℤ) ∣ (p : ℤ) * (q : ℤ) ^ 2 := by
    simp only [q, Nat.cast_pow, ← pow_mul, ← pow_succ']
    exact pow_dvd_pow (p : ℤ) (by omega)
  have vanish (x : ℤ) (hx : (p : ℤ) * (q : ℤ) ^ 2 ∣ x) : Int.castRingHom R x = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hn.trans hx)
  have h1 := vanish ((k : ℤ) * (q : ℤ) * rangeMoment ℤ p 1 * rangeMoment ℤ q (k - 1)) (by
    obtain ⟨u, hu⟩ := hind 1 (by decide) (by decide)
    obtain ⟨v, hv⟩ := hmid
    refine ⟨(k : ℤ) * u * v, ?_⟩
    rw [hu, hv]
    ring)
  have h2 := vanish ((k.choose 2 : ℤ) * (q : ℤ) ^ 2 *
      rangeMoment ℤ p 2 * rangeMoment ℤ q (k - 2)) (by
    obtain ⟨u, hu⟩ := hind 2 (by decide) (by decide)
    refine ⟨(k.choose 2 : ℤ) * u * rangeMoment ℤ q (k - 2), ?_⟩
    rw [hu]
    ring)
  simp only [map_mul, map_pow, map_natCast, map_rangeMoment] at h1 h2
  have hstep := scaled_rangeMoment_blocks q p k (1 : R) (by omega) (by simpa using hq3)
  simp only [one_mul, h1, h2, add_zero, hqprod] at hstep
  rw [← Nat.cast_pow]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change Int.castRingHom R _ = 0
  simp only [map_sub, map_mul, map_rangeMoment, map_natCast, sub_eq_zero]
  exact hstep

theorem rangeMoment_primePow_congr_two_digits (p a k : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hk : 4 ≤ k) (he : Even k) :
    (p : ℤ) ^ (a + 2) ∣
      rangeMoment ℤ (p ^ (a + 1)) k - (p : ℤ) ^ a * rangeMoment ℤ p k := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hstep := rangeMoment_primePow_step_two_digits p a k hp hk he
    have hmul := mul_dvd_mul_left (p : ℤ) ih
    rw [← pow_succ'] at hmul
    convert dvd_add hstep hmul using 1 <;> first | rfl | rw [pow_succ']; ring

/-- The test at an exact squared prime factor is a six-term congruence
in moments of length p. -/
theorem square_prime_cube_test_iff (p k : ℕ) (hk : 5 ≤ k) :
    (p : ℤ) ^ 6 ∣ rangeMoment ℤ (p ^ 2) k ↔
      (p : ℤ) ^ 6 ∣ ∑ a ∈ range 6, (k.choose a : ℤ) * (p : ℤ) ^ a *
        rangeMoment ℤ p a * rangeMoment ℤ p (k - a) := by
  let R := ZMod (p ^ 6)
  have hz : (p : R) ^ 6 = 0 := by
    change (p : ZMod (p ^ 6)) ^ 6 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change Int.castRingHom R (rangeMoment ℤ (p ^ 2) k) = 0 ↔
    Int.castRingHom R _ = 0
  simp only [map_rangeMoment, map_sum, map_mul, map_pow, map_natCast]
  rw [pow_two, rangeMoment_blocks_truncated p p k 6 (by omega) hz]

/-- For a block of length q = p^a with a ≥ 1, the lift to p*q
has one correction term modulo p^(4a+1). -/
theorem primePower_even_moment_lift_two_terms (p a k m : ℕ) [Fact p.Prime]
    (hp : 7 ≤ p) (ha : 0 < a) (hk : 6 ≤ k) (he : Even k) (hm : m ≤ 4 * a + 1) :
    let R := ZMod (p ^ m)
    let q := p ^ a
    (6 : R) * rangeMoment R (p ^ (a + 1)) k =
      6 * (p : R) * rangeMoment R q k +
        (k : R) * (↑(k - 1) : R) * (p : R) * (q : R) ^ 2 * ((p : R) ^ 2 - 1) *
          rangeMoment R q (k - 2) := by
  let R := ZMod (p ^ m)
  let q := p ^ a
  have hp' : p.Prime := Fact.out
  have hpodd := hp'.odd_of_ne_two (by omega)
  have hqodd : Odd q := hpodd.pow
  have hqpos : 0 < q := pow_pos hp'.pos _
  have hn (i : ℕ) (hi : m ≤ i) : (p : R) ^ i = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow p hi
  have hq5 : (q : R) ^ 5 = 0 := by
    change (↑(p ^ a) : R) ^ 5 = 0
    rw [Nat.cast_pow, ← pow_mul]
    exact hn _ (by omega)
  have hzero : (p : R) * (q : R) ^ 4 = 0 := by
    change (p : R) * (↑(p ^ a) : R) ^ 4 = 0
    rw [Nat.cast_pow, ← pow_mul, ← pow_succ']
    exact hn _ (by omega)
  have hsmall (j : ℕ) (hj : 0 < j) (hj' : j ≤ 4) : (p : ℤ) ∣ rangeMoment ℤ p j :=
    prime_dvd_rangeMoment p j hj.ne' (fun h => by have := Nat.le_of_dvd hj h; omega)
  have cast_factor (s j b : ℕ) (hd : (s : ℤ) ^ b ∣ rangeMoment ℤ s j) :
      ∃ z : R, rangeMoment R s j = (s : R) ^ b * z := by
    obtain ⟨z, hz⟩ := hd
    exact ⟨z, by simpa only [map_rangeMoment, map_mul, map_pow, map_natCast, Int.coe_castRingHom]
      using congrArg (Int.castRingHom R) hz⟩
  have ho₁ : Odd (k - 1) := by obtain ⟨j, hj⟩ := he; exact ⟨j - 1, by omega⟩
  have ho₃ : Odd (k - 3) := by obtain ⟨j, hj⟩ := he; exact ⟨j - 2, by omega⟩
  obtain ⟨w, hw⟩ := cast_factor q (k - 3) 1
    (by simpa using dvd_odd_rangeMoment q (k - 3) hqpos hqodd (by omega) ho₃)
  rw [pow_one] at hw
  obtain ⟨u, hu⟩ := cast_factor p 3 2
    (square_dvd_odd_rangeMoment p 3 hp'.pos hpodd (by decide) (by decide)
      (hsmall 2 (by decide) (by decide)))
  have h3 : (q : R) ^ 3 * rangeMoment R p 3 * rangeMoment R q (k - 3) = 0 := by
    rw [hu, hw]
    linear_combination ((p : R) * u * w) * hzero
  obtain ⟨v, hv⟩ := cast_factor p 4 1 (by simpa using hsmall 4 (by decide) (by decide))
  rw [pow_one] at hv
  have h4 : (q : R) ^ 4 * rangeMoment R p 4 = 0 := by
    rw [hv]
    linear_combination v * hzero
  have hpair : (2 : R) * ((p : R) * (q : R)) * rangeMoment R q (k - 1) =
      (↑(k - 1) : R) * (p : R) * (q : R) ^ 2 * rangeMoment R q (k - 2) := by
    let j := k - 1
    let c : R := (p : R) * (q : R)
    have hjodd : Odd j := ho₁
    have hj₁ : j - 1 = k - 2 := by dsimp [j]; omega
    have hj₂ : j - 2 = k - 3 := by dsimp [j]; omega
    have hev : Even (j - 1) := by
      rw [hj₁]
      obtain ⟨x, hx⟩ := he
      exact ⟨x - 1, by omega⟩
    have hodd : Odd (j - 2) := by rwa [hj₂]
    have hterm (x : R) :
        c * x ^ j + c * ((q : R) - x) ^ j =
          (j : R) * (p : R) * (q : R) ^ 2 * x ^ (j - 1) -
            (j.choose 2 : R) * (p : R) * (q : R) ^ 3 * x ^ (j - 2) := by
      have hc : c * (q : R) ^ 3 = 0 := by
        dsimp [c]
        linear_combination hzero
      rw [sub_eq_add_neg, mul_add_pow_truncated _ _ c (l := 3) (by dsimp [j]; omega) hc]
      simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, Nat.sub_zero,
        Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, mul_one, zero_add,
        hjodd.neg_pow, hev.neg_pow, hodd.neg_pow]
      dsimp [c]
      ring
    have hh := sum_congr (s₁ := Ico 1 q) rfl (fun i _ => hterm (i : R))
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_reflected] at hh
    rw [hj₁, hj₂] at hh
    have hsum (d : ℕ) (hd : d ≠ 0) : (∑ i ∈ Ico 1 q, (i : R) ^ d) = rangeMoment R q d :=
      powerSum_eq_rangeMoment hqpos hd
    rw [hsum j (by dsimp [j]; omega), hsum (k - 2) (by omega), hsum (k - 3) (by omega),
      hw] at hh
    dsimp [j, c] at hh
    linear_combination hh - ((k - 1).choose 2 : R) * w * hzero
  obtain ⟨z, hz⟩ := cast_factor p 1 1 (by simpa using hsmall 1 (by decide) (by decide))
  rw [pow_one] at hz
  have hchoose : (2 : R) * (k.choose 2 : R) = (k : R) * (↑(k - 1) : R) := by
    have h := congrArg (Nat.castRingHom R) (Nat.choose_succ_right_eq k 1)
    simp only [Nat.choose_one_right, map_mul] at h
    change (k.choose 2 : R) * (↑(2 : ℕ) : R) = (k : R) * (↑(k - 1) : R) at h
    simpa only [Nat.cast_ofNat, mul_comm] using h
  have hbase : rangeMoment R p 0 = (p : R) := by simp [rangeMoment]
  have hb := rangeMoment_blocks_truncated q p k 5 (by omega) hq5
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.cast_one, pow_zero, pow_one, Nat.sub_zero, hbase, one_mul] at hb
  have hi := block_indices (R := R) p
  rw [hz] at hb hi
  change (6 : R) * rangeMoment R (p ^ (a + 1)) k = _
  rw [pow_succ]
  linear_combination 6 * hb + 3 * (k : R) * (z : R) * hpair +
    3 * (q : R) ^ 2 * rangeMoment R p 2 * rangeMoment R q (k - 2) * hchoose +
    (k : R) * (↑(k - 1) : R) * (q : R) ^ 2 * rangeMoment R q (k - 2) * hi +
    6 * (k.choose 3 : R) * h3 + 6 * (k.choose 4 : R) * rangeMoment R q (k - 4) * h4

/-- Above the squared prime block, the nonexceptional lift preserves its
normalized residue modulo p⁵. -/
theorem rangeMoment_primePow_congr_from_square (p a k : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hk : 4 ≤ k) (he : Even k) (hexp : ¬ p - 1 ∣ k - 2) :
    (p : ℤ) ^ (a + 5) ∣
      rangeMoment ℤ (p ^ (a + 2)) k - (p : ℤ) ^ a * rangeMoment ℤ (p ^ 2) k := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hstep := rangeMoment_primePow_step_sharp_to p (a + 1) k (a + 6) hp hk he hexp
      (by omega) (by omega)
    have hmul := mul_dvd_mul_left (p : ℤ) ih
    rw [← pow_succ'] at hmul
    convert dvd_add hstep hmul using 1 <;> first | rfl | rw [pow_succ']; ring

private theorem square_prime_moment_of_pairing {R : Type*} [CommRing R] (p k : ℕ)
    (hk : 6 ≤ k) (hz : (p : R) ^ 6 = 0)
    (hpair : 2 * (p : R) ^ 2 * rangeMoment R p (k - 1) =
      (↑(k - 1) : R) * (p : R) ^ 3 * rangeMoment R p (k - 2))
    (h3 : (p : R) ^ 3 * rangeMoment R p 3 * rangeMoment R p (k - 3) = 0)
    (h4 : (p : R) ^ 4 * rangeMoment R p 4 * rangeMoment R p (k - 4) = 0)
    (h5 : (p : R) ^ 5 * rangeMoment R p 5 = 0)
    (z : R) (h1 : rangeMoment R p 1 = (p : R) * z) :
    6 * rangeMoment R (p ^ 2) k =
      6 * (p : R) * rangeMoment R p k +
        (k : R) * (↑(k - 1) : R) * (p : R) ^ 3 * ((p : R) ^ 2 - 1) *
          rangeMoment R p (k - 2) := by
  have hchoose : (2 : R) * (k.choose 2 : R) = (k : R) * (↑(k - 1) : R) := by
    have h := congrArg (Nat.castRingHom R) (Nat.choose_succ_right_eq k 1)
    simp only [Nat.choose_one_right, map_mul] at h
    change (k.choose 2 : R) * (↑(2 : ℕ) : R) = (k : R) * (↑(k - 1) : R) at h
    simpa only [Nat.cast_ofNat, mul_comm] using h
  have hzero : rangeMoment R p 0 = (p : R) := by simp [rangeMoment]
  have hb := rangeMoment_blocks_truncated p p k 6 (by omega) hz
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.cast_one, pow_zero, pow_one, Nat.sub_zero, hzero, one_mul] at hb
  have hi := block_indices (R := R) p
  rw [h1] at hb hi
  change (6 : R) * rangeMoment R (p ^ 2) k = _
  rw [pow_two]
  linear_combination 6 * hb + 3 * (k : R) * (z : R) * hpair +
    3 * (p : R) ^ 2 * rangeMoment R p 2 * rangeMoment R p (k - 2) * hchoose +
    (k : R) * (↑(k - 1) : R) * (p : R) ^ 2 * rangeMoment R p (k - 2) * hi +
    6 * (k.choose 3 : R) * h3 + 6 * (k.choose 4 : R) * h4 +
    6 * (k.choose 5 : R) * rangeMoment R p (k - 5) * h5

/-- The first correction beyond the prime-cube obstruction at a
squared prime factor, expressed modulo p⁵. -/
theorem square_prime_moment_mod_fifth (p k : ℕ) [Fact p.Prime]
    (hp : 7 ≤ p) (hk : 6 ≤ k) (he : Even k) :
    let R := ZMod (p ^ 5)
    6 * rangeMoment R (p ^ 2) k =
      6 * (p : R) * rangeMoment R p k +
        (k : R) * (↑(k - 1) : R) * (p : R) ^ 3 * ((p : R) ^ 2 - 1) *
          rangeMoment R p (k - 2) := by
  let R := ZMod (p ^ 5)
  have h := primePower_even_moment_lift_two_terms p 1 k 5 hp (by decide) hk he (by decide)
  change (6 : R) * rangeMoment R (p ^ 2) k =
    6 * (p : R) * rangeMoment R (p ^ 1) k +
      (k : R) * (↑(k - 1) : R) * (p : R) * (↑(p ^ 1) : R) ^ 2 * ((p : R) ^ 2 - 1) *
        rangeMoment R (p ^ 1) (k - 2) at h
  simp only [pow_one] at h
  linear_combination h

/-- If the fourth predecessor is nonexceptional, the two-moment
formula stays exact for the entire cube test at a squared prime. -/
theorem square_prime_moment_mod_sixth (p k : ℕ) [Fact p.Prime]
    (hp : 7 ≤ p) (hk : 6 ≤ k) (he : Even k) (hpred : ¬ p - 1 ∣ k - 4) :
    let R := ZMod (p ^ 6)
    6 * rangeMoment R (p ^ 2) k =
      6 * (p : R) * rangeMoment R p k +
        (k : R) * (↑(k - 1) : R) * (p : R) ^ 3 * ((p : R) ^ 2 - 1) *
          rangeMoment R p (k - 2) := by
  let R := ZMod (p ^ 6)
  have hp' : p.Prime := Fact.out
  have hpodd := hp'.odd_of_ne_two (by omega)
  have hnil (a : ℕ) (ha : 6 ≤ a) : (p : R) ^ a = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow p ha
  have hsmall (j : ℕ) (hj : 0 < j) (hj' : j ≤ 5) : (p : ℤ) ∣ rangeMoment ℤ p j :=
    prime_dvd_rangeMoment p j hj.ne' (fun h => by have := Nat.le_of_dvd hj h; omega)
  have hlow : (p : ℤ) ∣ rangeMoment ℤ p (k - 4) :=
    prime_dvd_rangeMoment p (k - 4) (by omega) hpred
  have hodd₁ : Odd (k - 1) := by obtain ⟨j, hj⟩ := he; exact ⟨j - 1, by omega⟩
  have hodd₃ : Odd (k - 3) := by obtain ⟨j, hj⟩ := he; exact ⟨j - 2, by omega⟩
  have hmid : (p : ℤ) ^ 2 ∣ rangeMoment ℤ p (k - 3) :=
    square_dvd_odd_rangeMoment p (k - 3) hp'.pos hpodd (by omega) hodd₃
      (by rwa [show k - 3 - 1 = k - 4 by omega])
  have hthree : (p : ℤ) ^ 2 ∣ rangeMoment ℤ p 3 :=
    square_dvd_odd_rangeMoment p 3 hp'.pos hpodd (by decide) (by decide)
      (hsmall 2 (by decide) (by decide))
  have cast_factor (j a : ℕ) (hd : (p : ℤ) ^ a ∣ rangeMoment ℤ p j) :
      ∃ z : R, rangeMoment R p j = (p : R) ^ a * z := by
    obtain ⟨z, hz⟩ := hd
    exact ⟨z, by simpa only [map_rangeMoment, map_mul, map_pow, map_natCast, Int.coe_castRingHom]
      using congrArg (Int.castRingHom R) hz⟩
  have scaled_zero (j a b : ℕ) (hd : (p : ℤ) ^ b ∣ rangeMoment ℤ p j) (hab : 6 ≤ a + b) :
      (p : R) ^ a * rangeMoment R p j = 0 := by
    obtain ⟨z, hz⟩ := cast_factor j b hd
    rw [hz, ← mul_assoc, ← pow_add, hnil _ hab, zero_mul]
  have h3 : (p : R) ^ 3 * rangeMoment R p 3 * rangeMoment R p (k - 3) = 0 := by
    obtain ⟨z, hz⟩ := cast_factor 3 2 hthree
    rw [hz]
    linear_combination z * scaled_zero (k - 3) 5 2 hmid (by decide)
  have h4 : (p : R) ^ 4 * rangeMoment R p 4 * rangeMoment R p (k - 4) = 0 := by
    obtain ⟨z, hz⟩ := cast_factor 4 1 (by simpa using hsmall 4 (by decide) (by decide))
    rw [hz, pow_one]
    linear_combination z * scaled_zero (k - 4) 5 1 (by simpa using hlow) (by decide)
  have h5 : (p : R) ^ 5 * rangeMoment R p 5 = 0 :=
    scaled_zero 5 5 1 (by simpa using hsmall 5 (by decide) (by decide)) (by decide)
  obtain ⟨z, hz⟩ := cast_factor 1 1 (by simpa using hsmall 1 (by decide) (by decide))
  have hpair : (2 : R) * (p : R) ^ 2 * rangeMoment R p (k - 1) =
      (↑(k - 1) : R) * (p : R) ^ 3 * rangeMoment R p (k - 2) := by
    let j := k - 1
    let c : R := (p : R) ^ 2
    have hjodd : Odd j := hodd₁
    have hj₁ : j - 1 = k - 2 := by dsimp [j]; omega
    have hj₂ : j - 2 = k - 3 := by dsimp [j]; omega
    have hj₃ : j - 3 = k - 4 := by dsimp [j]; omega
    have he₁ : Even (j - 1) := by rw [hj₁]; obtain ⟨x, hx⟩ := he; exact ⟨x - 1, by omega⟩
    have he₃ : Even (j - 3) := by rw [hj₃]; obtain ⟨x, hx⟩ := he; exact ⟨x - 2, by omega⟩
    have hodd₂ : Odd (j - 2) := hj₂ ▸ hodd₃
    have hterm (x : R) :
        c * x ^ j + c * ((p : R) - x) ^ j =
          (j : R) * (p : R) ^ 3 * x ^ (j - 1) -
            (j.choose 2 : R) * (p : R) ^ 4 * x ^ (j - 2) +
              (j.choose 3 : R) * (p : R) ^ 5 * x ^ (j - 3) := by
      have hc : c * (p : R) ^ 4 = 0 := by dsimp [c]; rw [← pow_add, hnil 6 (by decide)]
      rw [sub_eq_add_neg, mul_add_pow_truncated _ _ c (l := 4) (by dsimp [j]; omega) hc]
      simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, Nat.sub_zero,
        Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, mul_one, zero_add,
        hjodd.neg_pow, he₁.neg_pow, hodd₂.neg_pow, he₃.neg_pow]
      dsimp [c]
      ring
    have hh := sum_congr (s₁ := Ico 1 p) rfl (fun i _ => hterm (i : R))
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_reflected] at hh
    rw [hj₁, hj₂, hj₃] at hh
    have hsum (d : ℕ) (hd : d ≠ 0) : (∑ i ∈ Ico 1 p, (i : R) ^ d) = rangeMoment R p d :=
      powerSum_eq_rangeMoment hp'.pos hd
    rw [hsum j (by dsimp [j]; omega), hsum (k - 2) (by omega),
      hsum (k - 3) (by omega), hsum (k - 4) (by omega)] at hh
    dsimp [j, c] at hh
    linear_combination hh - ((k - 1).choose 2 : R) * scaled_zero (k - 3) 4 2 hmid (by decide) +
      ((k - 1).choose 3 : R) * scaled_zero (k - 4) 5 1 (by simpa using hlow) (by decide)
  exact square_prime_moment_of_pairing p k hk (hnil 6 le_rfl) hpair h3 h4 h5 z (by simpa using hz)

/-- At the cubed-prime precision, the lower correction can itself
use a prime block when the fourth predecessor is nonexceptional. -/
theorem cube_prime_moment_mod_ninth (p k : ℕ) [Fact p.Prime]
    (hp : 7 ≤ p) (hk : 6 ≤ k) (he : Even k) (hpred : ¬ p - 1 ∣ k - 4) :
    let R := ZMod (p ^ 9)
    (6 : R) * rangeMoment R (p ^ 3) k =
      6 * (p : R) * rangeMoment R (p ^ 2) k +
        (k : R) * (↑(k - 1) : R) * (p : R) ^ 6 * ((p : R) ^ 2 - 1) *
          rangeMoment R p (k - 2) := by
  let R := ZMod (p ^ 9)
  have hev : Even (k - 2) := by obtain ⟨j, hj⟩ := he; exact ⟨j - 1, by omega⟩
  have hl := rangeMoment_primePow_step_sharp p 0 (k - 2) (by omega) (by omega) hev
    (by rwa [show k - 2 - 2 = k - 4 by omega])
  change (p : ℤ) ^ 4 ∣ rangeMoment ℤ (p ^ 2) (k - 2) -
    (p : ℤ) * rangeMoment ℤ (p ^ 1) (k - 2) at hl
  rw [pow_one] at hl
  obtain ⟨z, hz⟩ := hl
  have hcast := congrArg (Int.castRingHom R) hz
  simp only [map_sub, map_mul, map_rangeMoment, map_pow, map_natCast, Int.coe_castRingHom] at hcast
  have hnil : (p : R) ^ 9 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have h := primePower_even_moment_lift_two_terms p 2 k 9 hp (by decide) hk he (by decide)
  change (6 : R) * rangeMoment R (p ^ 3) k = _ at h ⊢
  simp only [Nat.cast_pow] at h
  linear_combination h + (k : R) * (↑(k - 1) : R) * (p : R) ^ 5 * ((p : R) ^ 2 - 1) *
    hcast + (k : R) * (↑(k - 1) : R) * ((p : R) ^ 2 - 1) * (z : R) * hnil

private theorem block_indices_quartic {R : Type*} [CommRing R] (p : ℕ) :
    30 * (rangeMoment R p 4 + 2 * rangeMoment R p 3 - rangeMoment R p 1) =
      2 * (p : R) * ((p : R) ^ 2 - 1) * (3 * (p : R) ^ 2 - 7) := by
  induction p with
  | zero => simp [rangeMoment]
  | succ p ih =>
    simp only [rangeMoment, sum_range_succ, Nat.cast_succ, pow_one] at *
    linear_combination ih

private theorem cast_moment_factor {R : Type*} [CommRing R] (p j b : ℕ)
    (hd : (p : ℤ) ^ b ∣ rangeMoment ℤ p j) :
    ∃ z : R, rangeMoment R p j = (p : R) ^ b * z := by
  obtain ⟨z, hz⟩ := hd
  exact ⟨z, by simpa only [map_rangeMoment, map_mul, map_pow, map_natCast, Int.coe_castRingHom]
    using congrArg (Int.castRingHom R) hz⟩

private theorem odd_scaled_pair_cubic {R : Type*} [CommRing R] (p j : ℕ) (c : R)
    (hp : 0 < p) (hj : 5 ≤ j) (ho : Odd j) (hnil : c * (p : R) ^ 4 = 0) :
    2 * c * rangeMoment R p j =
      (j : R) * c * (p : R) * rangeMoment R p (j - 1) -
      (j.choose 2 : R) * c * (p : R) ^ 2 * rangeMoment R p (j - 2) +
      (j.choose 3 : R) * c * (p : R) ^ 3 * rangeMoment R p (j - 3) := by
  have he₁ : Even (j - 1) := by obtain ⟨u, hu⟩ := ho; exact ⟨u, by omega⟩
  have ho₂ : Odd (j - 2) := by obtain ⟨u, hu⟩ := ho; exact ⟨u - 1, by omega⟩
  have he₃ : Even (j - 3) := by obtain ⟨u, hu⟩ := ho; exact ⟨u - 1, by omega⟩
  have hf (x : R) : c * x ^ j + c * ((p : R) - x) ^ j =
      (j : R) * c * (p : R) * x ^ (j - 1) -
      (j.choose 2 : R) * c * (p : R) ^ 2 * x ^ (j - 2) +
      (j.choose 3 : R) * c * (p : R) ^ 3 * x ^ (j - 3) := by
    rw [sub_eq_add_neg, mul_add_pow_truncated _ _ c (l := 4) (by omega) hnil]
    simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, Nat.sub_zero,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, mul_one, zero_add,
      ho.neg_pow, he₁.neg_pow, ho₂.neg_pow, he₃.neg_pow]
    ring
  have hh := sum_congr (s₁ := Ico 1 p) rfl (fun i _ => hf (i : R))
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_reflected] at hh
  have hs (d : ℕ) (hd : d ≠ 0) : (∑ i ∈ Ico 1 p, (i : R) ^ d) = rangeMoment R p d :=
    powerSum_eq_rangeMoment hp hd
  rw [hs j (by omega), hs (j - 1) (by omega), hs (j - 2) (by omega),
    hs (j - 3) (by omega)] at hh
  linear_combination hh

/-- At precision p⁸ the squared block has three prime-block moments
when its sixth predecessor is nonexceptional. -/
theorem square_prime_moment_mod_eighth (p k : ℕ) [Fact p.Prime]
    (hp : 11 ≤ p) (hk : 8 ≤ k) (he : Even k)
    (hpred₆ : ¬ p - 1 ∣ k - 6) :
    let R := ZMod (p ^ 8)
    (60 : R) * rangeMoment R (p ^ 2) k =
      60 * (p : R) * rangeMoment R p k +
        10 * (k : R) * (↑(k - 1) : R) * (p : R) ^ 3 * ((p : R) ^ 2 - 1) *
          rangeMoment R p (k - 2) +
        4 * (k.choose 4 : R) * (p : R) ^ 5 * ((p : R) ^ 2 - 1) *
          (3 * (p : R) ^ 2 - 7) * rangeMoment R p (k - 4) := by
  let R := ZMod (p ^ 8)
  have hp' : p.Prime := Fact.out
  have hpodd := hp'.odd_of_ne_two (by omega)
  have hnil (a : ℕ) (ha : 8 ≤ a) : (p : R) ^ a = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow p ha
  have hsmall (j : ℕ) (hj : 0 < j) (hj' : j ≤ 7) : (p : ℤ) ∣ rangeMoment ℤ p j :=
    prime_dvd_rangeMoment p j hj.ne' (fun h => by have := Nat.le_of_dvd hj h; omega)
  have hl₆ : (p : ℤ) ∣ rangeMoment ℤ p (k - 6) :=
    prime_dvd_rangeMoment p (k - 6) (by omega) hpred₆
  have ho₁ : Odd (k - 1) := by obtain ⟨u, hu⟩ := he; exact ⟨u - 1, by omega⟩
  have ho₃ : Odd (k - 3) := by obtain ⟨u, hu⟩ := he; exact ⟨u - 2, by omega⟩
  have ho₅ : Odd (k - 5) := by obtain ⟨u, hu⟩ := he; exact ⟨u - 3, by omega⟩
  have hm₅ : (p : ℤ) ^ 2 ∣ rangeMoment ℤ p (k - 5) :=
    square_dvd_odd_rangeMoment p (k - 5) hp'.pos hpodd (by omega) ho₅
      (by rwa [show k - 5 - 1 = k - 6 by omega])
  have scaled_zero (j a b : ℕ) (hd : (p : ℤ) ^ b ∣ rangeMoment ℤ p j) (hab : 8 ≤ a + b) :
      (p : R) ^ a * rangeMoment R p j = 0 := by
    obtain ⟨z, hz⟩ := cast_moment_factor (R := R) p j b hd
    rw [hz, ← mul_assoc, ← pow_add, hnil _ hab, zero_mul]
  have hpair₃ : (2 : R) * (p : R) ^ 4 * rangeMoment R p (k - 3) =
      (↑(k - 3) : R) * (p : R) ^ 5 * rangeMoment R p (k - 4) := by
    have hh := odd_scaled_pair_cubic p (k - 3) ((p : R) ^ 4) hp'.pos (by omega) ho₃
      (by rw [← pow_add]; exact hnil 8 le_rfl)
    rw [show k - 3 - 1 = k - 4 by omega, show k - 3 - 2 = k - 5 by omega,
      show k - 3 - 3 = k - 6 by omega] at hh
    linear_combination hh - ((k - 3).choose 2 : R) * scaled_zero (k - 5) 6 2 hm₅ (by decide) +
      ((k - 3).choose 3 : R) * scaled_zero (k - 6) 7 1 (by simpa using hl₆) (by decide)
  have hpair₁ : (2 : R) * (p : R) ^ 2 * rangeMoment R p (k - 1) =
      (↑(k - 1) : R) * (p : R) ^ 3 * rangeMoment R p (k - 2) -
      ((k - 1).choose 2 : R) * (p : R) ^ 4 * rangeMoment R p (k - 3) +
      ((k - 1).choose 3 : R) * (p : R) ^ 5 * rangeMoment R p (k - 4) := by
    let j := k - 1
    let c : R := (p : R) ^ 2
    have hjodd : Odd j := ho₁
    have hj₁ : j - 1 = k - 2 := by dsimp [j]; omega
    have hj₂ : j - 2 = k - 3 := by dsimp [j]; omega
    have hj₃ : j - 3 = k - 4 := by dsimp [j]; omega
    have hj₄ : j - 4 = k - 5 := by dsimp [j]; omega
    have hj₅ : j - 5 = k - 6 := by dsimp [j]; omega
    have he₁ : Even (j - 1) := by rw [hj₁]; obtain ⟨u, hu⟩ := he; exact ⟨u - 1, by omega⟩
    have he₃ : Even (j - 3) := by rw [hj₃]; obtain ⟨u, hu⟩ := he; exact ⟨u - 2, by omega⟩
    have he₅ : Even (j - 5) := by rw [hj₅]; obtain ⟨u, hu⟩ := he; exact ⟨u - 3, by omega⟩
    have hoj₂ : Odd (j - 2) := by rwa [hj₂]
    have hoj₄ : Odd (j - 4) := by rwa [hj₄]
    have hf (x : R) : c * x ^ j + c * ((p : R) - x) ^ j =
        (j : R) * (p : R) ^ 3 * x ^ (j - 1) -
        (j.choose 2 : R) * (p : R) ^ 4 * x ^ (j - 2) +
        (j.choose 3 : R) * (p : R) ^ 5 * x ^ (j - 3) -
        (j.choose 4 : R) * (p : R) ^ 6 * x ^ (j - 4) +
        (j.choose 5 : R) * (p : R) ^ 7 * x ^ (j - 5) := by
      have hc : c * (p : R) ^ 6 = 0 := by dsimp [c]; rw [← pow_add, hnil 8 le_rfl]
      rw [sub_eq_add_neg, mul_add_pow_truncated _ _ c (l := 6) (by dsimp [j]; omega) hc]
      simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, Nat.sub_zero,
        Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, mul_one, zero_add,
        hjodd.neg_pow, he₁.neg_pow, hoj₂.neg_pow, he₃.neg_pow, hoj₄.neg_pow, he₅.neg_pow]
      dsimp [c]
      ring
    have hh := sum_congr (s₁ := Ico 1 p) rfl (fun i _ => hf (i : R))
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_reflected] at hh
    rw [hj₁, hj₂, hj₃, hj₄, hj₅] at hh
    have hsum (d : ℕ) (hd : d ≠ 0) : (∑ i ∈ Ico 1 p, (i : R) ^ d) = rangeMoment R p d :=
      powerSum_eq_rangeMoment hp'.pos hd
    rw [hsum j (by dsimp [j]; omega), hsum (k - 2) (by omega), hsum (k - 3) (by omega),
      hsum (k - 4) (by omega), hsum (k - 5) (by omega), hsum (k - 6) (by omega)] at hh
    dsimp [j, c] at hh
    linear_combination hh - ((k - 1).choose 4 : R) * scaled_zero (k - 5) 6 2 hm₅ (by decide) +
      ((k - 1).choose 5 : R) * scaled_zero (k - 6) 7 1 (by simpa using hl₆) (by decide)
  obtain ⟨z, hz⟩ := cast_moment_factor (R := R) p 1 1 (by simpa using hsmall 1 (by decide) (by decide))
  obtain ⟨y, hy⟩ := cast_moment_factor (R := R) p 3 1 (by simpa using hsmall 3 (by decide) (by decide))
  rw [pow_one] at hz hy
  have h5 : (p : R) ^ 5 * rangeMoment R p 5 * rangeMoment R p (k - 5) = 0 := by
    obtain ⟨u, hu⟩ := cast_moment_factor (R := R) p 5 1 (by simpa using hsmall 5 (by decide) (by decide))
    rw [pow_one] at hu
    rw [hu]
    linear_combination u * scaled_zero (k - 5) 6 2 hm₅ (by decide)
  have h6 : (p : R) ^ 6 * rangeMoment R p 6 * rangeMoment R p (k - 6) = 0 := by
    obtain ⟨u, hu⟩ := cast_moment_factor (R := R) p 6 1 (by simpa using hsmall 6 (by decide) (by decide))
    rw [pow_one] at hu
    rw [hu]
    linear_combination u * scaled_zero (k - 6) 7 1 (by simpa using hl₆) (by decide)
  have h7 : (p : R) ^ 7 * rangeMoment R p 7 = 0 :=
    scaled_zero 7 7 1 (by simpa using hsmall 7 (by decide) (by decide)) (by decide)
  have hchoose : (2 : R) * (k.choose 2 : R) = (k : R) * (↑(k - 1) : R) := by
    have h := congrArg (Nat.castRingHom R) (Nat.choose_succ_right_eq k 1)
    simp only [Nat.choose_one_right, map_mul] at h
    change (k.choose 2 : R) * (↑(2 : ℕ) : R) = (k : R) * (↑(k - 1) : R) at h
    simpa only [Nat.cast_ofNat, mul_comm] using h
  have h32 : (k : R) * ((k - 1).choose 2 : R) = 3 * (k.choose 3 : R) := by
    have h := congrArg (Nat.castRingHom R) (Nat.choose_mul (n := k) (k := 3) (s := 1) (by decide))
    simp only [Nat.choose_one_right, map_mul] at h
    exact h.symm.trans (mul_comm _ _)
  have h43 : (k : R) * ((k - 1).choose 3 : R) = 4 * (k.choose 4 : R) := by
    have h := congrArg (Nat.castRingHom R) (Nat.choose_mul (n := k) (k := 4) (s := 1) (by decide))
    simp only [Nat.choose_one_right, map_mul] at h
    exact h.symm.trans (mul_comm _ _)
  have h43' : (k.choose 3 : R) * (↑(k - 3) : R) = 4 * (k.choose 4 : R) := by
    have h := congrArg (Nat.castRingHom R) (Nat.choose_succ_right_eq k 3)
    simp only [map_mul] at h
    exact h.symm.trans (mul_comm _ _)
  have hbase : rangeMoment R p 0 = (p : R) := by simp [rangeMoment]
  have hb := rangeMoment_blocks_truncated p p k 8 (by omega) (hnil 8 le_rfl)
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.cast_one, pow_zero, pow_one, Nat.sub_zero, hbase, one_mul] at hb
  have hi := block_indices (R := R) p
  have ht := block_indices_quartic (R := R) p
  rw [hz, hy] at hb ht
  rw [hz] at hi
  change (60 : R) * rangeMoment R (p ^ 2) k = _
  rw [pow_two]
  linear_combination 60 * hb + 30 * (k : R) * z * hpair₁ +
    30 * (p : R) ^ 2 * rangeMoment R p 2 * rangeMoment R p (k - 2) * hchoose +
    10 * (k : R) * (↑(k - 1) : R) * (p : R) ^ 2 * rangeMoment R p (k - 2) * hi +
    (30 * (k.choose 3 : R) * y - 15 * (k : R) * z * ((k - 1).choose 2 : R)) * hpair₃ -
    15 * z * (↑(k - 3) : R) * (p : R) ^ 5 * rangeMoment R p (k - 4) * h32 +
    30 * z * (p : R) ^ 5 * rangeMoment R p (k - 4) * h43 +
    (30 * y - 45 * z) * (p : R) ^ 5 * rangeMoment R p (k - 4) * h43' +
    2 * (k.choose 4 : R) * (p : R) ^ 4 * rangeMoment R p (k - 4) * ht +
    60 * (k.choose 5 : R) * h5 + 60 * (k.choose 6 : R) * h6 +
    60 * (k.choose 7 : R) * rangeMoment R p (k - 7) * h7

private theorem int_dvd_mul_of_coprime_iff (m c : ℕ) (x : ℤ)
    (hc : c.Coprime m) : (m : ℤ) ∣ (c : ℤ) * x ↔ (m : ℤ) ∣ x := by
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, Int.cast_natCast]
  have hu : IsUnit (c : ZMod m) := (ZMod.isUnit_iff_coprime _ _).mpr hc
  exact ⟨fun h => hu.mul_left_cancel (h.trans (mul_zero _).symm), fun h => by rw [h, mul_zero]⟩

/-- The weaker prime-square obstruction applies to every exact
prime-power factor p ≥ 5, with no restriction on the lower exponent. -/
theorem prime_square_dvd_of_quartic_zero (n p a t : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (ht : 0 < t)
    (hfactor : n = p ^ (a + 1) * t) (htp : t.Coprime p)
    (hd : n ^ 4 ∣ (∑ i ∈ Ico 1 n, i ^ (n - 2))) :
    (p : ℤ) ^ 2 ∣ rangeMoment ℤ p (n - 3) := by
  let q := p ^ (a + 1)
  let k := n - 2
  have hqn : q ∣ n := ⟨t, hfactor⟩
  have hpq : p ∣ q := by simp [q, pow_succ]
  obtain ⟨h24, hkp⟩ := quartic_coprime_coefficients n p hn hp (hpq.trans hqn)
  have hk : 5 ≤ k := by dsimp [k]; omega
  have hodd : Odd k := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j - 1, by dsimp [k]; omega⟩
  have hlocal : q ^ 4 ∣ (∑ i ∈ Ico 1 (q * t), i ^ k) := by
    rw [← hfactor]
    exact (pow_dvd_pow_of_dvd hqn 4).trans hd
  have hbr := (local_quartic_dvd_iff q t k (pow_pos (by omega) _) ht hk hodd
    (h24.pow_right _) (htp.pow_right _)).mp hlocal
  have hprec : (p : ℤ) ^ (a + 2) ∣ localEvenBracket q t k :=
    (show (p : ℤ) ^ (a + 2) ∣ (q : ℤ) ^ 3 by
      simp only [q, Nat.cast_pow, ← pow_mul]
      exact pow_dvd_pow (p : ℤ) (by omega)).trans hbr
  have hcorr : (p : ℤ) ^ (a + 2) ∣
      (k.choose 3 : ℤ) * ((t : ℤ) ^ 2 - 2) * (q : ℤ) ^ 2 * rangeMoment ℤ q (k - 3) := by
    have hh : (p : ℤ) ^ (a + 2) ∣ (q : ℤ) ^ 2 := by
      simp only [q, Nat.cast_pow, ← pow_mul]
      exact pow_dvd_pow (p : ℤ) (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh _) _
  unfold localEvenBracket at hprec
  rw [Int.dvd_add_left hcorr] at hprec
  have hvanish : (p : ℤ) ^ (a + 2) ∣ rangeMoment ℤ q (k - 1) := by
    rw [← Nat.cast_pow]
    refine (int_dvd_mul_of_coprime_iff _ (2 * k) _ (hkp.pow_right _)).mp ?_
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using hprec
  have he : Even (k - 1) := by
    obtain ⟨j, hj⟩ := hodd
    exact ⟨j, by omega⟩
  have hlift := rangeMoment_primePow_congr_two_digits p a (k - 1) hp (by omega) he
  have hmul := dvd_sub hvanish hlift
  rw [sub_sub_cancel, pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ (by positivity : (p : ℤ) ≠ 0))]
    at hmul
  rwa [show k - 1 = n - 3 by dsimp [k]; omega] at hmul

private theorem sum_mul_mod {R : Type*} [AddCommMonoid R]
    (p g : ℕ) (hp : 0 < p) (hc : p.Coprime g) (f : ℕ → R) :
    (∑ i ∈ range p, f (g * i % p)) = ∑ i ∈ range p, f i := by
  let r (i : ℕ) := g * i % p
  have hinj : Set.InjOn r (range p : Set ℕ) := by
    intro i hi j hj hh
    have hm : i ≡ j [MOD p] := Nat.ModEq.cancel_left_of_coprime hc hh
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hi), Nat.mod_eq_of_lt (mem_range.mp hj)] using hm
  have himage : (range p).image r = range p := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i, _, rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.mod_lt _ hp)
    · rw [card_image_of_injOn hinj]
  calc
    _ = ∑ i ∈ (range p).image r, f i := (sum_image hinj).symm
    _ = _ := by rw [himage]

private def carryMoment (R : Type*) [CommRing R] (p g k : ℕ) : R :=
  ∑ i ∈ range p, (↑(g * i / p) : R) * (i : R) ^ k

private theorem multiplier_moment {R : Type*} [CommRing R] (p g k : ℕ)
    (hp : 0 < p) (hcop : p.Coprime g) (hk : k ≠ 0) (hz : (p : R) ^ 2 = 0) :
    rangeMoment R p k = (g : R) ^ k * rangeMoment R p k -
      (k : R) * (p : R) * (g : R) ^ (k - 1) * carryMoment R p g (k - 1) := by
  have hterm (i : ℕ) : (↑(g * i % p) : R) ^ k =
      (g : R) ^ k * (i : R) ^ k -
      ((k : R) * (p : R) * (g : R) ^ (k - 1)) * ((↑(g * i / p) : R) * (i : R) ^ (k - 1)) := by
    have hi : (↑(g * i % p) : R) = (g : R) * (i : R) + -(p : R) * (↑(g * i / p) : R) := by
      have hh := congrArg (fun x : ℕ => (x : R)) (Nat.mod_add_div (g * i) p)
      push_cast at hh
      linear_combination hh
    have hc : (-(p : R) * (↑(g * i / p) : R)) ^ 2 = 0 := by
      rw [mul_pow, neg_sq, hz, zero_mul]
    rw [hi, add_comm, ← one_mul ((-(p : R) * (↑(g * i / p) : R) + (g : R) * (i : R)) ^ k)]
    rw [mul_add_pow_truncated _ _ 1 (l := 2) (by omega) (by simpa only [one_mul] using hc)]
    simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, Nat.sub_zero,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, mul_one, zero_add, mul_pow]
    ring
  unfold rangeMoment carryMoment
  conv_lhs => rw [← sum_mul_mod p g hp hcop (fun i => (i : R) ^ k)]
  simp only [hterm, sum_sub_distrib, ← mul_sum]

private theorem doubling_moment {R : Type*} [CommRing R] (p k : ℕ)
    (hp : 0 < p) (ho : Odd p) (hk : k ≠ 0) (hz : (p : R) ^ 2 = 0) :
    rangeMoment R p k = (2 : R) ^ k * rangeMoment R p k -
      (k : R) * (p : R) * (2 : R) ^ (k - 1) * carryMoment R p 2 (k - 1) :=
  multiplier_moment p 2 k hp ho.coprime_two_right hk hz

private theorem map_carryMoment {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p g k : ℕ) : f (carryMoment R p g k) = carryMoment S p g k := by
  simp [carryMoment, map_sum]

private theorem carryMoment_add_period (p g e j : ℕ) [Fact p.Prime] (he : e ≠ 0) :
    carryMoment (ZMod p) p g (e + j * (p - 1)) = carryMoment (ZMod p) p g e := by
  unfold carryMoment
  apply sum_congr rfl
  intro i hi
  by_cases hz : i = 0
  · subst i
    simp [he]
  · have hin : (i : ZMod p) ≠ 0 := by
      intro hh
      exact hz (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hh) (mem_range.mp hi))
    rw [pow_add, pow_mul', ZMod.pow_card_sub_one_eq_one hin, one_pow, mul_one]

private theorem sum_squares_polynomial (p : ℕ) :
    6 * rangeMoment ℤ p 2 = (p : ℤ) * ((p : ℤ) - 1) * (2 * (p : ℤ) - 1) := by
  induction p with
  | zero => simp [rangeMoment]
  | succ p ih =>
    simp only [rangeMoment, sum_range_succ, Nat.cast_succ] at *
    linear_combination ih

private theorem prime_square_not_dvd_second_moment (p : ℕ) [Fact p.Prime] :
    ¬ (p : ℤ) ^ 2 ∣ rangeMoment ℤ p 2 := by
  intro h
  have hh := dvd_mul_of_dvd_right h (6 : ℤ)
  rw [sum_squares_polynomial, pow_succ' _ 1, pow_one,
    mul_assoc (p : ℤ), mul_dvd_mul_iff_left (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p : ℤ) ≠ 0)] at hh
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hh
  change Int.castRingHom (ZMod p) _ = 0 at he
  simp only [map_mul, map_sub, map_natCast, map_one, map_ofNat, ZMod.natCast_self,
    mul_zero, zero_sub, neg_mul_neg, one_mul] at he
  exact one_ne_zero he

private theorem prime_dvd_carry_of_square_dvd_moment (p g k : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hk : k ≠ 0) (hkp : ¬ p ∣ k) (hgp : ¬ p ∣ g)
    (hd : (p : ℤ) ^ 2 ∣ rangeMoment ℤ p k) :
    (p : ℤ) ∣ carryMoment ℤ p g (k - 1) := by
  let R := ZMod (p ^ 2)
  have hp0 : (p : ℤ) ≠ 0 := by positivity
  have hz : (p : R) ^ 2 = 0 := by
    change (p : ZMod (p ^ 2)) ^ 2 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hs : rangeMoment R p k = 0 := by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (rangeMoment ℤ p k) (p ^ 2)).mpr
      (by simpa only [Nat.cast_pow] using hd)
    change Int.castRingHom R (rangeMoment ℤ p k) = 0 at hh
    rwa [map_rangeMoment] at hh
  have hunitg : IsUnit (g : R) := (ZMod.isUnit_natCast_iff_not_dvd_pow
    (Fact.out : p.Prime) (by decide : 0 < 2)).mpr hgp
  have hunitk : IsUnit (k : R) := (ZMod.isUnit_natCast_iff_not_dvd_pow
    (Fact.out : p.Prime) (by decide : 0 < 2)).mpr hkp
  have hcop := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hgp
  have hpair := multiplier_moment p g k (by omega) hcop hk hz
  rw [hs, mul_zero, zero_sub] at hpair
  have hmul : (k : R) * (g : R) ^ (k - 1) * ((p : R) * carryMoment R p g (k - 1)) = 0 := by
    linear_combination hpair
  have hc := (hunitk.mul (hunitg.pow _)).mul_left_cancel (hmul.trans (mul_zero _).symm)
  have hcast : Int.castRingHom R ((p : ℤ) * carryMoment ℤ p g (k - 1)) = 0 := by
    simpa only [map_mul, map_natCast, map_carryMoment] using hc
  have hprod := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mp hcast
  rwa [Nat.cast_pow, pow_succ' _ 1, pow_one, mul_dvd_mul_iff_left hp0] at hprod

/-- An exponent reducing to two modulo p−1 and coprime to p
cannot give a complete residue moment divisible by p². -/
theorem prime_square_not_dvd_moment_exponent_two (p j : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hkp : ¬ p ∣ 2 + j * (p - 1)) :
    ¬ (p : ℤ) ^ 2 ∣ rangeMoment ℤ p (2 + j * (p - 1)) := by
  intro hd
  have hc := prime_dvd_carry_of_square_dvd_moment p 2 (2 + j * (p - 1)) hp (by omega) hkp
    (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega) hd
  rw [show 2 + j * (p - 1) - 1 = 1 + j * (p - 1) by omega] at hc
  have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hc
  change Int.castRingHom (ZMod p) (carryMoment ℤ p 2 (1 + j * (p - 1))) = 0 at hcast
  rw [map_carryMoment, carryMoment_add_period p 2 1 j (by decide), ← map_carryMoment (Int.castRingHom (ZMod p))]
    at hcast
  have hc1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast
  let R := ZMod (p ^ 2)
  have hz : (p : R) ^ 2 = 0 := by
    change (p : ZMod (p ^ 2)) ^ 2 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  obtain ⟨z, hz'⟩ := hc1
  have hcz := congrArg (Int.castRingHom R) hz'
  simp only [map_carryMoment, map_mul, map_natCast] at hcz
  have hcarry : (p : R) * carryMoment R p 2 1 = 0 := by
    rw [hcz]
    linear_combination (z : R) * hz
  have ho : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hpair := doubling_moment p 2 (by omega) ho (by decide) hz
  have hs : (3 : R) * rangeMoment R p 2 = 0 := by
    linear_combination -hpair + 4 * hcarry
  have hp3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
  have hu : IsUnit (3 : R) := (ZMod.isUnit_natCast_iff_not_dvd_pow
    (Fact.out : p.Prime) (by decide : 0 < 2)).mpr hp3
  have hzero := hu.mul_left_cancel (hs.trans (mul_zero _).symm)
  apply prime_square_not_dvd_second_moment p
  rw [← Nat.cast_pow]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change Int.castRingHom R (rangeMoment ℤ p 2) = 0
  rwa [map_rangeMoment]

/-- Quartic vanishing for the original exponent n−2 forces a complete
prime moment to vanish modulo p³ at every exact factor with p ≥ 5. -/
theorem prime_cube_dvd_of_quartic_zero (n p a t : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (ht : 0 < t)
    (hfactor : n = p ^ (a + 1) * t) (htp : t.Coprime p)
    (hd : n ^ 4 ∣ (∑ i ∈ Ico 1 n, i ^ (n - 2))) :
    (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (n - 3) := by
  refine prime_cube_dvd_of_quartic_zero_of_nonexceptional n p a t hn ho hp ht hfactor htp ?_ hd
  rintro ⟨j, hj⟩
  have he : n - 3 = 2 + j * (p - 1) := by
    rw [Nat.mul_comm j]
    omega
  have hpn : p ∣ n := ⟨p ^ a * t, by rw [hfactor, pow_succ', mul_assoc]⟩
  have hpe : ¬ p ∣ 2 + j * (p - 1) := by
    rw [← he]
    intro h
    have hh := Nat.dvd_sub hpn h
    rw [show n - (n - 3) = 3 by omega] at hh
    have := Nat.le_of_dvd (by decide : 0 < 3) hh
    omega
  have hs := prime_square_dvd_of_quartic_zero n p a t hn ho hp ht hfactor htp hd
  rw [he] at hs
  exact prime_square_not_dvd_moment_exponent_two p j hp hpe hs

private theorem primePow_not_dvd_exceptional_moment (p a k : ℕ) [Fact p.Prime]
    (hp : 3 ≤ p) (hk : 2 ≤ k) (hdiv : p - 1 ∣ k) :
    ¬ (p : ℤ) ^ (a + 1) ∣ rangeMoment ℤ (p ^ (a + 1)) k := by
  intro hh
  have hs := dvd_sub hh (rangeMoment_primePow_congr p a k hp hk)
  rw [sub_sub_cancel, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (by positivity : (p : ℤ) ≠ 0))]
    at hs
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hs
  change Int.castRingHom (ZMod p) (rangeMoment ℤ p k) = 0 at hz
  rw [map_rangeMoment, rangeMoment_prime p k (by omega), if_pos hdiv, neg_eq_zero] at hz
  exact one_ne_zero hz

/-- A positive odd power sum with exceptional even exponent at one
prime divisor fails divisibility already at the square of that factor. -/
theorem not_local_square_dvd_of_exceptional (p a t k : ℕ) [Fact p.Prime]
    (hp : 3 ≤ p) (ht : 0 < t) (hk : 3 ≤ k) (ho : Odd k)
    (htp : t.Coprime p) (hkp : k.Coprime p) (he : p - 1 ∣ k - 1) :
    ¬ (p ^ (a + 1)) ^ 2 ∣ ∑ i ∈ Ico 1 (p ^ (a + 1) * t), i ^ k := by
  intro hd
  let q := p ^ (a + 1)
  let R := ZMod (q ^ 2)
  have hq : 0 < q := pow_pos (by omega) _
  have hn := Nat.mul_pos hq ht
  have hzero : (q : R) ^ 2 = 0 := by
    change (q : ZMod (q ^ 2)) ^ 2 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hnzero : (↑(q * t) : R) ^ 2 = 0 := by rw [Nat.cast_mul, mul_pow, hzero, zero_mul]
  have hs := (ZMod.natCast_eq_zero_iff _ (q ^ 2)).mpr hd
  push_cast at hs
  change powerSum R (q * t) k = 0 at hs
  rw [powerSum_eq_rangeMoment hn (by omega : k ≠ 0)] at hs
  have hpair := odd_rangeMoment_linear (q * t) k hn hk ho hnzero
  rw [hs, mul_zero, Nat.cast_mul] at hpair
  have hu₁ : IsUnit (k : R) := (ZMod.isUnit_iff_coprime _ _).mpr ((hkp.pow_right _).pow_right _)
  have hu₂ : IsUnit (t : R) := (ZMod.isUnit_iff_coprime _ _).mpr ((htp.pow_right _).pow_right _)
  have hscaled : (q : R) * rangeMoment R (q * t) (k - 1) = 0 := by
    have hh : ((k : R) * (t : R)) * ((q : R) * rangeMoment R (q * t) (k - 1)) = 0 := by
      linear_combination -hpair
    exact (hu₁.mul hu₂).mul_left_cancel (hh.trans (mul_zero _).symm)
  have hblock := scaled_rangeMoment_blocks q t (k - 1) (q : R) (by omega)
    (by rw [← pow_succ', pow_succ _ 3, pow_succ _ 2, hzero, zero_mul, zero_mul])
  have hblock' : (q : R) * rangeMoment R (q * t) (k - 1) =
      (t : R) * ((q : R) * rangeMoment R q (k - 1)) := by
    linear_combination hblock +
      (↑(k - 1) : R) * rangeMoment R t 1 * rangeMoment R q (k - 1 - 1) * hzero +
      (↑((k - 1).choose 2) : R) * (q : R) * rangeMoment R t 2 *
        rangeMoment R q (k - 1 - 2) * hzero
  have hz := hu₂.mul_left_cancel ((hblock'.symm.trans hscaled).trans (mul_zero _).symm)
  have hc : Int.castRingHom R ((q : ℤ) * rangeMoment ℤ q (k - 1)) = 0 := by
    simpa only [map_mul, map_natCast, map_rangeMoment] using hz
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ 2)).mp hc
  rw [Nat.cast_pow, pow_succ' _ 1, pow_one, mul_dvd_mul_iff_left (by positivity : (q : ℤ) ≠ 0)] at hdiv
  exact primePow_not_dvd_exceptional_moment p a (k - 1) hp (by omega) he hdiv

private theorem exact_prime_factor_exists (n p : ℕ) [Fact p.Prime]
    (hn : n ≠ 0) (hpn : p ∣ n) :
    ∃ a t : ℕ, n = p ^ (a + 1) * t ∧ 0 < t ∧ t.Coprime p := by
  let hprime : p.Prime := Fact.out
  have ha := hprime.factorization_pos_of_dvd hn hpn
  refine ⟨n.factorization p - 1, ordCompl[p] n, ?_,
    Nat.ordCompl_pos p hn, (Nat.coprime_ordCompl hprime hn).symm⟩
  rw [show n.factorization p - 1 + 1 = n.factorization p by omega]
  exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm

/-- At each prime divisor, the class n−3 = 0 modulo p−1 obstructs
quartic vanishing. In particular every odd multiple of 3 is excluded. -/
theorem not_quartic_zero_of_exceptional_prime (n p : ℕ) [Fact p.Prime]
    (hn : 5 ≤ n) (ho : Odd n) (hp : 3 ≤ p) (hpn : p ∣ n)
    (he : p - 1 ∣ n - 3) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  intro hd
  obtain ⟨a, t, hfactor, ht, htp⟩ := exact_prime_factor_exists n p (by omega) hpn
  let q := p ^ (a + 1)
  have hqn : q ∣ n := ⟨t, hfactor⟩
  have hd' : q ^ 2 ∣ ∑ i ∈ Ico 1 (q * t), i ^ (n - 2) := by
    rw [← hfactor]
    exact (pow_dvd_pow_of_dvd_of_le hqn (by decide : 2 ≤ 4)).trans hd
  have hodd : Odd (n - 2) := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j - 1, by omega⟩
  have hkp : (n - 2).Coprime p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (by
    intro hh
    have hh' := Nat.dvd_sub hpn hh
    rw [show n - (n - 2) = 2 by omega] at hh'
    have := Nat.le_of_dvd (by decide : 0 < 2) hh'
    omega)).symm
  exact not_local_square_dvd_of_exceptional p a t (n - 2) hp ht (by omega) hodd htp hkp
    (by rwa [show n - 2 - 1 = n - 3 by omega]) hd'

/-- The arithmetic obstruction at 3, including the small endpoint n = 3. -/
theorem three_not_dvd_of_quartic_zero (n : ℕ) (hn : 1 < n) (ho : Odd n)
    (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) : ¬ 3 ∣ n := by
  intro h3
  by_cases hn' : 5 ≤ n
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have he : 3 - 1 ∣ n - 3 := by
      obtain ⟨j, hj⟩ := ho
      exact ⟨j - 1, by omega⟩
    exact not_quartic_zero_of_exceptional_prime n 3 hn' ho (by decide) h3 he hd
  · have hsmall : n = 3 := by
      obtain ⟨j, hj⟩ := ho
      omega
    subst n
    exact (by decide : ¬ 3 ^ 4 ∣ ∑ i ∈ Ico 1 3, i ^ (3 - 2)) hd

/-- Every prime divisor of an odd quartic zero is at least five and
its complete residue moment vanishes modulo its cube. -/
theorem prime_obstructions_of_quartic_zero (n : ℕ) (hn : 1 < n) (ho : Odd n)
    (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ¬ 3 ∣ n ∧ ∀ p : ℕ, p.Prime → p ∣ n →
      5 ≤ p ∧ (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (n - 3) := by
  refine ⟨three_not_dvd_of_quartic_zero n hn ho hd, ?_⟩
  have hn' : 7 ≤ n := by
    by_contra! h
    obtain ⟨j, hj⟩ := ho
    have hsmall : n = 3 ∨ n = 5 := by omega
    rcases hsmall with rfl | rfl
    · exact three_not_dvd_of_quartic_zero 3 (by decide) (by decide) hd (dvd_refl 3)
    · exact (by decide : ¬ 5 ^ 4 ∣ ∑ i ∈ Ico 1 5, i ^ (5 - 2)) hd
  intro p hprime hpn
  have hp : 5 ≤ p := by
    have h2 := hprime.two_le
    by_contra! h
    have hsmall : p = 2 ∨ p = 3 ∨ p = 4 := by omega
    rcases hsmall with rfl | rfl | rfl
    · obtain ⟨j, hj⟩ := ho
      omega
    · exact three_not_dvd_of_quartic_zero n hn ho hd hpn
    · exact (by decide : ¬ Nat.Prime 4) hprime
  let : Fact p.Prime := ⟨hprime⟩
  obtain ⟨a, t, hfactor, ht, htp⟩ := exact_prime_factor_exists n p (by omega) hpn
  exact ⟨hp, prime_cube_dvd_of_quartic_zero n p a t hn' ho hp ht hfactor htp hd⟩

/-- The upper even moment must vanish modulo the cube of each
exact prime-power factor. -/
theorem primePower_cube_dvd_of_quartic_zero (n p a t : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (ht : 0 < t)
    (hfactor : n = p ^ (a + 1) * t) (htp : t.Coprime p)
    (hd : n ^ 4 ∣ (∑ i ∈ Ico 1 n, i ^ (n - 2))) :
    ((p : ℤ) ^ (a + 1)) ^ 3 ∣ rangeMoment ℤ (p ^ (a + 1)) (n - 3) := by
  let q := p ^ (a + 1)
  have hqn : q ∣ n := ⟨t, hfactor⟩
  have hpn : p ∣ n := (show p ∣ q by simp [q, pow_succ]).trans hqn
  obtain ⟨h24, hkp⟩ := quartic_coprime_coefficients n p hn hp hpn
  have hexp : ¬ p - 1 ∣ n - 5 := by
    rintro ⟨j, hj⟩
    have he : n - 3 = 2 + j * (p - 1) := by rw [Nat.mul_comm j]; omega
    have hpe : ¬ p ∣ 2 + j * (p - 1) := by
      rw [← he]
      intro h
      have hh := Nat.dvd_sub hpn h
      rw [show n - (n - 3) = 3 by omega] at hh
      have := Nat.le_of_dvd (by decide : 0 < 3) hh
      omega
    have hs := prime_square_dvd_of_quartic_zero n p a t hn ho hp ht hfactor htp hd
    rw [he] at hs
    exact prime_square_not_dvd_moment_exponent_two p j hp hpe hs
  have hodd : Odd (n - 2) := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j - 1, by omega⟩
  have hlocal : q ^ 4 ∣ (∑ i ∈ Ico 1 (q * t), i ^ (n - 2)) := by
    rw [← hfactor]
    exact (pow_dvd_pow_of_dvd hqn 4).trans hd
  have hres := (local_quartic_dvd_iff_upper_moment p a t (n - 2) (by omega) ht (by omega)
    hodd h24 htp hkp (by rwa [show n - 2 - 3 = n - 5 by omega])).mp hlocal
  rwa [show n - 2 - 1 = n - 3 by omega, Nat.cast_pow] at hres

private theorem lower_nonexceptional_of_prime_square (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (hp : 5 ≤ p) (hpn : p ∣ n)
    (hc : (p : ℤ) ^ 2 ∣ rangeMoment ℤ p (n - 3)) :
    ¬ p - 1 ∣ n - 5 := by
  rintro ⟨j, hj⟩
  have he : n - 3 = 2 + j * (p - 1) := by
    rw [Nat.mul_comm j]
    omega
  have hpe : ¬ p ∣ 2 + j * (p - 1) := by
    rw [← he]
    intro h
    have hh := Nat.dvd_sub hpn h
    rw [show n - (n - 3) = 3 by omega] at hh
    have := Nat.le_of_dvd (by decide : 0 < 3) hh
    omega
  apply prime_square_not_dvd_moment_exponent_two p j hp hpe
  rw [← he]
  exact hc

/-- The simultaneous local tests suffice for quartic vanishing. -/
theorem quartic_zero_of_local_tests (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n →
      5 ≤ p ∧ (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (n - 3))
    (hpower : ∀ p a t : ℕ, p.Prime → n = p ^ (a + 1) * t → 0 < t → t.Coprime p →
      ((p : ℤ) ^ (a + 1)) ^ 3 ∣ rangeMoment ℤ (p ^ (a + 1)) (n - 3)) :
    n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hpk
  by_cases hk0 : k = 0
  · simp [hk0]
  have hpn : p ∣ n :=
    hp.dvd_of_dvd_pow ((dvd_pow_self p hk0).trans hpk)
  obtain ⟨hp5, hcube⟩ := hprime p hp hpn
  have : Fact p.Prime := ⟨hp⟩
  let a := n.factorization p - 1
  let t := ordCompl[p] n
  have ha : a + 1 = n.factorization p :=
    Nat.sub_add_cancel (hp.factorization_pos_of_dvd (by omega) hpn)
  have ht : 0 < t := Nat.ordCompl_pos p (by omega)
  have htp : t.Coprime p := (Nat.coprime_ordCompl hp (by omega)).symm
  have hfactor : n = p ^ (a + 1) * t := by
    rw [ha]
    exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  obtain ⟨h24, hkp⟩ := quartic_coprime_coefficients n p hn hp5 hpn
  have hodd : Odd (n - 2) := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j - 1, by omega⟩
  have he := lower_nonexceptional_of_prime_square n p hn hp5 hpn
    ((pow_dvd_pow _ (by decide : 2 ≤ 3)).trans hcube)
  have hlocal := (local_quartic_dvd_iff_upper_moment p a t (n - 2) (by omega) ht
    (by omega) hodd h24 htp hkp (by rwa [show n - 2 - 3 = n - 5 by omega])).mpr
    (by simpa only [Nat.cast_pow, show n - 2 - 1 = n - 3 by omega] using hpower p a t hp hfactor ht htp)
  rw [← hfactor, ← pow_mul, ha] at hlocal
  have hk : k ≤ n.factorization p * 4 := by
    have hh := (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ (by omega : n ≠ 0))).mp hpk
    simpa [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, Nat.mul_comm] using hh
  exact (pow_dvd_pow _ hk).trans hlocal

/-- The extra prime-power tests are redundant for squarefree n. -/
theorem quartic_zero_iff_squarefree_prime_tests (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hs : Squarefree n) :
    n ^ 4 ∣ (∑ i ∈ Ico 1 n, i ^ (n - 2)) ↔
      ∀ p : ℕ, p.Prime → p ∣ n →
        5 ≤ p ∧ (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (n - 3) := by
  constructor
  · intro h
    exact (prime_obstructions_of_quartic_zero n (by omega) ho h).2
  · intro h
    apply quartic_zero_of_local_tests n hn ho h
    intro p a t hp hfactor _ _
    have hpn : p ^ (a + 1) ∣ n := ⟨t, hfactor⟩
    have hexp := (hp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp hpn
    have hsq := (Nat.squarefree_iff_factorization_le_one (by omega : n ≠ 0)).mp hs p
    have ha : a = 0 := by omega
    subst a
    simp only [Nat.zero_add, pow_one] at hpn ⊢
    exact (h p hp hpn).2

private theorem primeMoment_dvd_of_power_cube_dvd (p a k r : ℕ)
    (hp : 0 < p) (hr : a + r ≤ (a + 1) * 3)
    (hcongr : (p : ℤ) ^ (a + r) ∣
      rangeMoment ℤ (p ^ (a + 1)) k - (p : ℤ) ^ a * rangeMoment ℤ p k)
    (hd : ((p : ℤ) ^ (a + 1)) ^ 3 ∣ rangeMoment ℤ (p ^ (a + 1)) k) :
    (p : ℤ) ^ r ∣ rangeMoment ℤ p k := by
  rw [← pow_mul] at hd
  have hh := dvd_sub ((pow_dvd_pow (p : ℤ) hr).trans hd) hcongr
  rw [sub_sub_cancel, pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ (by positivity : (p : ℤ) ≠ 0))]
    at hh
  exact hh

/-- On odd numbers coprime to 3, the exact prime-power tests imply
the small-prime cube tests. -/
theorem prime_tests_of_primePower_tests (n : ℕ) (hn : 7 ≤ n) (ho : Odd n) (h3 : ¬ 3 ∣ n)
    (hpower : ∀ p a t : ℕ, p.Prime → n = p ^ (a + 1) * t → 0 < t → t.Coprime p →
      ((p : ℤ) ^ (a + 1)) ^ 3 ∣ rangeMoment ℤ (p ^ (a + 1)) (n - 3)) :
    ∀ p : ℕ, p.Prime → p ∣ n → 5 ≤ p ∧ (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (n - 3) := by
  intro p hprime hpn
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨j, hj⟩ := ho
    omega
  have hp3 : p ≠ 3 := by rintro rfl; exact h3 hpn
  have hp5 : 5 ≤ p := by
    obtain ⟨j, hj⟩ := hprime.odd_of_ne_two hp2
    have := hprime.two_le
    omega
  have hEven : Even (n - 3) := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j - 1, by omega⟩
  let : Fact p.Prime := ⟨hprime⟩
  obtain ⟨a, t, hfactor, ht, htp⟩ := exact_prime_factor_exists n p (by omega) hpn
  have hd := hpower p a t hprime hfactor ht htp
  have h2 := primeMoment_dvd_of_power_cube_dvd p a (n - 3) 2 (by omega) (by omega)
    (rangeMoment_primePow_congr_two_digits p a (n - 3) hp5 (by omega) hEven) hd
  have he := lower_nonexceptional_of_prime_square n p hn hp5 hpn h2
  exact ⟨hp5, primeMoment_dvd_of_power_cube_dvd p a (n - 3) 3 (by omega) (by omega)
    (rangeMoment_primePow_congr_sharp p a (n - 3) hp5 (by omega) hEven
      (by rwa [show n - 3 - 2 = n - 5 by omega])) hd⟩

/-- For odd n ≥ 7 the exact prime-power tests, together with the
obstruction at 3, characterize quartic vanishing. -/
theorem quartic_zero_iff_primePower_tests (n : ℕ) (hn : 7 ≤ n) (ho : Odd n) :
    n ^ 4 ∣ (∑ i ∈ Ico 1 n, i ^ (n - 2)) ↔
      (¬ 3 ∣ n) ∧
        ∀ p a t : ℕ, p.Prime → n = p ^ (a + 1) * t → 0 < t → t.Coprime p →
          ((p : ℤ) ^ (a + 1)) ^ 3 ∣ rangeMoment ℤ (p ^ (a + 1)) (n - 3) := by
  constructor
  · intro hd
    obtain ⟨h3, hprime⟩ := prime_obstructions_of_quartic_zero n (by omega) ho hd
    refine ⟨h3, ?_⟩
    intro p a t hp hfactor ht htp
    have : Fact p.Prime := ⟨hp⟩
    have hpn : p ∣ n := ⟨p ^ a * t, by rw [hfactor, pow_succ', mul_assoc]⟩
    exact primePower_cube_dvd_of_quartic_zero n p a t hn ho (hprime p hp hpn).1 ht hfactor htp hd
  · rintro ⟨h3, hpower⟩
    exact quartic_zero_of_local_tests n hn ho (prime_tests_of_primePower_tests n hn ho h3 hpower) hpower

/-- The nonzero residue terms are units modulo every power of the prime. -/
private theorem prime_pow_test_mod_totient (p a k : ℕ) [Fact p.Prime] (hk : k ≠ 0) :
    (p : ℤ) ^ a ∣ rangeMoment ℤ p k ↔
      (p : ℤ) ^ a ∣ powerSum ℤ p (k % (p ^ a).totient) := by
  let R := ZMod (p ^ a)
  have hp : p.Prime := Fact.out
  have he (i : ℕ) (hi : i ∈ Ico 1 p) :
      (i : R) ^ k = (i : R) ^ (k % (p ^ a).totient) := by
    have hndvd : ¬ p ∣ i := fun h =>
      (not_lt_of_ge (Nat.le_of_dvd (mem_Ico.mp hi).1 h)) (mem_Ico.mp hi).2
    have hcop : i.Coprime p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
    obtain ⟨u, hu⟩ : IsUnit (i : R) :=
      (ZMod.isUnit_iff_coprime _ _).mpr (hcop.pow_right a)
    have hpow := congrArg Units.val (ZMod.pow_totient u)
    change (↑u : R) ^ (p ^ a).totient = 1 at hpow
    rw [hu] at hpow
    conv_lhs => rw [← Nat.mod_add_div k (p ^ a).totient, pow_add, pow_mul,
      hpow, one_pow, mul_one]
  rw [← powerSum_eq_rangeMoment hp.pos hk]
  simp only [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change Int.castRingHom R (powerSum ℤ p k) = 0 ↔
    Int.castRingHom R (powerSum ℤ p (k % (p ^ a).totient)) = 0
  simp only [powerSum, map_sum, map_pow, map_natCast]
  rw [sum_congr rfl he]

/-- The prime-cube test only needs the exponent modulo the totient
of p³. The zero residue may be removed because the original exponent
is positive. -/
theorem prime_cube_test_mod_totient (p k : ℕ) [Fact p.Prime] (hk : k ≠ 0) :
    (p : ℤ) ^ 3 ∣ rangeMoment ℤ p k ↔
      (p : ℤ) ^ 3 ∣ powerSum ℤ p (k % (p ^ 3).totient) :=
  prime_pow_test_mod_totient p 3 k hk

/-- An alignment condition for a divisor of d*s can be checked on the
cofactor s by cancelling d and dividing the modulus by its gcd with d. -/
theorem cofactor_alignment_iff (d s m : ℕ) (hs : 1 ≤ s) (hm : 0 < m) :
    (d * s ≡ d [MOD m]) ↔ m / m.gcd d ∣ s - 1 := by
  let g := m.gcd d
  constructor
  · intro h
    have hc : s ≡ 1 [MOD m / g] := by
      apply Nat.ModEq.cancel_left_div_gcd hm
      simpa only [mul_one] using h
    exact (Nat.modEq_iff_dvd' hs).mp hc.symm
  · intro h
    have hc : s ≡ 1 [MOD m / g] := ((Nat.modEq_iff_dvd' hs).mpr h).symm
    have hg := hc.mul_left' g
    rw [mul_one, mul_comm g, Nat.div_mul_cancel (Nat.gcd_dvd_left m d)] at hg
    have hd := hg.mul_left (d / g)
    rw [← mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right m d)] at hd
    exact hd

/-- The factorization exponent at p isolates the power of p in the
cofactor modulus for every positive divisor d. -/
theorem prime_cofactor_alignment_iff (d s p : ℕ) (hd : d ≠ 0) (hs : 1 ≤ s)
    (hp : p.Prime) (hpd : p ∣ d) :
    (d * s ≡ d [MOD (p ^ (2 * d.factorization p)).totient]) ↔
      p ^ (d.factorization p - 1) * (p - 1) / (p - 1).gcd d ∣ s - 1 := by
  let b := d.factorization p
  let t := d / p ^ b
  let g := p ^ b
  let M := p ^ (b - 1) * (p - 1)
  have hb : 0 < b := hp.factorization_pos_of_dvd hd hpd
  have hd' : g * t = d := Nat.mul_div_cancel' (Nat.ordProj_dvd d p)
  have hcop := Nat.coprime_ordCompl hp hd
  change p.Coprime t at hcop
  have hpred : (p - 1).Coprime p :=
    ((Nat.coprime_self_sub_right hp.one_le).mpr (Nat.coprime_one_right p)).symm
  have hgM : (p ^ (2 * b)).totient = g * M := by
    rw [show 2 * b = (b + (b - 1)) + 1 by omega, Nat.totient_prime_pow_succ hp,
      pow_add, mul_assoc]
  have hgm : M.gcd t = (p - 1).gcd d := by
    rw [Nat.gcd_comm M t]
    change t.gcd (p ^ (b - 1) * (p - 1)) = (p - 1).gcd d
    rw [Nat.gcd_mul_right_right_of_gcd_eq_one (hcop.symm.pow_right _), ← hd']
    change t.gcd (p - 1) = (p - 1).gcd (p ^ b * t)
    rw [Nat.gcd_mul_right_right_of_gcd_eq_one (hpred.pow_right _), Nat.gcd_comm]
  change d * s ≡ d [MOD (p ^ (2 * b)).totient] ↔ M / (p - 1).gcd d ∣ s - 1
  rw [hgM, ← hd', mul_assoc, Nat.ModEq.mul_left_cancel_iff' (pow_ne_zero b hp.ne_zero),
    cofactor_alignment_iff t s M hs (Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)),
    hgm]
  rw [hd']

/-- The modulus on the cofactor for all alignment conditions at a divisor d. -/
def alignedCofactorModulus (d : ℕ) : ℕ :=
  d.primeFactors.lcm fun p =>
    p ^ (d.factorization p - 1) * (p - 1) / (p - 1).gcd d

theorem aligned_cofactor_iff (d s : ℕ) (hd : d ≠ 0) (hs : 1 ≤ s) :
    (∀ p : ℕ, p.Prime → p ∣ d →
      d * s ≡ d [MOD (p ^ (2 * d.factorization p)).totient]) ↔
      alignedCofactorModulus d ∣ s - 1 := by
  simp only [alignedCofactorModulus, Finset.lcm_dvd_iff, Nat.mem_primeFactors_of_ne_zero hd]
  exact forall_congr' fun p => ⟨
    fun h hp => (prime_cofactor_alignment_iff d s p hd hs hp.1 hp.2).mp (h hp.1 hp.2),
    fun h hp hpd => (prime_cofactor_alignment_iff d s p hd hs hp hpd).mpr (h ⟨hp, hpd⟩)⟩

/-- For a squarefree divisor, the p factor of the alignment modulus
is automatic. Only the residue modulo p−1 needs to be tested. -/
theorem squarefree_alignment_iff (n d : ℕ) (hd : d ≠ 0)
    (hs : Squarefree d) (hdn : d ∣ n) :
    (∀ p : ℕ, p.Prime → p ∣ d →
      n ≡ d [MOD (p ^ (2 * d.factorization p)).totient]) ↔
    (∀ p : ℕ, p.Prime → p ∣ d → n ≡ d [MOD p - 1]) := by
  have he (p : ℕ) (hp : p.Prime) (hpd : p ∣ d) :
      (n ≡ d [MOD (p ^ (2 * d.factorization p)).totient]) ↔
        n ≡ d [MOD p - 1] := by
    have hpos := hp.factorization_pos_of_dvd hd hpd
    have hle := (Nat.squarefree_iff_factorization_le_one hd).mp hs p
    have hval : d.factorization p = 1 := by omega
    rw [hval, mul_one, Nat.totient_prime_pow_succ hp 1, pow_one]
    have hcop : p.Coprime (p - 1) :=
      (Nat.coprime_self_sub_right hp.one_le).mpr (Nat.coprime_one_right p)
    have hmod : n ≡ d [MOD p] :=
      (Nat.modEq_zero_iff_dvd.mpr (hpd.trans hdn)).trans (Nat.modEq_zero_iff_dvd.mpr hpd).symm
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
    exact and_iff_right hmod
  exact forall_congr' (fun p => forall_congr' (fun hp =>
    forall_congr' (fun hpd => he p hp hpd)))

/-- A proper prime power always has an aligned divisor, namely its prime base. -/
theorem prime_pow_has_aligned_base (p a : ℕ) (hp : p.Prime) (ha : 2 ≤ a) :
    1 < p ∧ p ∣ p ^ a ∧ p < p ^ a ∧
      (∀ q : ℕ, q.Prime → q ∣ p →
        p ^ a ≡ p [MOD (q ^ (2 * p.factorization q)).totient]) := by
  have hd : p ∣ p ^ a := dvd_pow_self p (by omega)
  refine ⟨hp.one_lt, hd, ?_, ?_⟩
  · have hs : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
    nlinarith [hp.two_le]
  apply (squarefree_alignment_iff (p ^ a) p hp.ne_zero hp.squarefree hd).mpr
  intro q hq hqd
  have he : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqd
  subst q
  have hmod : p ≡ 1 [MOD p - 1] :=
    (Nat.modEq_iff_dvd' hp.one_le).mpr (dvd_refl (p - 1)) |>.symm
  have hpow : p ^ a ≡ 1 [MOD p - 1] := by simpa only [one_pow] using hmod.pow a
  exact hpow.trans hmod.symm

private theorem proper_divisor_eq_left_of_prime_mul (p q d : ℕ) (hp : 0 < p)
    (hq : q.Prime) (hd : d ∣ p * q) (hlt : d < p * q) (hpd : p ∣ d) : d = p := by
  obtain ⟨k, rfl⟩ := hpd
  have hk : k ∣ q := (Nat.dvd_of_mul_dvd_mul_left hp hd)
  rcases hq.eq_one_or_self_of_dvd k hk with h | h
  · rw [h, mul_one]
  · rw [h] at hlt
    omega

private theorem proper_divisor_of_prime_mul (p q d : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hd1 : 1 < d) (hd : d ∣ p * q) (hlt : d < p * q) : d = p ∨ d = q := by
  have hf : d.minFac.Prime := Nat.minFac_prime (by omega)
  rcases hf.dvd_mul.mp ((Nat.minFac_dvd d).trans hd) with h | h
  · have hh := (Nat.prime_dvd_prime_iff_eq hf hp).mp h
    exact Or.inl (proper_divisor_eq_left_of_prime_mul p q d hp.pos hq hd hlt (hh ▸ Nat.minFac_dvd d))
  · have hh := (Nat.prime_dvd_prime_iff_eq hf hq).mp h
    rw [mul_comm] at hd hlt
    exact Or.inr (proper_divisor_eq_left_of_prime_mul q p d hq.pos hp hd hlt (hh ▸ Nat.minFac_dvd d))

private theorem prime_mul_alignment_at_left (p q : ℕ) (hp : p.Prime) :
    (∀ r : ℕ, r.Prime → r ∣ p →
      p * q ≡ p [MOD (r ^ (2 * p.factorization r)).totient]) ↔
      q ≡ 1 [MOD p - 1] := by
  rw [squarefree_alignment_iff (p * q) p hp.ne_zero hp.squarefree (dvd_mul_right p q)]
  constructor
  · intro h
    have hc : (p - 1).Coprime p :=
      ((Nat.coprime_self_sub_right hp.one_le).mpr (Nat.coprime_one_right p)).symm
    exact Nat.ModEq.cancel_left_of_coprime hc (by simpa only [mul_one] using h p hp (dvd_refl p))
  · intro h r hr hrd
    have he := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrd
    subst r
    simpa only [mul_one] using h.mul_left p

/-- A semiprime with distinct factors p < q has an aligned proper divisor
exactly when the larger prime is one modulo p−1. -/
theorem semiprime_aligned_divisor_iff (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (∃ d : ℕ, 1 < d ∧ d ∣ p * q ∧ d < p * q ∧
      (∀ r : ℕ, r.Prime → r ∣ d →
         p * q ≡ d [MOD (r ^ (2 * d.factorization r)).totient])) ↔
      q ≡ 1 [MOD p - 1] := by
  constructor
  · rintro ⟨d, hd1, hd, hlt, halign⟩
    rcases proper_divisor_of_prime_mul p q d hp hq hd1 hd hlt with he | he
    · subst d
      exact (prime_mul_alignment_at_left p q hp).mp halign
    · subst d
      rw [mul_comm] at halign
      have h := (prime_mul_alignment_at_left q p hq).mp halign
      have hh := (Nat.modEq_iff_dvd' hp.one_le).mp h.symm
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hh
      omega
  · intro h
    refine ⟨p, hp.one_lt, dvd_mul_right p q, ?_, (prime_mul_alignment_at_left p q hp).mpr h⟩
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos

private theorem proper_divisor_of_three_prime_mul (p q r d : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hd1 : 1 < d) (hd : d ∣ p * q * r) (hlt : d < p * q * r) :
    d = p ∨ d = q ∨ d = r ∨ d = p * q ∨ d = p * r ∨ d = q * r := by
  obtain ⟨a, c, ha, hc, hac⟩ := Nat.dvd_mul.mp hd
  obtain ⟨u, v, hu, hv, huv⟩ := Nat.dvd_mul.mp ha
  have he : u * v * c = d := by rw [huv, hac]
  rcases (Nat.dvd_prime hp).mp hu with rfl | rfl <;>
    rcases (Nat.dvd_prime hq).mp hv with rfl | rfl <;>
    rcases (Nat.dvd_prime hr).mp hc with rfl | rfl <;>
    (try simp only [one_mul, mul_one] at he) <;> omega

/-- For a product of three primes, six explicit cofactor tests detect
the existence of an aligned proper divisor. -/
theorem three_prime_aligned_divisor_iff (p q r : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    (∃ d : ℕ, 1 < d ∧ d ∣ p * q * r ∧ d < p * q * r ∧
      (∀ a : ℕ, a.Prime → a ∣ d →
        p * q * r ≡ d [MOD (a ^ (2 * d.factorization a)).totient])) ↔
      alignedCofactorModulus p ∣ q * r - 1 ∨ alignedCofactorModulus q ∣ p * r - 1 ∨
      alignedCofactorModulus r ∣ p * q - 1 ∨ alignedCofactorModulus (p * q) ∣ r - 1 ∨
      alignedCofactorModulus (p * r) ∣ q - 1 ∨ alignedCofactorModulus (q * r) ∣ p - 1 := by
  have hpq := one_lt_mul'' hp.one_lt hq.one_lt
  have hpr := one_lt_mul'' hp.one_lt hr.one_lt
  have hqr := one_lt_mul'' hq.one_lt hr.one_lt
  constructor
  · rintro ⟨d, hd1, hd, hlt, halign⟩
    have test (c : ℕ) (hc : 1 ≤ c) (he : p * q * r = d * c) :
        alignedCofactorModulus d ∣ c - 1 :=
      (aligned_cofactor_iff d c (by omega) hc).mp (he ▸ halign)
    rcases proper_divisor_of_three_prime_mul p q r d hp hq hr hd1 hd hlt with
      he | he | he | he | he | he <;> subst d
    · exact Or.inl (test _ hqr.le (by ac_rfl))
    · exact Or.inr (Or.inl (test _ hpr.le (by ac_rfl)))
    · exact Or.inr (Or.inr (Or.inl (test _ hpq.le (by ac_rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (test _ hr.one_le rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (test _ hq.one_le (by ac_rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (test _ hp.one_le (by ac_rfl))))))
  · intro h
    have witness (d c : ℕ) (hd : 1 < d) (hc : 1 < c) (he : p * q * r = d * c)
        (ht : alignedCofactorModulus d ∣ c - 1) :
        ∃ d : ℕ, 1 < d ∧ d ∣ p * q * r ∧ d < p * q * r ∧
          (∀ a : ℕ, a.Prime → a ∣ d →
            p * q * r ≡ d [MOD (a ^ (2 * d.factorization a)).totient]) := by
      rw [he]
      refine ⟨d, hd, dvd_mul_right d c, ?_, (aligned_cofactor_iff d c (by omega) hc.le).mpr ht⟩
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hc (by omega : 0 < d)
    rcases h with h | h | h | h | h | h
    · exact witness p _ hp.one_lt hqr (by ac_rfl) h
    · exact witness q _ hq.one_lt hpr (by ac_rfl) h
    · exact witness r _ hr.one_lt hpq (by ac_rfl) h
    · exact witness (p * q) _ hpq hr.one_lt rfl h
    · exact witness (p * r) _ hpr hq.one_lt (by ac_rfl) h
    · exact witness (q * r) _ hqr hp.one_lt (by ac_rfl) h

/-- The two largest distinct prime factors cannot form an aligned
divisor of a three-prime product. -/
theorem three_prime_top_pair_not_aligned (p q r : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r) :
    ¬ alignedCofactorModulus (q * r) ∣ p - 1 := by
  intro h
  have hd : q * r ≠ 0 := mul_ne_zero hq.ne_zero hr.ne_zero
  have hqr_cop : q.Coprime r := (hq.coprime_iff_not_dvd).mpr fun hrd =>
    (ne_of_lt hqr) ((Nat.prime_dvd_prime_iff_eq hq hr).mp hrd)
  have hs : Squarefree (q * r) := (Nat.squarefree_mul hqr_cop).mpr ⟨hq.squarefree, hr.squarefree⟩
  have hqd : q ∣ q * r := dvd_mul_right q r
  have ha := (aligned_cofactor_iff (q * r) p hd hp.one_le).mpr h q hq hqd
  have hc := (prime_cofactor_alignment_iff (q * r) p q hd hp.one_le hq hqd).mp ha
  have hval : (q * r).factorization q = 1 := by
    have hpos := hq.factorization_pos_of_dvd hd hqd
    have hle := (Nat.squarefree_iff_factorization_le_one hd).mp hs q
    omega
  have hqc : (q - 1).Coprime q :=
    ((Nat.coprime_self_sub_right hq.one_le).mpr (Nat.coprime_one_right q)).symm
  have hrc : (q - 1).Coprime r := ((hr.coprime_iff_not_dvd).mpr fun hrd => by
    have hl := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hrd
    omega).symm
  have hg : (q - 1).gcd (q * r) = 1 := hqc.mul_right hrc
  simp only [hval, Nat.sub_self, pow_zero, one_mul, hg, Nat.div_one] at hc
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hc
  have hp1 := hp.one_lt
  omega

private theorem prime_square_dvd_moment_of_dvd_carry (p g k : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hk : 2 ≤ k) (hgp : ¬ p ∣ g) (hgpow : (g : ZMod p) ^ k ≠ 1)
    (hc : (p : ℤ) ∣ carryMoment ℤ p g (k - 1)) :
    (p : ℤ) ^ 2 ∣ rangeMoment ℤ p k := by
  let R := ZMod (p ^ 2)
  have hprime : p.Prime := Fact.out
  have hgpos : 0 < g := Nat.pos_of_ne_zero (fun h => hgp (h ▸ dvd_zero p))
  have hge : 1 ≤ g ^ k := Nat.one_le_of_lt (pow_pos hgpos _)
  have hgdvd : ¬ p ∣ g ^ k - 1 := by
    intro h
    have hh := (ZMod.natCast_eq_zero_iff (g ^ k - 1) p).mpr h
    rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hh
    exact hgpow hh
  have hgunit : IsUnit ((g : R) ^ k - 1) := by
    have hh := (ZMod.isUnit_natCast_iff_not_dvd_pow hprime (by decide : 0 < 2)).mpr hgdvd
    rwa [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_one] at hh
  obtain ⟨z, hz⟩ := hc
  have hzero : (p : R) ^ 2 = 0 := by
    change (p : ZMod (p ^ 2)) ^ 2 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hcz := congrArg (Int.castRingHom R) hz
  simp only [map_carryMoment, map_mul, map_natCast] at hcz
  have hcarry : (p : R) * carryMoment R p g (k - 1) = 0 := by
    rw [hcz]
    linear_combination (z : R) * hzero
  have hm := multiplier_moment p g k (by omega) (hprime.coprime_iff_not_dvd.mpr hgp) (by omega) hzero
  have hmul : ((g : R) ^ k - 1) * rangeMoment R p k = 0 := by
    linear_combination -hm + (k : R) * (g : R) ^ (k - 1) * hcarry
  have hvanish := hgunit.mul_left_cancel (hmul.trans (mul_zero _).symm)
  rw [← Nat.cast_pow]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change Int.castRingHom R (rangeMoment ℤ p k) = 0
  rwa [map_rangeMoment]

private theorem prime_square_dvd_moment_add_period_iff_aux (p k j : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hk : 2 ≤ k) (hdiv : ¬ p - 1 ∣ k) :
    let e := k + j * (p - 1)
    (¬ p ∣ k → (p : ℤ) ^ 2 ∣ rangeMoment ℤ p k → (p : ℤ) ^ 2 ∣ rangeMoment ℤ p e) ∧
    (¬ p ∣ e → (p : ℤ) ^ 2 ∣ rangeMoment ℤ p e → (p : ℤ) ^ 2 ∣ rangeMoment ℤ p k) := by
  classical
  let e := k + j * (p - 1)
  obtain ⟨u, hu⟩ : ∃ u : (ZMod p)ˣ, u ^ k ≠ 1 := by
    by_contra! h
    apply hdiv
    simpa [ZMod.card] using (FiniteField.forall_pow_eq_one_iff (ZMod p) k).mp h
  let g := (u : ZMod p).val
  have hg : (g : ZMod p) = (u : ZMod p) := ZMod.natCast_zmod_val (u : ZMod p)
  have hgp : ¬ p ∣ g := by
    intro h
    have hh := (ZMod.natCast_eq_zero_iff g p).mpr h
    rw [hg] at hh
    exact Units.ne_zero u hh
  have hgk : (g : ZMod p) ^ k ≠ 1 := by
    rw [hg]
    intro h
    apply hu
    apply Units.ext
    simpa using h
  have hge : (g : ZMod p) ^ e ≠ 1 := by
    rw [hg]
    change (↑u : ZMod p) ^ (k + j * (p - 1)) ≠ 1
    rw [pow_add, pow_mul', ZMod.pow_card_sub_one_eq_one (Units.ne_zero u), one_pow, mul_one]
    exact hg ▸ hgk
  have hcarry : (p : ℤ) ∣ carryMoment ℤ p g (k - 1) ↔
      (p : ℤ) ∣ carryMoment ℤ p g (e - 1) := by
    simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change Int.castRingHom (ZMod p) (carryMoment ℤ p g (k - 1)) = 0 ↔
      Int.castRingHom (ZMod p) (carryMoment ℤ p g (e - 1)) = 0
    rw [map_carryMoment, map_carryMoment, ← carryMoment_add_period p g (k - 1) j (by omega),
      show k - 1 + j * (p - 1) = e - 1 by dsimp [e]; omega]
  constructor
  · intro hkp hd
    exact prime_square_dvd_moment_of_dvd_carry p g e (by omega) (by dsimp [e]; omega) hgp hge
      (hcarry.mp (prime_dvd_carry_of_square_dvd_moment p g k hp (by omega) hkp hgp hd))
  · intro hep hd
    exact prime_square_dvd_moment_of_dvd_carry p g k hp hk hgp hgk
      (hcarry.mpr (prime_dvd_carry_of_square_dvd_moment p g e hp (by dsimp [e]; omega) hep hgp hd))

/-- Once a nonexceptional moment vanishes modulo p², every positive
exponent in the same class modulo p−1 also vanishes modulo p². -/
theorem prime_square_dvd_moment_add_period (p k j : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hk : 2 ≤ k) (hkp : ¬ p ∣ k) (hdiv : ¬ p - 1 ∣ k)
    (hd : (p : ℤ) ^ 2 ∣ rangeMoment ℤ p k) :
    (p : ℤ) ^ 2 ∣ rangeMoment ℤ p (k + j * (p - 1)) :=
  (prime_square_dvd_moment_add_period_iff_aux p k j hp hk hdiv).1 hkp hd

private theorem scaled_moment_zero_of_square_dvd (p k : ℕ)
    (hd : (p : ℤ) ^ 2 ∣ rangeMoment ℤ p k) :
    (p : ZMod (p ^ 3)) * rangeMoment (ZMod (p ^ 3)) p k = 0 := by
  let R := ZMod (p ^ 3)
  obtain ⟨z, hz⟩ := hd
  have hh := congrArg (Int.castRingHom R) hz
  simp only [map_rangeMoment, map_mul, map_pow, map_natCast] at hh
  have hp0 : (p : R) ^ 3 = 0 := by
    change (p : ZMod (p ^ 3)) ^ 3 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  change (p : R) * rangeMoment R p k = 0
  rw [hh]
  linear_combination (z : R) * hp0

/-- After a moment passes the prime-square test, shifting by p(p−1)
preserves its full residue modulo p³. -/
theorem prime_cube_moment_add_short_period (p k : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hk : 2 ≤ k) (hkp : ¬ p ∣ k) (hdiv : ¬ p - 1 ∣ k)
    (hd : (p : ℤ) ^ 2 ∣ rangeMoment ℤ p k) :
    rangeMoment (ZMod (p ^ 3)) p (k + p * (p - 1)) =
      rangeMoment (ZMod (p ^ 3)) p k := by
  let R := ZMod (p ^ 3)
  have hprime : p.Prime := Fact.out
  have hp0 : (p : R) ^ 3 = 0 := by
    change (p : ZMod (p ^ 3)) ^ 3 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hshift : (p : ℤ) ^ 2 ∣ rangeMoment ℤ p (k + (p - 1)) := by
    simpa using prime_square_dvd_moment_add_period p k 1 hp hk hkp hdiv hd
  have hchoose : p ∣ p.choose 2 := by
    have hc := Nat.choose_succ_right_eq p 1
    rw [Nat.choose_one_right] at hc
    have hh : p ∣ p.choose 2 * 2 := by
      rw [hc]
      exact dvd_mul_right p _
    rcases hprime.dvd_mul.mp hh with h | h
    · exact h
    · have hle := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
  have hterm (i : ℕ) (hi : i ∈ Ico 1 p) :
      (i : R) ^ (k + p * (p - 1)) =
        (i : R) ^ k + (p : R) * ((i : R) ^ (k + (p - 1)) - (i : R) ^ k) := by
    have hne : (i : ZMod p) ≠ 0 := by
      intro h
      have hh := Nat.le_of_dvd (mem_Ico.mp hi).1 ((ZMod.natCast_eq_zero_iff _ _).mp h)
      exact (not_le_of_gt (mem_Ico.mp hi).2) hh
    have hpd : (p : ℤ) ∣ (i : ℤ) ^ (p - 1) - 1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      change Int.castRingHom (ZMod p) _ = 0
      simp only [map_sub, map_pow, map_one, map_natCast, sub_eq_zero]
      exact ZMod.pow_card_sub_one_eq_one hne
    obtain ⟨z, hz⟩ := hpd
    have hv := congrArg (Int.castRingHom R) hz
    simp only [map_sub, map_pow, map_one, map_mul, map_natCast] at hv
    let d := (i : R) ^ (p - 1) - 1
    have hdz : d = (p : R) * (z : R) := hv
    have hd3 : d ^ 3 = 0 := by rw [hdz, mul_pow, hp0, zero_mul]
    have hc2 : d ^ 2 * (p.choose 2 : R) = 0 := by
      obtain ⟨c, hc⟩ := hchoose
      rw [hdz, hc, Nat.cast_mul, mul_pow]
      linear_combination (z : R) ^ 2 * (c : R) * hp0
    have hbin : (d + 1) ^ p = 1 + (p : R) * d := by
      rw [← one_mul ((d + 1) ^ p)]
      rw [mul_add_pow_truncated d 1 1 (l := 3) (by omega) (by simpa only [one_mul])]
      simp only [sum_range_succ, range_zero, sum_empty, one_pow, pow_zero, pow_one,
        Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, mul_one, zero_add, hc2, add_zero]
      ring
    rw [pow_add _ k, pow_mul', ← sub_add_cancel ((i : R) ^ (p - 1)) 1, ← show
      d = (i : R) ^ (p - 1) - 1 from rfl, hbin]
    dsimp [d]
    rw [pow_add (i : R) k]
    ring
  rw [← powerSum_eq_rangeMoment hprime.pos (by omega : k + p * (p - 1) ≠ 0)]
  unfold powerSum
  change (∑ i ∈ Ico 1 p, (i : R) ^ (k + p * (p - 1))) = _
  rw [sum_congr rfl hterm]
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, mul_sub]
  rw [show (∑ i ∈ Ico 1 p, (i : R) ^ k) = rangeMoment R p k from
      powerSum_eq_rangeMoment hprime.pos (by omega),
    show (∑ i ∈ Ico 1 p, (i : R) ^ (k + (p - 1))) = rangeMoment R p (k + (p - 1)) from
      powerSum_eq_rangeMoment hprime.pos (by omega),
    scaled_moment_zero_of_square_dvd p _ hshift,
    scaled_moment_zero_of_square_dvd p _ hd]
  ring

/-- The short period can be applied repeatedly without rechecking the square test. -/
theorem prime_cube_moment_add_short_period_mul (p k j : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hk : 2 ≤ k) (hkp : ¬ p ∣ k) (hdiv : ¬ p - 1 ∣ k)
    (hd : (p : ℤ) ^ 2 ∣ rangeMoment ℤ p k) :
    rangeMoment (ZMod (p ^ 3)) p (k + j * (p * (p - 1))) =
      rangeMoment (ZMod (p ^ 3)) p k := by
  induction j with
  | zero => simp
  | succ j ih =>
    let e := k + j * (p * (p - 1))
    have hjp : p ∣ j * (p * (p - 1)) :=
      dvd_mul_of_dvd_right (dvd_mul_right p _) _
    have hjpred : p - 1 ∣ j * (p * (p - 1)) :=
      dvd_mul_of_dvd_right (dvd_mul_left (p - 1) _) _
    have hep : ¬ p ∣ e := fun h => hkp ((Nat.dvd_add_iff_left hjp).mpr h)
    have hepred : ¬ p - 1 ∣ e := fun h => hdiv ((Nat.dvd_add_iff_left hjpred).mpr h)
    have he : (p : ℤ) ^ 2 ∣ rangeMoment ℤ p e := by
      simpa only [e, Nat.mul_assoc] using
        prime_square_dvd_moment_add_period p k (j * p) hp hk hkp hdiv hd
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (prime_cube_moment_add_short_period p e hp (by dsimp [e]; omega) hep hepred he).trans ih

/-- Once the square test passes, the cube test can use the least exponent
representative modulo p(p−1), provided that representative is at least two. -/
theorem prime_cube_test_mod_short_period (p k : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hr : 2 ≤ k % (p * (p - 1))) (hkp : ¬ p ∣ k)
    (hdiv : ¬ p - 1 ∣ k) (hd : (p : ℤ) ^ 2 ∣ rangeMoment ℤ p k) :
    (p : ℤ) ^ 3 ∣ rangeMoment ℤ p k ↔
      (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (k % (p * (p - 1))) := by
  let m := p * (p - 1)
  let r := k % m
  have hp' : Nat.Prime p := Fact.out
  have hmk : r + k / m * m = k := by
    simpa only [Nat.mul_comm (k / m) m] using Nat.mod_add_div k m
  have hrp : ¬ p ∣ r := by
    intro h
    apply hkp
    rw [← hmk]
    exact Nat.dvd_add h (dvd_mul_of_dvd_right (dvd_mul_right p _) _)
  have hrpred : ¬ p - 1 ∣ r := by
    intro h
    apply hdiv
    rw [← hmk]
    exact Nat.dvd_add h (dvd_mul_of_dvd_right (dvd_mul_left (p - 1) _) _)
  have htot : (p ^ 2).totient = m := by
    rw [show (2 : ℕ) = 1 + 1 by decide, Nat.totient_prime_pow_succ hp' 1, pow_one]
  have hk : k ≠ 0 := by
    intro h
    simp [h] at hr
  change 2 ≤ r at hr
  have hds := (prime_pow_test_mod_totient p 2 k hk).mp hd
  rw [htot, powerSum_eq_rangeMoment hp'.pos (show r ≠ 0 by omega)] at hds
  have he := prime_cube_moment_add_short_period_mul p r (k / m) hp hr hrp hrpred hds
  change rangeMoment (ZMod (p ^ 3)) p (r + k / m * m) = _ at he
  rw [hmk] at he
  simp only [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change Int.castRingHom (ZMod (p ^ 3)) (rangeMoment ℤ p k) = 0 ↔
    Int.castRingHom (ZMod (p ^ 3)) (rangeMoment ℤ p r) = 0
  rw [map_rangeMoment, map_rangeMoment, he]

private theorem reduced_prime_exponent_ge_two (n p : ℕ)
    (hn : 7 ≤ n) (hp : 5 ≤ p) (hpn : p ∣ n) :
    2 ≤ (n - 3) % (p * (p - 1)) := by
  let m := p * (p - 1)
  let r := (n - 3) % m
  have hrn : r + m * ((n - 3) / m) = n - 3 := Nat.mod_add_div _ _
  have hrp : p ∣ 3 + r := by
    have hm : p ∣ m * ((n - 3) / m) := (dvd_mul_right p _).trans (dvd_mul_right m _)
    have h := Nat.dvd_sub hpn hm
    rwa [show n - m * ((n - 3) / m) = 3 + r by omega] at h
  have h := Nat.le_of_dvd (by omega : 0 < 3 + r) hrp
  change 2 ≤ r
  omega

private theorem prime_cube_test_mod_short_period_of_dvd (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (hp : 5 ≤ p) (hpn : p ∣ n) :
    (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (n - 3) ↔
      (p : ℤ) ^ 3 ∣ rangeMoment ℤ p ((n - 3) % (p * (p - 1))) := by
  have hr := reduced_prime_exponent_ge_two n p hn hp hpn
  have hsq := prime_pow_test_mod_totient p 2 (n - 3) (by omega)
  rw [show (p ^ 2).totient = p * (p - 1) by
        rw [show (2 : ℕ) = 1 + 1 by decide, Nat.totient_prime_pow_succ (Fact.out : p.Prime) 1,
          pow_one],
    powerSum_eq_rangeMoment (Fact.out : p.Prime).pos (by omega)] at hsq
  have hs : (p : ℤ) ^ 2 ∣ (p : ℤ) ^ 3 := pow_dvd_pow _ (by decide)
  have hsuff (hd : (p : ℤ) ^ 2 ∣ rangeMoment ℤ p (n - 3)) :
      (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (n - 3) ↔
        (p : ℤ) ^ 3 ∣ rangeMoment ℤ p ((n - 3) % (p * (p - 1))) := by
    have hkp : ¬ p ∣ n - 3 := by
      intro h
      have hh := Nat.dvd_sub hpn h
      rw [show n - (n - 3) = 3 by omega] at hh
      have := Nat.le_of_dvd (by decide : 0 < 3) hh
      omega
    have hdiv : ¬ p - 1 ∣ n - 3 := by
      intro h
      have hd' := (pow_dvd_pow (p : ℤ) (by decide : 1 ≤ 2)).trans hd
      rw [pow_one] at hd'
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd'
      change Int.castRingHom (ZMod p) (rangeMoment ℤ p (n - 3)) = 0 at hz
      rw [map_rangeMoment, rangeMoment_prime p (n - 3) (by omega), if_pos h, neg_eq_zero] at hz
      exact one_ne_zero hz
    exact prime_cube_test_mod_short_period p (n - 3) hp hr hkp hdiv hd
  exact ⟨fun h => (hsuff (hs.trans h)).mp h, fun h => (hsuff (hsq.mpr (hs.trans h))).mpr h⟩

/-- For squarefree inputs, the local cube tests at the least exponent
representatives modulo p(p−1) are necessary and sufficient. -/
theorem quartic_zero_iff_squarefree_reduced_prime_tests (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hs : Squarefree n) :
    n ^ 4 ∣ (∑ i ∈ Ico 1 n, i ^ (n - 2)) ↔
      ∀ p : ℕ, p.Prime → p ∣ n → 5 ≤ p ∧
        (p : ℤ) ^ 3 ∣ rangeMoment ℤ p ((n - 3) % (p * (p - 1))) := by
  rw [quartic_zero_iff_squarefree_prime_tests n hn ho hs]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  let : Fact p.Prime := ⟨hp⟩
  apply forall_congr'
  intro hpn
  exact and_congr_right (fun h5 => prime_cube_test_mod_short_period_of_dvd n p hn h5 hpn)

/-- The smaller prime's reduced exponent depends only on the cofactor
modulo p−1, represented in the interval [1, p−1]. -/
theorem semiprime_reduced_exponent_left (p q : ℕ) (hp : 5 ≤ p) (hq : 1 ≤ q) :
    (p * q - 3) % (p * (p - 1)) = p * ((q - 1) % (p - 1) + 1) - 3 := by
  let m := p - 1
  let r := (q - 1) % m + 1
  let t := (q - 1) / m
  have hr0 : 1 ≤ r := by dsimp [r]; omega
  have hrle : r ≤ m := Nat.succ_le_of_lt (Nat.mod_lt _ (by dsimp [m]; omega))
  have hq' : q = r + m * t := by
    have hh := Nat.mod_add_div (q - 1) m
    dsimp [r, t]
    omega
  have hpr : p ≤ p * r := by simpa only [mul_one] using Nat.mul_le_mul_left p hr0
  have hmul : p * q = p * r + (p * m) * t := by
    calc
      p * q = p * (r + m * t) := congrArg (p * ·) hq'
      _ = p * r + (p * m) * t := by rw [Nat.mul_add, Nat.mul_assoc]
  have he : p * q - 3 = p * r - 3 + (p * m) * t := by omega
  have hlt : p * r - 3 < p * m := by
    have hh := Nat.mul_le_mul_left p hrle
    omega
  change (p * q - 3) % (p * m) = p * r - 3
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private theorem prime_fourth_unit_shift (p i : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hi : i ∈ Ico 1 p) :
    let R := ZMod (p ^ 4)
    (i : R) ^ (p ^ 2 * (p - 1)) = 1 + (p : R) ^ 2 * ((i : R) ^ (p - 1) - 1) := by
  let R := ZMod (p ^ 4)
  have hprime : p.Prime := Fact.out
  have hp0 : (p : R) ^ 4 = 0 := by
    change (p : ZMod (p ^ 4)) ^ 4 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hcop (b : ℕ) (hb : 0 < b) (hb' : b ≤ 3) : (p ^ 2).Coprime b :=
    ((hprime.coprime_iff_not_dvd).mpr fun h => by have := Nat.le_of_dvd hb h; omega).pow_left 2
  have hchoose2 : p ^ 2 ∣ (p ^ 2).choose 2 := by
    apply (hcop 2 (by decide) (by decide)).dvd_of_dvd_mul_right
    rw [Nat.choose_succ_right_eq (p ^ 2) 1, Nat.choose_one_right]
    exact dvd_mul_right _ _
  have hchoose3 : p ^ 2 ∣ (p ^ 2).choose 3 := by
    apply (hcop 3 (by decide) (by decide)).dvd_of_dvd_mul_right
    rw [Nat.choose_succ_right_eq (p ^ 2) 2]
    exact dvd_mul_of_dvd_left hchoose2 _
  have hne : (i : ZMod p) ≠ 0 := by
    intro h
    have hh := Nat.le_of_dvd (mem_Ico.mp hi).1 ((ZMod.natCast_eq_zero_iff _ _).mp h)
    exact (not_le_of_gt (mem_Ico.mp hi).2) hh
  have hpd : (p : ℤ) ∣ (i : ℤ) ^ (p - 1) - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change Int.castRingHom (ZMod p) _ = 0
    simp only [map_sub, map_pow, map_one, map_natCast, sub_eq_zero]
    exact ZMod.pow_card_sub_one_eq_one hne
  obtain ⟨z, hz⟩ := hpd
  have hv := congrArg (Int.castRingHom R) hz
  simp only [map_sub, map_pow, map_one, map_mul, map_natCast] at hv
  let d := (i : R) ^ (p - 1) - 1
  have hdz : d = (p : R) * (z : R) := hv
  have hd4 : d ^ 4 = 0 := by rw [hdz, mul_pow, hp0, zero_mul]
  have hc2 : d ^ 2 * ((p ^ 2).choose 2 : R) = 0 := by
    obtain ⟨c, hc⟩ := hchoose2
    rw [hdz, hc, Nat.cast_mul, Nat.cast_pow, mul_pow]
    linear_combination (z : R) ^ 2 * (c : R) * hp0
  have hc3 : d ^ 3 * ((p ^ 2).choose 3 : R) = 0 := by
    obtain ⟨c, hc⟩ := hchoose3
    rw [hdz, hc, Nat.cast_mul, Nat.cast_pow, mul_pow]
    linear_combination (p : R) * (z : R) ^ 3 * (c : R) * hp0
  have hb : (d + 1) ^ (p ^ 2) = 1 + (p : R) ^ 2 * d := by
    rw [← one_mul ((d + 1) ^ (p ^ 2))]
    rw [mul_add_pow_truncated d 1 1 (l := 4) (by nlinarith) (by simpa only [one_mul])]
    simp only [sum_range_succ, range_zero, sum_empty, one_pow, pow_zero, pow_one,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, Nat.cast_pow, one_mul, mul_one,
      zero_add, hc2, hc3, add_zero]
    ring
  change (i : R) ^ (p ^ 2 * (p - 1)) = 1 + (p : R) ^ 2 * d
  rw [pow_mul', ← hb]
  congr 1
  dsimp [d]
  ring

/-- Once a prime moment passes the square test, its residue modulo p⁴
is invariant under every forward shift by p²(p−1). -/
theorem prime_fourth_moment_add_period (p k j : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hk : 2 ≤ k) (hkp : ¬ p ∣ k) (hdiv : ¬ p - 1 ∣ k)
    (hd : (p : ℤ) ^ 2 ∣ rangeMoment ℤ p k) :
    rangeMoment (ZMod (p ^ 4)) p (k + j * (p ^ 2 * (p - 1))) =
      rangeMoment (ZMod (p ^ 4)) p k := by
  by_cases hj : j = 0
  · simp [hj]
  let R := ZMod (p ^ 4)
  have hprime : p.Prime := Fact.out
  have hp0 : (p : R) ^ 4 = 0 := by
    change (p : ZMod (p ^ 4)) ^ 4 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hshift : (p : ℤ) ^ 2 ∣ rangeMoment ℤ p (k + (p - 1)) := by
    simpa using prime_square_dvd_moment_add_period p k 1 hp hk hkp hdiv hd
  have hvanish (i : ℕ) (h : (p : ℤ) ^ 2 ∣ rangeMoment ℤ p i) :
      (p : R) ^ 2 * rangeMoment R p i = 0 := by
    obtain ⟨z, hz⟩ := h
    have hh := congrArg (Int.castRingHom R) hz
    simp only [map_rangeMoment, map_mul, map_pow, map_natCast] at hh
    rw [hh]
    linear_combination (z : R) * hp0
  have hterm (i : ℕ) (hi : i ∈ Ico 1 p) :
      (i : R) ^ (k + j * (p ^ 2 * (p - 1))) =
        (i : R) ^ k + ((j : R) * (p : R) ^ 2) *
          ((i : R) ^ (k + (p - 1)) - (i : R) ^ k) := by
    let d := (p : R) ^ 2 * ((i : R) ^ (p - 1) - 1)
    have hd2 : d ^ 2 = 0 := by
      dsimp [d]
      rw [mul_pow, ← pow_mul, hp0, zero_mul]
    have hb : (1 + d) ^ j = 1 + (j : R) * d := by
      rw [add_comm 1 d, ← one_mul ((d + 1) ^ j)]
      rw [mul_add_pow_truncated d 1 1 (l := 2) (by omega) (by simpa only [one_mul])]
      simp only [sum_range_succ, range_zero, sum_empty, one_pow, pow_zero, pow_one,
        Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, mul_one, zero_add]
      ring
    rw [pow_add _ k, pow_mul', prime_fourth_unit_shift p i hp hi]
    change (i : R) ^ k * (1 + d) ^ j = _
    rw [hb, pow_add (i : R) k]
    dsimp [d]
    ring
  rw [← powerSum_eq_rangeMoment hprime.pos (by omega : k + j * (p ^ 2 * (p - 1)) ≠ 0)]
  unfold powerSum
  change (∑ i ∈ Ico 1 p, (i : R) ^ (k + j * (p ^ 2 * (p - 1)))) = _
  rw [sum_congr rfl hterm]
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, mul_sub]
  rw [show (∑ i ∈ Ico 1 p, (i : R) ^ k) = rangeMoment R p k from
      powerSum_eq_rangeMoment hprime.pos (by omega),
    show (∑ i ∈ Ico 1 p, (i : R) ^ (k + (p - 1))) = rangeMoment R p (k + (p - 1)) from
      powerSum_eq_rangeMoment hprime.pos (by omega),
    mul_assoc, mul_assoc, hvanish _ hshift, hvanish _ hd]
  ring

private theorem prime_square_moment_add_totient_mul (p k j : ℕ) [Fact p.Prime]
    (hk : k ≠ 0) :
    rangeMoment (ZMod (p ^ 2)) p (k + j * (p * (p - 1))) =
      rangeMoment (ZMod (p ^ 2)) p k := by
  let R := ZMod (p ^ 2)
  have hp : p.Prime := Fact.out
  have ht : (p ^ 2).totient = p * (p - 1) := by
    rw [show (2 : ℕ) = 1 + 1 by decide, Nat.totient_prime_pow_succ hp 1, pow_one]
  rw [← powerSum_eq_rangeMoment hp.pos (by omega : k + j * (p * (p - 1)) ≠ 0),
    ← powerSum_eq_rangeMoment hp.pos hk]
  unfold powerSum
  apply sum_congr rfl
  intro i hi
  have hndvd : ¬ p ∣ i := fun h =>
    (not_lt_of_ge (Nat.le_of_dvd (mem_Ico.mp hi).1 h)) (mem_Ico.mp hi).2
  have hcop := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  obtain ⟨u, hu⟩ : IsUnit (i : R) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (hcop.pow_right 2)
  have hpow := congrArg Units.val (ZMod.pow_totient u)
  change (↑u : R) ^ (p ^ 2).totient = 1 at hpow
  rw [hu, ht] at hpow
  rw [pow_add, pow_mul', hpow, one_pow, mul_one]

private theorem scaled_moment_congr (p a b k l : ℕ)
    (h : rangeMoment (ZMod (p ^ b)) p k = rangeMoment (ZMod (p ^ b)) p l) :
    (p : ZMod (p ^ (a + b))) ^ a * rangeMoment (ZMod (p ^ (a + b))) p k =
      (p : ZMod (p ^ (a + b))) ^ a * rangeMoment (ZMod (p ^ (a + b))) p l := by
  let R := ZMod (p ^ (a + b))
  have hd : (p : ℤ) ^ b ∣ rangeMoment ℤ p k - rangeMoment ℤ p l := by
    rw [← Nat.cast_pow]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change Int.castRingHom (ZMod (p ^ b)) _ = 0
    simp only [map_sub, map_rangeMoment, h, sub_self]
  obtain ⟨z, hz⟩ := hd
  have hh := congrArg (Int.castRingHom R) hz
  simp only [map_sub, map_rangeMoment, map_mul, map_pow, map_natCast] at hh
  have hp0 : (p : R) ^ (a + b) = 0 := by
    change (p : ZMod (p ^ (a + b))) ^ (a + b) = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  change (p : R) ^ a * rangeMoment R p k = (p : R) ^ a * rangeMoment R p l
  rw [pow_add] at hp0
  linear_combination (p : R) ^ a * hh + (z : R) * hp0

/-- The scaled repeated-prime correction has period p²(p−1) once
the prime-level square test passes. -/
theorem square_prime_moment_mod_fifth_add_period (p k j : ℕ) [Fact p.Prime]
    (hp : 7 ≤ p) (hk : 6 ≤ k) (he : Even k) (hkp : ¬ p ∣ k) (hdiv : ¬ p - 1 ∣ k)
    (hd : (p : ℤ) ^ 2 ∣ rangeMoment ℤ p k) :
    let R := ZMod (p ^ 5)
    6 * rangeMoment R (p ^ 2) (k + j * (p ^ 2 * (p - 1))) =
      6 * rangeMoment R (p ^ 2) k := by
  let R := ZMod (p ^ 5)
  let t := j * (p ^ 2 * (p - 1))
  have hp' : p.Prime := Fact.out
  have hpred_even : Even (p - 1) := by
    obtain ⟨u, hu⟩ := hp'.odd_of_ne_two (by omega)
    exact ⟨u, by omega⟩
  have ht_even : Even t := by
    change Even (j * (p ^ 2 * (p - 1)))
    rw [← Nat.mul_assoc]
    exact hpred_even.mul_left (j * p ^ 2)
  have hlarge := square_prime_moment_mod_fifth p (k + t) hp (by omega) (he.add ht_even)
  have hsmall := square_prime_moment_mod_fifth p k hp hk he
  have htop := scaled_moment_congr p 1 4 (k + t) k
    (prime_fourth_moment_add_period p k j (by omega) (by omega) hkp hdiv hd)
  have hlowmod := prime_square_moment_add_totient_mul p (k - 2) (j * p) (by omega)
  rw [Nat.mul_assoc j, ← Nat.mul_assoc p, ← pow_two] at hlowmod
  change rangeMoment (ZMod (p ^ 2)) p (k - 2 + t) =
    rangeMoment (ZMod (p ^ 2)) p (k - 2) at hlowmod
  rw [show k - 2 + t = k + t - 2 by omega] at hlowmod
  have hlow := scaled_moment_congr p 3 2 (k + t - 2) (k - 2) hlowmod
  have ht2 : (t : R) * (p : R) ^ 3 = 0 := by
    have hz : (p : R) ^ 5 = 0 := by
      change (p : ZMod (p ^ 5)) ^ 5 = 0
      rw [← Nat.cast_pow, ZMod.natCast_self]
    change ((j * (p ^ 2 * (p - 1)) : ℕ) : R) * (p : R) ^ 3 = 0
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    linear_combination (j : R) * (↑(p - 1) : R) * hz
  change (6 : R) * rangeMoment R (p ^ 2) (k + t) = 6 * rangeMoment R (p ^ 2) k
  change (6 : R) * rangeMoment R (p ^ 2) (k + t) = _ at hlarge
  change (6 : R) * rangeMoment R (p ^ 2) k = _ at hsmall
  rw [hlarge, hsmall, show k + t - 1 = k - 1 + t by omega, Nat.cast_add, Nat.cast_add]
  simp only [pow_one] at htop
  linear_combination 6 * htop +
    (k : R) * (↑(k - 1) : R) * ((p : R) ^ 2 - 1) * hlow +
    ((k : R) + (↑(k - 1) : R) + (t : R)) * ((p : R) ^ 2 - 1) *
      rangeMoment R p (k + t - 2) * ht2

/-- The fifth-power correction can be evaluated at the least representative
once the prime-level square test passes. -/
theorem square_prime_moment_mod_fifth_at_residue (p k : ℕ) [Fact p.Prime]
    (hp : 7 ≤ p) (hmin : 6 ≤ k % (p ^ 2 * (p - 1)))
    (he : Even (k % (p ^ 2 * (p - 1)))) (hkp : ¬ p ∣ k) (hdiv : ¬ p - 1 ∣ k)
    (hd : (p : ℤ) ^ 2 ∣ rangeMoment ℤ p k) :
    let R := ZMod (p ^ 5)
    6 * rangeMoment R (p ^ 2) k =
      6 * rangeMoment R (p ^ 2) (k % (p ^ 2 * (p - 1))) := by
  let m := p ^ 2 * (p - 1)
  let r := k % m
  have hp' : p.Prime := Fact.out
  change 6 ≤ r at hmin
  have hmk : r + k / m * m = k := by
    simpa only [Nat.mul_comm (k / m) m] using Nat.mod_add_div k m
  have hrp : ¬ p ∣ r := by
    intro h
    apply hkp
    rw [← hmk]
    exact Nat.dvd_add h (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)) _) _)
  have hrpred : ¬ p - 1 ∣ r := by
    intro h
    apply hdiv
    rw [← hmk]
    exact Nat.dvd_add h (dvd_mul_of_dvd_right (dvd_mul_left (p - 1) _) _)
  have htot : (p ^ 2).totient = p * (p - 1) := by
    rw [show (2 : ℕ) = 1 + 1 by decide, Nat.totient_prime_pow_succ hp' 1, pow_one]
  have hmods : (p ^ 2).totient ∣ m := by
    rw [htot]
    exact ⟨p, by dsimp [m]; ring⟩
  have hk : k ≠ 0 := by
    intro h
    simp [r, h] at hmin
  have hdr := (prime_pow_test_mod_totient p 2 k hk).mp hd
  have hdr' : (p : ℤ) ^ 2 ∣ rangeMoment ℤ p r := by
    apply (prime_pow_test_mod_totient p 2 r (by omega)).mpr
    simpa only [r, Nat.mod_mod_of_dvd k hmods] using hdr
  have hh := square_prime_moment_mod_fifth_add_period p r (k / m) hp hmin he hrp hrpred hdr'
  change (6 : ZMod (p ^ 5)) * rangeMoment (ZMod (p ^ 5)) (p ^ 2) (r + k / m * m) = _ at hh
  rwa [hmk] at hh

/-- A nonzero fifth-power residue excludes every exact prime-power factor
of exponent at least two with the same exponent class. -/
theorem not_quartic_zero_of_prime_power_fifth_residue (n p a t : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 7 ≤ p) (ht : 0 < t)
    (hfactor : n = p ^ (a + 2) * t) (htp : t.Coprime p)
    (hmin : 6 ≤ (n - 3) % (p ^ 2 * (p - 1)))
    (he : Even ((n - 3) % (p ^ 2 * (p - 1))))
    (hres : (6 : ZMod (p ^ 5)) *
      rangeMoment (ZMod (p ^ 5)) (p ^ 2) ((n - 3) % (p ^ 2 * (p - 1))) ≠ 0) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  intro hd
  have hp' : p.Prime := Fact.out
  have hpn : p ∣ n := hfactor ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega : a + 2 ≠ 0)) t
  have hcube := ((prime_obstructions_of_quartic_zero n (by omega) ho hd).2 p hp' hpn).2
  have hs := (pow_dvd_pow (p : ℤ) (by decide : 2 ≤ 3)).trans hcube
  have hkp : ¬ p ∣ n - 3 := by
    intro h
    have hh := Nat.dvd_sub hpn h
    rw [show n - (n - 3) = 3 by omega] at hh
    have := Nat.le_of_dvd (by decide : 0 < 3) hh
    omega
  have hdiv : ¬ p - 1 ∣ n - 3 := by
    intro h
    have hd' := (pow_dvd_pow (p : ℤ) (by decide : 1 ≤ 2)).trans hs
    rw [pow_one] at hd'
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd'
    change Int.castRingHom (ZMod p) (rangeMoment ℤ p (n - 3)) = 0 at hz
    rw [map_rangeMoment, rangeMoment_prime p (n - 3) (by omega), if_pos h, neg_eq_zero] at hz
    exact one_ne_zero hz
  have hlower := lower_nonexceptional_of_prime_square n p hn (by omega) hpn hs
  have heven : Even (n - 3) := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j - 1, by omega⟩
  have hx := primePower_cube_dvd_of_quartic_zero n p (a + 1) t hn ho (by omega) ht hfactor htp hd
  rw [← pow_mul] at hx
  have hbig := (pow_dvd_pow (p : ℤ) (by omega : a + 5 ≤ (a + 1 + 1) * 3)).trans hx
  have hlift := rangeMoment_primePow_congr_from_square p a (n - 3) (by omega) (by omega) heven
    (by rwa [show n - 3 - 2 = n - 5 by omega])
  have hm := dvd_sub hbig hlift
  change (p : ℤ) ^ (a + 5) ∣ rangeMoment ℤ (p ^ (a + 2)) (n - 3) -
    (rangeMoment ℤ (p ^ (a + 2)) (n - 3) - (p : ℤ) ^ a * rangeMoment ℤ (p ^ 2) (n - 3)) at hm
  rw [sub_sub_cancel, pow_add,
    mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp'.ne_zero : (p : ℤ) ≠ 0))] at hm
  rw [← Nat.cast_pow] at hm
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 5)).mpr hm
  change Int.castRingHom (ZMod (p ^ 5)) (rangeMoment ℤ (p ^ 2) (n - 3)) = 0 at hz
  rw [map_rangeMoment] at hz
  have hshift := square_prime_moment_mod_fifth_at_residue p (n - 3) hp hmin he hkp hdiv hs
  dsimp only at hshift
  rw [hz, mul_zero] at hshift
  exact hres hshift.symm

/-- The nonzero fifth-power correction excludes any input divisible
by the square of the prime, even if its exact valuation is larger. -/
theorem not_quartic_zero_of_prime_square_dvd_fifth_residue (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 7 ≤ p) (hpn : p ^ 2 ∣ n)
    (hmin : 6 ≤ (n - 3) % (p ^ 2 * (p - 1)))
    (he : Even ((n - 3) % (p ^ 2 * (p - 1))))
    (hres : (6 : ZMod (p ^ 5)) *
      rangeMoment (ZMod (p ^ 5)) (p ^ 2) ((n - 3) % (p ^ 2 * (p - 1))) ≠ 0) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  obtain ⟨a, t, hfactor, ht, htp⟩ :=
    exact_prime_factor_exists n p (by omega) ((dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans hpn)
  cases a with
  | zero =>
    have hnt : n = p * t := by simpa using hfactor
    rw [hnt, pow_two] at hpn
    have hp' : Nat.Prime p := Fact.out
    have hd := Nat.dvd_of_mul_dvd_mul_left hp'.pos hpn
    exact False.elim ((hp'.coprime_iff_not_dvd.mp htp.symm) hd)
  | succ a =>
    exact not_quartic_zero_of_prime_power_fifth_residue n p a t hn ho hp ht hfactor htp hmin he hres

/-- The fifth-power correction also applies when the prime's exact valuation is two. -/
theorem not_quartic_zero_of_square_prime_fifth_residue (n p t : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 7 ≤ p) (ht : 0 < t)
    (hfactor : n = p ^ 2 * t) (htp : t.Coprime p)
    (hmin : 6 ≤ (n - 3) % (p ^ 2 * (p - 1)))
    (he : Even ((n - 3) % (p ^ 2 * (p - 1))))
    (hres : (6 : ZMod (p ^ 5)) *
      rangeMoment (ZMod (p ^ 5)) (p ^ 2) ((n - 3) % (p ^ 2 * (p - 1))) ≠ 0) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) :=
  not_quartic_zero_of_prime_power_fifth_residue n p 0 t hn ho hp ht hfactor htp hmin he hres

/-- A bounded composite with only one allowed small prime factor, and
without a repeat of that prime, must be a semiprime. -/
theorem semiprime_of_unique_small_factor (n bound p : ℕ) (hn : 1 < n) (hc : ¬ n.Prime)
    (hbound : n < (bound + 1) ^ 2)
    (honly : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ bound → q = p)
    (hnorepeat : ¬ p ^ 2 ∣ n) :
    ∃ q : ℕ, q.Prime ∧ bound < q ∧ n = p * q := by
  let d := n.minFac
  have hd : d.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hdn : d ∣ n := Nat.minFac_dvd n
  have hdsq : d ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hc
  have hdb : d ≤ bound := by
    by_contra! h
    exact (not_le_of_gt hbound) ((Nat.pow_le_pow_left (by omega : bound + 1 ≤ d) 2).trans hdsq)
  have hdp := honly d hd hdn hdb
  have hp : p.Prime := hdp ▸ hd
  have hpn : p ∣ n := hdp ▸ hdn
  obtain ⟨q, hq⟩ := hpn
  have hq1 : 1 < q := by
    by_contra! h
    have hh : q = 0 ∨ q = 1 := by omega
    rcases hh with hh | hh
    · simp [hh] at hq
      omega
    · rw [hh, mul_one] at hq
      exact hc (hq.symm ▸ hp)
  have hqn : q ∣ n := hq ▸ dvd_mul_left q p
  have hqbound : q ≤ n := Nat.le_of_dvd (by omega) hqn
  have hlarge (r : ℕ) (hr : r.Prime) (hrq : r ∣ q) : bound < r := by
    by_contra! h
    have hre := honly r hr (hrq.trans hqn) h
    rw [hre] at hrq
    apply hnorepeat
    rw [hq, pow_two]
    exact Nat.mul_dvd_mul_left p hrq
  have hprime : q.Prime := by
    by_contra h
    have hmin : q.minFac.Prime := Nat.minFac_prime (by omega)
    have hlt := hlarge q.minFac hmin (Nat.minFac_dvd q)
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < q) h
    exact (not_le_of_gt hbound)
      (((Nat.pow_le_pow_left (by omega : bound + 1 ≤ q.minFac) 2).trans hsq).trans hqbound)
  exact ⟨q, hprime, hlarge q hprime (dvd_refl q), hq⟩

/-- A common period for the reduced prime-cube tests on a chosen set of primes. -/
def primeCubePeriod (primes : Finset ℕ) : ℕ :=
  primes.lcm fun p => p * (p - 1)

/-- The reduced prime-cube tests depend on one residue modulo the common period. -/
theorem prime_cube_tests_reduce_to_common_residue (primes : Finset ℕ) (e : ℕ) :
    (∀ p ∈ primes, 5 ≤ p ∧ (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (e % (p * (p - 1)))) ↔
      (∀ p ∈ primes, 5 ≤ p ∧ (p : ℤ) ^ 3 ∣
        rangeMoment ℤ p ((e % primeCubePeriod primes) % (p * (p - 1)))) := by
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  have hd : p * (p - 1) ∣ primeCubePeriod primes := Finset.dvd_lcm hp
  rw [Nat.mod_mod_of_dvd e hd]

/-- At squarefree inputs the common-residue screen is exact. -/
theorem quartic_zero_iff_squarefree_common_residue (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hs : Squarefree n) :
    n ^ 4 ∣ (∑ i ∈ Ico 1 n, i ^ (n - 2)) ↔
      ∀ p ∈ n.primeFactors, 5 ≤ p ∧ (p : ℤ) ^ 3 ∣
        rangeMoment ℤ p (((n - 3) % primeCubePeriod n.primeFactors) % (p * (p - 1))) := by
  rw [quartic_zero_iff_squarefree_reduced_prime_tests n hn ho hs,
    ← prime_cube_tests_reduce_to_common_residue n.primeFactors (n - 3)]
  simp only [Nat.mem_primeFactors_of_ne_zero (show n ≠ 0 by omega), and_imp]

/-- Alignment at a fixed squarefree divisor also depends on the same
common residue when its prime factors belong to the chosen set. -/
theorem squarefree_alignment_of_common_residue (primes : Finset ℕ) (d n m : ℕ)
    (hd : d ≠ 0) (hs : Squarefree d) (hsub : d.primeFactors ⊆ primes)
    (hnm : n ≡ m [MOD primeCubePeriod primes]) :
    (∀ p : ℕ, p.Prime → p ∣ d →
      n ≡ d [MOD (p ^ (2 * d.factorization p)).totient]) ↔
    (∀ p : ℕ, p.Prime → p ∣ d →
      m ≡ d [MOD (p ^ (2 * d.factorization p)).totient]) := by
  have step (p : ℕ) (hp : p.Prime) (hpd : p ∣ d) :
      n ≡ m [MOD (p ^ (2 * d.factorization p)).totient] := by
    have hpos := hp.factorization_pos_of_dvd hd hpd
    have hle := (Nat.squarefree_iff_factorization_le_one hd).mp hs p
    have hval : d.factorization p = 1 := by omega
    rw [hval, mul_one, Nat.totient_prime_pow_succ hp 1, pow_one]
    have hperiod : p * (p - 1) ∣ primeCubePeriod primes :=
      Finset.dvd_lcm (hsub (hp.mem_primeFactors hpd hd))
    exact hnm.of_dvd hperiod
  exact ⟨fun h p hp hpd => (step p hp hpd).symm.trans (h p hp hpd),
    fun h p hp hpd => (step p hp hpd).trans (h p hp hpd)⟩

/-- Two reduced exponent classes have a joint representative precisely
when their residues agree modulo the gcd of their prime-cube periods. -/
theorem prime_cube_classes_compatible_iff (p q a b : ℕ) (hp : 5 ≤ p) (hq : 5 ≤ q) :
    (∃ e < (p * (p - 1)).lcm (q * (q - 1)),
      e ≡ a [MOD p * (p - 1)] ∧ e ≡ b [MOD q * (q - 1)]) ↔
      a ≡ b [MOD (p * (p - 1)).gcd (q * (q - 1))] := by
  let m := p * (p - 1)
  let n := q * (q - 1)
  constructor
  · rintro ⟨e, _, ha, hb⟩
    exact (ha.of_dvd (Nat.gcd_dvd_left m n)).symm.trans (hb.of_dvd (Nat.gcd_dvd_right m n))
  · intro h
    let e := Nat.chineseRemainder' h
    have hm : m ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have hn : n ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    exact ⟨e.val, Nat.chineseRemainder'_lt_lcm h hm hn, e.property⟩

/-- Two primes in an odd quartic-zero input must admit compatible
surviving cube classes. This necessary condition also permits repeated factors. -/
theorem compatible_prime_cube_classes_of_quartic_zero (n p q : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hq : q.Prime)
    (hpn : p ∣ n) (hqn : q ∣ n)
    (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ a < p * (p - 1), ∃ b < q * (q - 1),
      p ∣ 3 + a ∧ q ∣ 3 + b ∧
      (p : ℤ) ^ 3 ∣ rangeMoment ℤ p a ∧ (q : ℤ) ^ 3 ∣ rangeMoment ℤ q b ∧
      a ≡ b [MOD (p * (p - 1)).gcd (q * (q - 1))] := by
  let e := n - 3
  have ht := (prime_obstructions_of_quartic_zero n (by omega) ho hd).2
  have test (r : ℕ) (hr : r.Prime) (hrn : r ∣ n) :
      let m := r * (r - 1)
      5 ≤ r ∧ e % m < m ∧ r ∣ 3 + e % m ∧ (r : ℤ) ^ 3 ∣ rangeMoment ℤ r (e % m) := by
    let : Fact r.Prime := ⟨hr⟩
    let m := r * (r - 1)
    obtain ⟨h5, hc⟩ := ht r hr hrn
    have hm : 0 < m := Nat.mul_pos hr.pos (by omega)
    have hmul : r ∣ m * (e / m) := (dvd_mul_right r _).trans (dvd_mul_right m _)
    have hsub := Nat.dvd_sub hrn hmul
    have hmod := Nat.mod_add_div e m
    have he : n - m * (e / m) = 3 + e % m := by dsimp [e] at *; omega
    rw [he] at hsub
    exact ⟨h5, Nat.mod_lt _ hm, hsub, (prime_cube_test_mod_short_period_of_dvd n r hn h5 hrn).mp hc⟩
  let a := e % (p * (p - 1))
  let b := e % (q * (q - 1))
  obtain ⟨hp5, ha, had, hac⟩ := test p hp hpn
  obtain ⟨hq5, hb, hbd, hbc⟩ := test q hq hqn
  have ha' : e ≡ a [MOD p * (p - 1)] := by
    change e % (p * (p - 1)) = a % (p * (p - 1))
    rw [Nat.mod_eq_of_lt ha]
  have hb' : e ≡ b [MOD q * (q - 1)] := by
    change e % (q * (q - 1)) = b % (q * (q - 1))
    rw [Nat.mod_eq_of_lt hb]
  exact ⟨a, ha, b, hb, had, hbd, hac, hbc,
    (ha'.of_dvd (Nat.gcd_dvd_left _ _)).symm.trans (hb'.of_dvd (Nat.gcd_dvd_right _ _))⟩

/-- The semiprime counterexample test consists of one alignment check and
one reduced cube test at each prime factor. -/
theorem semiprime_counterexample_iff (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (h5 : 5 ≤ p) :
    ((∀ d : ℕ, 1 < d → d ∣ p * q → d < p * q →
      ¬ ∀ r : ℕ, r.Prime → r ∣ d →
        p * q ≡ d [MOD (r ^ (2 * d.factorization r)).totient]) ∧
      (p * q) ^ 4 ∣ ∑ i ∈ Ico 1 (p * q), i ^ (p * q - 2)) ↔
    (¬ q ≡ 1 [MOD p - 1]) ∧
      (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (p * ((q - 1) % (p - 1) + 1) - 3) ∧
      (q : ℤ) ^ 3 ∣ rangeMoment ℤ q (p * q - 3) := by
  have hc : p.Coprime q := (hp.coprime_iff_not_dvd).mpr fun h =>
    (ne_of_lt hpq) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hs := (Nat.squarefree_mul hc).mpr ⟨hp.squarefree, hq.squarefree⟩
  have ho := (hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega))
  have hn : 7 ≤ p * q := by
    have hh := Nat.mul_le_mul h5 (show 5 ≤ q by omega)
    omega
  have halign :
      (∀ d : ℕ, 1 < d → d ∣ p * q → d < p * q →
        ¬ ∀ r : ℕ, r.Prime → r ∣ d →
          p * q ≡ d [MOD (r ^ (2 * d.factorization r)).totient]) ↔
        ¬ q ≡ 1 [MOD p - 1] := by
    rw [← semiprime_aligned_divisor_iff p q hp hq hpq]
    simp only [not_exists, not_and]
  have hright : (p * q - 3) % (q * (q - 1)) = p * q - 3 := by
    have hh := Nat.mul_le_mul_left q (show p ≤ q - 1 by omega)
    rw [mul_comm q p] at hh
    exact Nat.mod_eq_of_lt (by omega)
  rw [halign, quartic_zero_iff_squarefree_reduced_prime_tests _ hn ho hs]
  apply and_congr_right
  intro _
  constructor
  · intro h
    exact ⟨by simpa only [semiprime_reduced_exponent_left p q h5 hq.one_le] using
      (h p hp (dvd_mul_right p q)).2, by simpa only [hright] using (h q hq (dvd_mul_left q p)).2⟩
  · rintro ⟨hleft, hqcube⟩ r hr hrd
    rcases hr.dvd_mul.mp hrd with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hr hp).mp h
      subst r
      exact ⟨h5, by rwa [semiprime_reduced_exponent_left p q h5 hq.one_le]⟩
    · have he := (Nat.prime_dvd_prime_iff_eq hr hq).mp h
      subst r
      exact ⟨by omega, by rwa [hright]⟩

/-- A certificate for the surviving exponent residues at p immediately
restricts the cofactor modulo p−1. -/
theorem semiprime_cofactor_class_of_cube_screen (p q : ℕ) (hp : 5 ≤ p) (hq : 1 ≤ q)
    (survivors : Finset ℕ)
    (hscreen : ∀ s < p - 1, (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (p * (s + 1) - 3) →
      s + 1 ∈ survivors)
    (hvanish : (p : ℤ) ^ 3 ∣ rangeMoment ℤ p ((p * q - 3) % (p * (p - 1)))) :
    ∃ c ∈ survivors, q ≡ c [MOD p - 1] := by
  let m := p - 1
  let s := (q - 1) % m
  have hs : s < m := Nat.mod_lt _ (by dsimp [m]; omega)
  rw [semiprime_reduced_exponent_left p q hp hq] at hvanish
  refine ⟨s + 1, hscreen s hs hvanish, ?_⟩
  have hres : q - 1 ≡ s [MOD m] := by
    change (q - 1) % m = s % m
    rw [Nat.mod_eq_of_lt hs]
  simpa only [Nat.sub_add_cancel hq] using hres.add_right 1

/-- At the larger prime q, the moment exponent reduces to p−3 modulo q−1. -/
theorem semiprime_cube_exponent_mod_pred (p q : ℕ) (hp : 5 ≤ p) (hpq : p < q) :
    p * q - 3 ≡ p - 3 [MOD q - 1] := by
  have hq : q ≡ 1 [MOD q - 1] :=
    ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mpr (dvd_refl (q - 1))).symm
  have hh : p * q ≡ p [MOD q - 1] := by simpa only [mul_one] using hq.mul_left p
  have hle : p ≤ p * q := by
    simpa only [mul_one] using Nat.mul_le_mul_left p (show 1 ≤ q by omega)
  have he : p * q = p * q - 3 + 3 := by omega
  have hf : p = p - 3 + 3 := by omega
  apply Nat.ModEq.add_right_cancel' 3
  rwa [← he, ← hf]

/-- Neither exponent at q is a multiple of q or q−1 in the distinct
semiprime case. These are the nonexceptional indices for the cofactor test. -/
theorem semiprime_cube_exponents_nonexceptional (p q : ℕ) (hp : 5 ≤ p) (hpq : p < q) :
    (¬ q ∣ p * q - 3) ∧ (¬ q ∣ p - 3) ∧ (¬ q - 1 ∣ p * q - 3) ∧ (¬ q - 1 ∣ p - 3) := by
  have h3 : 3 ≤ p * q := by
    have h := Nat.mul_le_mul_left p (show 1 ≤ q by omega)
    rw [mul_one] at h
    omega
  have hqdiv : ¬ q ∣ p * q - 3 := by
    intro hd
    have hh := Nat.dvd_sub (dvd_mul_left q p) hd
    rw [show p * q - (p * q - 3) = 3 by omega] at hh
    have := Nat.le_of_dvd (by decide : 0 < 3) hh
    omega
  have hsmall : ¬ q - 1 ∣ p - 3 := by
    intro h
    have := Nat.le_of_dvd (by omega : 0 < p - 3) h
    omega
  refine ⟨hqdiv, ?_, ?_, hsmall⟩
  · intro h
    have := Nat.le_of_dvd (by omega : 0 < p - 3) h
    omega
  · intro h
    exact hsmall (Nat.modEq_zero_iff_dvd.mp
      ((semiprime_cube_exponent_mod_pred p q hp hpq).symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))

/-- The progression index k gives exponent p*k and is an automatic
cube root whenever the initial moment passes the square test. -/
theorem prime_cube_dvd_moment_mul_prime (p k : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hk : 2 ≤ k) (hkp : ¬ p ∣ k) (hdiv : ¬ p - 1 ∣ k)
    (hd : (p : ℤ) ^ 2 ∣ rangeMoment ℤ p k) :
    (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (p * k) := by
  let R := ZMod (p ^ 3)
  let e := p * k
  have hp' : Nat.Prime p := Fact.out
  obtain ⟨u, hu⟩ : ∃ u : (ZMod p)ˣ, u ^ k ≠ 1 := by
    by_contra! h
    apply hdiv
    simpa [ZMod.card] using (FiniteField.forall_pow_eq_one_iff (ZMod p) k).mp h
  let g := (u : ZMod p).val
  have hg : (g : ZMod p) = (u : ZMod p) := ZMod.natCast_zmod_val (u : ZMod p)
  have hgp : ¬ p ∣ g := by
    intro h
    have hh := (ZMod.natCast_eq_zero_iff g p).mpr h
    exact Units.ne_zero u (hg ▸ hh)
  have he : e = k + k * (p - 1) := by
    have hle : k ≤ k * p := by
      simpa using Nat.mul_le_mul_left k (show 1 ≤ p by omega)
    dsimp [e]
    rw [Nat.mul_sub_left_distrib, mul_one, Nat.mul_comm p k]
    omega
  have hge : (g : ZMod p) ^ e ≠ 1 := by
    rw [he, hg, pow_add, pow_mul', ZMod.pow_card_sub_one_eq_one (Units.ne_zero u),
      one_pow, mul_one]
    intro h
    apply hu
    exact Units.ext (by simpa using h)
  have hunit : IsUnit ((g : R) ^ e - 1) := by
    have hpos : 0 < g := Nat.pos_of_ne_zero (fun h => hgp (h ▸ dvd_zero p))
    have hle : 1 ≤ g ^ e := Nat.one_le_of_lt (pow_pos hpos _)
    have hndvd : ¬ p ∣ g ^ e - 1 := by
      intro h
      have hh := (ZMod.natCast_eq_zero_iff _ _).mpr h
      rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hh
      exact hge hh
    simpa only [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one] using
      (ZMod.isUnit_natCast_iff_not_dvd_pow hp' (by decide : 0 < 3)).mpr hndvd
  have hcarry := prime_dvd_carry_of_square_dvd_moment p g k hp (by omega) hkp hgp hd
  have hcar : (p : ℤ) ∣ carryMoment ℤ p g (e - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hcarry ⊢
    change Int.castRingHom (ZMod p) _ = 0 at hcarry ⊢
    rw [map_carryMoment] at hcarry ⊢
    rw [show e - 1 = k - 1 + k * (p - 1) by omega, carryMoment_add_period p g (k - 1) k (by omega)]
    exact hcarry
  obtain ⟨z, hz⟩ := hcar
  have hcast := congrArg (Int.castRingHom R) hz
  simp only [map_carryMoment, map_mul, map_natCast] at hcast
  have hp0 : (p : R) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hel : 2 ≤ e := by
    exact (by decide : 2 ≤ 5 * 2).trans (Nat.mul_le_mul hp hk)
  have hchoose : p ∣ e.choose 2 := by
    apply (hp'.coprime_iff_not_dvd.mpr (fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega)).dvd_of_dvd_mul_right
    rw [Nat.choose_succ_right_eq e 1, Nat.choose_one_right]
    exact (dvd_mul_right p k).trans (dvd_mul_right e (e - 1))
  have hterm (i : ℕ) : (↑(g * i % p) : R) ^ e =
      (g : R) ^ e * (i : R) ^ e -
      ((e : R) * (p : R) * (g : R) ^ (e - 1)) *
        ((↑(g * i / p) : R) * (i : R) ^ (e - 1)) := by
    let a : R := -(p : R) * (↑(g * i / p) : R)
    let b : R := (g : R) * (i : R)
    have hi : (↑(g * i % p) : R) = a + b := by
      have hh := congrArg (Nat.castRingHom R) (Nat.mod_add_div (g * i) p)
      simp only [map_add, map_mul] at hh
      change (↑(g * i % p) : R) + (p : R) * ↑(g * i / p) = (g : R) * (i : R) at hh
      dsimp [a, b]
      linear_combination hh
    have ha3 : a ^ 3 = 0 := by
      dsimp [a]
      linear_combination -((↑(g * i / p) : R) ^ 3) * hp0
    have ha2 : a ^ 2 * (e.choose 2 : R) = 0 := by
      obtain ⟨v, hv⟩ := hchoose
      have hv' := congrArg (Nat.castRingHom R) hv
      rw [map_mul] at hv'
      change (e.choose 2 : R) = (p : R) * (v : R) at hv'
      change a ^ 2 * (e.choose 2 : R) = 0
      rw [hv']
      dsimp [a]
      linear_combination ((↑(g * i / p) : R) ^ 2 * (v : R)) * hp0
    rw [hi, ← one_mul ((a + b) ^ e), mul_add_pow_truncated a b 1 (l := 3)
      (by omega) (by rw [ha3, mul_zero])]
    simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, Nat.sub_zero,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, mul_one, zero_add]
    rw [show a ^ 2 * b ^ (e - 2) * (e.choose 2 : R) = 0 by
      rw [mul_right_comm, ha2, zero_mul], add_zero]
    dsimp [a, b]
    rw [mul_pow, mul_pow]
    ring
  have hsum : rangeMoment R p e = (g : R) ^ e * rangeMoment R p e -
      (e : R) * (p : R) * (g : R) ^ (e - 1) * carryMoment R p g (e - 1) := by
    unfold rangeMoment carryMoment
    conv_lhs => rw [← sum_mul_mod p g hp'.pos (hp'.coprime_iff_not_dvd.mpr hgp)]
    simp only [hterm, sum_sub_distrib, ← mul_sum]
  have hvanish : (e : R) * (p : R) * (g : R) ^ (e - 1) * carryMoment R p g (e - 1) = 0 := by
    rw [hcast, show (e : R) = (p : R) * (k : R) by exact Nat.cast_mul p k]
    linear_combination ((k : R) * (g : R) ^ (e - 1) * (z : R)) * hp0
  rw [hvanish, sub_zero] at hsum
  have hmul : ((g : R) ^ e - 1) * rangeMoment R p e = 0 := by linear_combination -hsum
  have hzero := hunit.mul_left_cancel (hmul.trans (mul_zero _).symm)
  rw [← Nat.cast_pow]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change Int.castRingHom R (rangeMoment ℤ p e) = 0
  rwa [map_rangeMoment]

/-- Modulo q³, the moments along a Fermat-period progression are
quadratic in the progression index, in the binomial basis. -/
theorem prime_cube_moment_period (q k c : ℕ) [Fact q.Prime] (hc : 2 ≤ c) :
    let R := ZMod (q ^ 3)
    let s (e : ℕ) : R := ∑ i ∈ Ico 1 q, (i : R) ^ e
    s (k + c * (q - 1)) = s k + (c : R) * (s (k + (q - 1)) - s k) +
      (c.choose 2 : R) * (s (k + 2 * (q - 1)) - 2 * s (k + (q - 1)) + s k) := by
  let R := ZMod (q ^ 3)
  change (∑ i ∈ Ico 1 q, (i : R) ^ (k + c * (q - 1))) = _
  dsimp only
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hne : (i : ZMod q) ≠ 0 := by
    intro h
    exact (not_le_of_gt (mem_Ico.mp hi).2)
      (Nat.le_of_dvd (mem_Ico.mp hi).1 ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have hpd : (q : ℤ) ∣ (i : ℤ) ^ (q - 1) - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change Int.castRingHom (ZMod q) _ = 0
    simp only [map_sub, map_pow, map_one, map_natCast, sub_eq_zero]
    exact ZMod.pow_card_sub_one_eq_one hne
  obtain ⟨z, hz⟩ := hpd
  let d := (i : R) ^ (q - 1) - 1
  have hv := congrArg (Int.castRingHom R) hz
  simp only [map_sub, map_pow, map_one, map_mul, map_natCast] at hv
  have hp0 : (q : R) ^ 3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hd3 : d ^ 3 = 0 := by
    change ((i : R) ^ (q - 1) - 1) ^ 3 = 0
    rw [hv, mul_pow, hp0, zero_mul]
  have hd : (i : R) ^ (q - 1) = d + 1 := by dsimp [d]; ring
  rw [pow_add, pow_mul', hd]
  rw [mul_add_pow_truncated d 1 ((i : R) ^ k) (l := 3) (by omega) (by rw [hd3, mul_zero])]
  simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, one_pow,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, mul_one, zero_add]
  rw [show (i : R) ^ (k + (q - 1)) = (i : R) ^ k * (d + 1) by rw [pow_add, hd],
    show (i : R) ^ (k + 2 * (q - 1)) = (i : R) ^ k * (d + 1) ^ 2 by
      rw [pow_add, pow_mul', hd]]
  ring

/-- The cube test at a prime q of a product c*q is equivalent to
testing an integer combination of three moments with smaller exponents. -/
theorem cofactor_cube_test_three_moments (c q : ℕ) [Fact q.Prime] (hc : 5 ≤ c) :
    let k := c - 3
    let s (e : ℕ) := ∑ i ∈ Ico 1 q, (i : ℤ) ^ e
    (q : ℤ) ^ 3 ∣ s (c * q - 3) ↔
      (q : ℤ) ^ 3 ∣ s k + (c : ℤ) * (s (k + (q - 1)) - s k) +
        (c.choose 2 : ℤ) * (s (k + 2 * (q - 1)) - 2 * s (k + (q - 1)) + s k) := by
  have hq : 1 ≤ q := (Fact.out : q.Prime).one_le
  have hle : c ≤ c * q := by
    simpa using Nat.mul_le_mul_left c hq
  have he : c - 3 + c * (q - 1) = c * q - 3 := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  dsimp only
  simp only [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (Int.castRingHom (ZMod (q ^ 3))) _ = 0 ↔
    (Int.castRingHom (ZMod (q ^ 3))) _ = 0
  simp only [map_add, map_sub, map_mul, map_sum, map_pow, map_natCast, Nat.cast_pow, map_ofNat]
  have h := prime_cube_moment_period q (c - 3) c (by omega)
  dsimp only at h
  rw [← he, h]

private theorem prime_cube_moment_at_square_root (p k : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hk : 2 ≤ k) (hkp : ¬ p ∣ k) (hdiv : ¬ p - 1 ∣ k)
    (hd : (p : ℤ) ^ 2 ∣ rangeMoment ℤ p k) :
    ∑ i ∈ Ico 1 p, (i : ZMod (p ^ 3)) ^ (k + k * (p - 1)) = 0 := by
  let R := ZMod (p ^ 3)
  have he : k + k * (p - 1) = p * k := by
    have hle : k ≤ k * p := by
      simpa using Nat.mul_le_mul_left k (show 1 ≤ p by omega)
    rw [Nat.mul_sub_left_distrib, mul_one, Nat.mul_comm p k]
    omega
  have hroot := prime_cube_dvd_moment_mul_prime p k hp hk hkp hdiv hd
  rw [he]
  rw [← Nat.cast_pow] at hroot
  have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hroot
  change Int.castRingHom R (rangeMoment ℤ p (p * k)) = 0 at hc
  unfold rangeMoment at hc
  simp only [map_sum, map_pow, map_natCast] at hc
  rw [sum_range_eq_add_Ico _ (by omega : 0 < p), Nat.cast_zero, zero_pow (by positivity),
    zero_add] at hc
  exact hc

/-- After the square test, quartic admissibility of the cube moment
reduces to a linear relation between its first and second differences. -/
theorem admissible_prime_cube_class_iff_differences (p k : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hk : 2 ≤ k) (hkp : ¬ p ∣ k) (hdiv : ¬ p - 1 ∣ k)
    (hd : (p : ℤ) ^ 2 ∣ rangeMoment ℤ p k) :
    let R := ZMod (p ^ 3)
    let s (e : ℕ) : R := ∑ i ∈ Ico 1 p, (i : R) ^ e
    s (k + (k + 3) * (p - 1)) = 0 ↔
      (s (k + (p - 1)) - s k) +
        ((k : R) + 1) * (s (k + 2 * (p - 1)) - 2 * s (k + (p - 1)) + s k) = 0 := by
  let R := ZMod (p ^ 3)
  let s (e : ℕ) : R := ∑ i ∈ Ico 1 p, (i : R) ^ e
  have hz : s (k + k * (p - 1)) = 0 := prime_cube_moment_at_square_root p k hp hk hkp hdiv hd
  have h0 := prime_cube_moment_period p k k hk
  have h3 := prime_cube_moment_period p k (k + 3) (by omega)
  change s (k + k * (p - 1)) = _ at h0
  change s (k + (k + 3) * (p - 1)) = _ at h3
  rw [hz] at h0
  have hchoose : (k + 3).choose 2 = k.choose 2 + 3 * k + 3 := by
    have h1 := Nat.choose_succ_succ' k 1
    have h2 := Nat.choose_succ_succ' (k + 1) 1
    have h3 := Nat.choose_succ_succ' (k + 2) 1
    simp only [Nat.choose_one_right, Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3
    omega
  have hresult : s (k + (k + 3) * (p - 1)) = (3 : R) *
      ((s (k + (p - 1)) - s k) +
        ((k : R) + 1) * (s (k + 2 * (p - 1)) - 2 * s (k + (p - 1)) + s k)) := by
    simp only [hchoose, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h3
    linear_combination h3 - h0
  have hunit : IsUnit (3 : R) := by
    have hndvd : ¬ p ∣ 3 := by
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 3) h
      omega
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by decide : 0 < 3)).mpr hndvd
  change s (k + (k + 3) * (p - 1)) = 0 ↔ _
  rw [hresult]
  exact ⟨fun h => hunit.mul_left_cancel (h.trans (mul_zero _).symm), fun h => by rw [h, mul_zero]⟩

/-- In a square-surviving class, the quartic cube test can use only two
moments. The known root at index k eliminates the second difference. -/
theorem admissible_prime_cube_class_iff_two_moments (p k : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hk : 2 ≤ k) (hkp : k < p)
    (hd : (p : ℤ) ^ 2 ∣ rangeMoment ℤ p k) (hdiv : ¬ p - 1 ∣ k) :
    let R := ZMod (p ^ 3)
    let s (e : ℕ) : R := ∑ i ∈ Ico 1 p, (i : R) ^ e
    s (k + (k + 3) * (p - 1)) = 0 ↔
      2 * ((k : R) + 1) * s k +
        (k : R) * ((k : R) + 3) * (s (k + (p - 1)) - s k) = 0 := by
  let R := ZMod (p ^ 3)
  let s (e : ℕ) : R := ∑ i ∈ Ico 1 p, (i : R) ^ e
  have hn (j : ℕ) (hj : 0 < j) (hlt : j < p) : ¬ p ∣ j :=
    fun h => (not_le_of_gt hlt) (Nat.le_of_dvd hj h)
  have hknd := hn k (by omega) hkp
  have hz : s (k + k * (p - 1)) = 0 := prime_cube_moment_at_square_root p k hp hk hknd hdiv hd
  let a := s k
  let b := s (k + (p - 1)) - a
  let d := s (k + 2 * (p - 1)) - 2 * s (k + (p - 1)) + a
  have hquad := prime_cube_moment_period p k k hk
  change s (k + k * (p - 1)) = a + (k : R) * b + (k.choose 2 : R) * d at hquad
  rw [hz] at hquad
  have hchooseNat : k.choose 2 * 2 = k * (k - 1) := by
    simpa only [Nat.reduceAdd, Nat.choose_one_right] using Nat.choose_succ_right_eq k 1
  have hchoose := congrArg (Nat.castRingHom R) hchooseNat
  simp only [map_mul] at hchoose
  change (k.choose 2 : R) * 2 = (k : R) * ((k - 1 : ℕ) : R) at hchoose
  rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one] at hchoose
  have hresult : ((k : R) * ((k : R) - 1)) * (b + ((k : R) + 1) * d) =
      -(2 * ((k : R) + 1) * a + (k : R) * ((k : R) + 3) * b) := by
    linear_combination -2 * ((k : R) + 1) * hquad - ((k : R) + 1) * d * hchoose
  have hunit (j : ℕ) (hj : ¬ p ∣ j) : IsUnit (j : R) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by decide : 0 < 3)).mpr hj
  have hprod : IsUnit ((k : R) * ((k : R) - 1)) := by
    have hpred := hunit (k - 1) (hn _ (by omega) (by omega))
    rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one] at hpred
    exact (hunit k hknd).mul hpred
  have hdiff := admissible_prime_cube_class_iff_differences p k hp hk hknd hdiv hd
  change s (k + (k + 3) * (p - 1)) = 0 ↔ b + ((k : R) + 1) * d = 0 at hdiff
  change s (k + (k + 3) * (p - 1)) = 0 ↔
    2 * ((k : R) + 1) * a + (k : R) * ((k : R) + 3) * b = 0
  rw [hdiff]
  constructor
  · intro h
    rw [h, mul_zero] at hresult
    exact neg_eq_zero.mp hresult.symm
  · intro h
    rw [h, neg_zero] at hresult
    exact hprod.mul_left_cancel (hresult.trans (mul_zero _).symm)

/-- The larger prime's square test can be checked at the fixed small
exponent p−3, by transport of the carry sum. -/
theorem semiprime_large_factor_square_test (p q : ℕ) [Fact q.Prime]
    (hp : 5 ≤ p) (hpq : p < q) :
    (q : ℤ) ^ 2 ∣ rangeMoment ℤ q (p * q - 3) ↔
      (q : ℤ) ^ 2 ∣ rangeMoment ℤ q (p - 3) := by
  obtain ⟨hl, hs, _, hpred⟩ := semiprime_cube_exponents_nonexceptional p q hp hpq
  have he : p - 3 + p * (q - 1) = p * q - 3 := by
    have hle : p ≤ p * q := by
      simpa only [mul_one] using Nat.mul_le_mul_left p (show 1 ≤ q by omega)
    rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  have h := prime_square_dvd_moment_add_period_iff_aux q (p - 3) p (by omega) (by omega) hpred
  dsimp only at h
  rw [he] at h
  exact ⟨h.2 hl, h.1 hs⟩

private theorem bernoulli_valuation_le_one_of_lt (q i : ℕ) [Fact q.Prime]
    (hi : i + 1 < q) : Rat.padicValuation q (bernoulli i) ≤ 1 := by
  rcases Nat.even_or_odd i with he | ho
  · obtain ⟨j, rfl⟩ := he
    rw [← two_mul] at hi ⊢
    let s := (range (2 * j + 2)).filter fun p => p.Prime ∧ (p - 1) ∣ 2 * j
    let c := ∑ p ∈ s, (1 : ℚ) / p
    have hc : ¬ q ∣ c.den := by
      have hcop : (∏ p ∈ s, ((1 : ℚ) / p).den).Coprime q := by
        refine Nat.Coprime.prod_left fun p hp => ?_
        have hmem := mem_filter.mp hp
        have hprime := hmem.2.1
        have hlt : p < q := by
          have := mem_range.mp hmem.1
          omega
        rw [show ((1 : ℚ) / p).den = p by simp [hprime.ne_zero]]
        exact (Nat.coprime_primes hprime Fact.out).mpr (ne_of_lt hlt)
      exact ((Fact.out : q.Prime).coprime_iff_not_dvd).mp
        (Nat.Coprime.of_dvd_left (Rat.den_sum_dvd_prod_den _ _) hcop).symm
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen j
    change (z : ℚ) = bernoulli (2 * j) + c at hz
    rw [show bernoulli (2 * j) = (z : ℚ) - c by linarith]
    exact (Rat.padicValuation q).map_sub_le
      (by rw [Rat.padicValuation_cast]; exact Int.padicValuation_le_one q z)
      (Rat.padicValuation_le_one_iff.mpr hc)
  · by_cases h : i = 1
    · subst i
      rw [Rat.padicValuation_le_one_iff, bernoulli_one]
      norm_num
      exact fun h => (not_le_of_gt hi) (Nat.le_of_dvd (by decide : 0 < 2) h)
    · rw [bernoulli_eq_zero_of_odd ho (by obtain ⟨j, hj⟩ := ho; omega)]
      simp

/-- At most one factor of q occurs in the Bernoulli denominator.
It can occur only in the exceptional exponent class modulo q−1. -/
private theorem bernoulli_valuation_bound (q i : ℕ) [Fact q.Prime] (hq : 5 ≤ q) :
    Rat.padicValuation q ((q : ℚ) * bernoulli i) ≤ 1 ∧
      (¬ q - 1 ∣ i → Rat.padicValuation q (bernoulli i) ≤ 1) := by
  let v := Rat.padicValuation q
  have hprime : q.Prime := Fact.out
  have hnat (n : ℕ) : v (n : ℚ) ≤ 1 := by
    rw [← Int.cast_natCast, Rat.padicValuation_cast]
    exact Int.padicValuation_le_one q n
  have hdiv (p : ℕ) (hp : p.Prime) (hne : p ≠ q) : v ((1 : ℚ) / p) ≤ 1 := by
    apply Rat.padicValuation_le_one_iff.mpr
    rw [show ((1 : ℚ) / p).den = p by simp [hp.ne_zero]]
    exact hprime.coprime_iff_not_dvd.mp ((Nat.coprime_primes hprime hp).mpr hne.symm)
  rcases Nat.even_or_odd i with he | ho
  · obtain ⟨j, rfl⟩ := he
    rw [← two_mul]
    let s := (range (2 * j + 2)).filter fun p => p.Prime ∧ (p - 1) ∣ 2 * j
    let c := ∑ p ∈ s, (1 : ℚ) / p
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen j
    change (z : ℚ) = bernoulli (2 * j) + c at hz
    have hb : bernoulli (2 * j) = (z : ℚ) - c := by linarith
    have hzv : v (z : ℚ) ≤ 1 := by
      rw [Rat.padicValuation_cast]
      exact Int.padicValuation_le_one q z
    constructor
    · rw [hb, mul_sub]
      have hzv' : v ((q : ℚ) * (z : ℚ)) ≤ 1 := by
        rw [map_mul]
        exact mul_le_one' (hnat q) hzv
      apply v.map_sub_le hzv'
      unfold c
      rw [mul_sum]
      apply v.map_sum_le
      intro p hp
      have hp' := (mem_filter.mp hp).2.1
      by_cases h : p = q
      · subst p
        rw [show (q : ℚ) * (1 / q) = 1 by
          field_simp (disch := exact_mod_cast hprime.ne_zero)]
        simp
      · rw [map_mul]
        exact mul_le_one' (hnat q) (hdiv p hp' h)
    · intro hn
      rw [hb]
      apply v.map_sub_le hzv
      unfold c
      apply v.map_sum_le
      intro p hp
      obtain ⟨hp', hpd⟩ := (mem_filter.mp hp).2
      exact hdiv p hp' (fun h => hn (h ▸ hpd))
  · have hb : v (bernoulli i) ≤ 1 := by
      by_cases h : i = 1
      · subst i
        rw [Rat.padicValuation_le_one_iff, bernoulli_one]
        norm_num
        exact fun hd => (by omega : ¬ q ≤ 2) (Nat.le_of_dvd (by decide : 0 < 2) hd)
      · rw [bernoulli_eq_zero_of_odd ho (by obtain ⟨j, hj⟩ := ho; omega)]
        simp
    exact ⟨by rw [map_mul]; exact mul_le_one' (hnat q) hb, fun _ => hb⟩

/-- The Bernoulli number can be reduced modulo any prime beyond its index plus one. -/
theorem bernoulli_den_not_dvd_of_lt (q i : ℕ) [Fact q.Prime] (hi : i + 1 < q) :
    ¬ q ∣ (bernoulli i).den :=
  Rat.padicValuation_le_one_iff.mp (bernoulli_valuation_le_one_of_lt q i hi)

private theorem rat_valuation_lt_one_iff_num_dvd (q : ℕ) [Fact q.Prime] (x : ℚ)
    (hx : Rat.padicValuation q x ≤ 1) :
    Rat.padicValuation q x < 1 ↔ (q : ℤ) ∣ x.num := by
  have hd : ¬ (q : ℤ) ∣ (x.den : ℤ) := by
    exact fun h => (Rat.padicValuation_le_one_iff.mp hx) (Int.natCast_dvd_natCast.mp h)
  have he := Int.padicValuation_eq_one_iff.mpr hd
  nth_rw 1 [← x.num_div_den]
  rw [map_div₀, ← Int.cast_natCast, Rat.padicValuation_cast, Rat.padicValuation_cast,
    he, div_one, Int.padicValuation_lt_one_iff]

private theorem bernoulli_moment_expansion (q k : ℕ) :
    ((rangeMoment ℤ q k : ℤ) : ℚ) =
      (q : ℚ) * bernoulli k + (q : ℚ) ^ 2 *
        ∑ i ∈ range k, bernoulli i * ((k + 1).choose i) * (q : ℚ) ^ (k - 1 - i) /
          ((k + 1 : ℕ) : ℚ) := by
  let f (i : ℕ) : ℚ := bernoulli i * ((k + 1).choose i) * (q : ℚ) ^ (k - 1 - i) /
    ((k + 1 : ℕ) : ℚ)
  change _ = _ + _ * ∑ i ∈ range k, f i
  change Int.castRingHom ℚ (rangeMoment ℤ q k) = _
  rw [map_rangeMoment, rangeMoment, sum_range_pow, sum_range_succ, mul_sum]
  rw [Nat.choose_succ_self_right, show k + 1 - k = 1 by omega, pow_one]
  have hlast : bernoulli k * (↑(k + 1) : ℚ) * q / (↑k + 1) = q * bernoulli k := by
    push_cast
    field_simp
  rw [hlast, add_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hil := mem_range.mp hi
  rw [show k + 1 - i = 2 + (k - 1 - i) by omega, pow_add]
  dsimp [f]
  rw [Nat.cast_add, Nat.cast_one]
  ring

private theorem bernoulli_moment_decomp (q k : ℕ) [Fact q.Prime]
    (hk : k ≠ 0) (hbound : k + 1 < q) :
    ∃ (z : ℤ) (r : ℚ), rangeMoment ℤ q k = (q : ℤ) * z ∧
      (z : ℚ) = bernoulli k + (q : ℚ) * r ∧
      Rat.padicValuation q r ≤ 1 ∧
      (bernoulli (k - 1) = 0 → Rat.padicValuation q r < 1) := by
  let v := Rat.padicValuation q
  let f (i : ℕ) : ℚ := bernoulli i * ((k + 1).choose i) * (q : ℚ) ^ (k - 1 - i) /
    ((k + 1 : ℕ) : ℚ)
  let r := ∑ i ∈ range k, f i
  have hq : q.Prime := Fact.out
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hcast := bernoulli_moment_expansion q k
  change ((rangeMoment ℤ q k : ℤ) : ℚ) = (q : ℚ) * bernoulli k + (q : ℚ) ^ 2 * r at hcast
  have hden : v (((k + 1 : ℕ) : ℚ)) = 1 := by
    rw [← Int.cast_natCast, Rat.padicValuation_cast, Int.padicValuation_eq_one_iff,
      Int.natCast_dvd_natCast]
    exact fun h => (not_le_of_gt hbound) (Nat.le_of_dvd (by omega) h)
  have hnat (i : ℕ) : v (i : ℚ) ≤ 1 := by
    rw [← Int.cast_natCast]
    exact Int.padicValuation_le_one q i
  have hvq : v (q : ℚ) < 1 := by
    rw [← Int.cast_natCast, Rat.padicValuation_cast, Int.padicValuation_lt_one_iff]
  have hr : v r ≤ 1 := by
    apply v.map_sum_le
    intro i hi
    have hi' := mem_range.mp hi
    change v (f i) ≤ 1
    simp only [f, map_div₀, map_mul, map_pow, hden, div_one]
    exact mul_le_one' (mul_le_one' (bernoulli_valuation_le_one_of_lt q i (by omega)) (hnat _))
      (pow_le_one₀ zero_le hvq.le)
  have hpk : ¬ q - 1 ∣ k := fun h =>
    (by omega : ¬ q - 1 ≤ k) (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) h)
  obtain ⟨z, hz⟩ := prime_dvd_rangeMoment q k hk hpk
  have he : (z : ℚ) = bernoulli k + (q : ℚ) * r := by
    rw [hz, Int.cast_mul, Int.cast_natCast] at hcast
    apply mul_left_cancel₀ hq0
    linear_combination hcast
  refine ⟨z, r, hz, he, hr, ?_⟩
  intro hb
  apply v.map_sum_lt (by simp)
  intro i hi
  have hi' := mem_range.mp hi
  change v (f i) < 1
  by_cases h : i = k - 1
  · simp [f, h, hb]
  · simp only [f, map_div₀, map_mul, map_pow, hden, div_one]
    have hcoef := mul_le_one' (bernoulli_valuation_le_one_of_lt q i (by omega))
      (hnat ((k + 1).choose i))
    have hpow := pow_lt_one₀ zero_le hvq (by omega : k - 1 - i ≠ 0)
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hcoef) hpow

/-- The Faulhaber remainder after the leading Bernoulli term vanishes
to precision t³ when t is a multiple of q and the exponent is nonexceptional. -/
theorem cube_moment_bernoulli_remainder_of_dvd (q t k : ℕ) [Fact q.Prime] (hqt : q ∣ t)
    (hq : 5 ≤ q) (hk : 4 ≤ k) (heven : Even k)
    (hden : ¬ q ∣ k + 1) (hpred : ¬ q - 1 ∣ k - 2) :
    Rat.padicValuation q (((rangeMoment ℤ t k : ℤ) : ℚ) - (t : ℚ) * bernoulli k) ≤
      Rat.padicValuation q (t : ℚ) ^ 3 := by
  let v := Rat.padicValuation q
  let f (i : ℕ) : ℚ := bernoulli i * ((k + 1).choose i) * (t : ℚ) ^ (k - 1 - i) /
    ((k + 1 : ℕ) : ℚ)
  have hunit : v (((k + 1 : ℕ) : ℚ)) = 1 := by
    rw [← Int.cast_natCast, Rat.padicValuation_cast, Int.padicValuation_eq_one_iff,
      Int.natCast_dvd_natCast]
    exact hden
  have hnat (i : ℕ) : v (i : ℚ) ≤ 1 := by
    rw [← Int.cast_natCast, Rat.padicValuation_cast]
    exact Int.padicValuation_le_one q i
  have hodd : Odd (k - 1) := by
    obtain ⟨j, hj⟩ := heven
    exact ⟨j - 1, by omega⟩
  have hsum : v (∑ i ∈ range k, f i) ≤ v (t : ℚ) := by
    apply v.map_sum_le
    intro i hi
    have hil := mem_range.mp hi
    by_cases h : i = k - 1
    · subst i
      simp [f, bernoulli_eq_zero_of_odd hodd (by omega)]
    change v (f i) ≤ v (t : ℚ)
    simp only [f, map_div₀, map_mul, map_pow, hunit, div_one]
    have hcoeff := hnat ((k + 1).choose i)
    have hval := bernoulli_valuation_bound q i hq
    by_cases he : i = k - 2
    · subst i
      rw [show k - 1 - (k - 2) = 1 by omega, pow_one]
      exact mul_le_of_le_one_left zero_le (mul_le_one' (hval.2 hpred) hcoeff)
    · have hp : v (t : ℚ) * v (bernoulli i) ≤ 1 := by
        obtain ⟨u, hu⟩ := hqt
        rw [hu, Nat.cast_mul, map_mul, mul_right_comm, ← map_mul]
        exact mul_le_one' hval.1 (hnat u)
      have hpow : v (t : ℚ) ^ (k - 2 - i) ≤ v (t : ℚ) := by
        simpa only [pow_one] using
          pow_le_pow_right_of_le_one' (hnat t) (show 1 ≤ k - 2 - i by omega)
      rw [show k - 1 - i = 1 + (k - 2 - i) by omega, pow_add, pow_one]
      calc
        _ = (v (t : ℚ) * v (bernoulli i)) *
              v (((k + 1).choose i : ℕ) : ℚ) * v (t : ℚ) ^ (k - 2 - i) := by ac_rfl
        _ ≤ v (t : ℚ) ^ (k - 2 - i) :=
          mul_le_of_le_one_left zero_le (mul_le_one' hp hcoeff)
        _ ≤ _ := hpow
  have hcast := bernoulli_moment_expansion t k
  change _ = _ + (t : ℚ) ^ 2 * ∑ i ∈ range k, f i at hcast
  rw [hcast, add_sub_cancel_left, map_mul, map_pow, show 3 = 2 + 1 by decide, pow_add, pow_one]
  exact mul_le_mul_of_nonneg_left hsum zero_le

/-- The Faulhaber remainder modulo q³ for a sum of length q. -/
theorem prime_cube_moment_bernoulli_remainder (q k : ℕ) [Fact q.Prime]
    (hq : 5 ≤ q) (hk : 4 ≤ k) (heven : Even k)
    (hden : ¬ q ∣ k + 1) (hpred : ¬ q - 1 ∣ k - 2) :
    Rat.padicValuation q (((rangeMoment ℤ q k : ℤ) : ℚ) - (q : ℚ) * bernoulli k) ≤
      Rat.padicValuation q (q : ℚ) ^ 3 :=
  cube_moment_bernoulli_remainder_of_dvd q q k (dvd_refl q) hq hk heven hden hpred

/-- For exponents below q−1, the complete square test at q is
equivalent to divisibility of the Bernoulli numerator. -/
theorem prime_square_dvd_moment_iff_bernoulli_num (q k : ℕ) [Fact q.Prime]
    (hk : k ≠ 0) (hbound : k + 1 < q) :
    (q : ℤ) ^ 2 ∣ rangeMoment ℤ q k ↔ (q : ℤ) ∣ (bernoulli k).num := by
  let v := Rat.padicValuation q
  obtain ⟨z, r, hz, he, hr, _⟩ := bernoulli_moment_decomp q k hk hbound
  have hq : q.Prime := Fact.out
  have hvq : v (q : ℚ) < 1 := by
    rw [← Int.cast_natCast, Rat.padicValuation_cast, Int.padicValuation_lt_one_iff]
  have hqr : v ((q : ℚ) * r) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hr) hvq
  rw [hz, pow_two, mul_dvd_mul_iff_left (by exact_mod_cast hq.ne_zero : (q : ℤ) ≠ 0)]
  rw [← Int.padicValuation_lt_one_iff, ← Rat.padicValuation_cast,
    ← rat_valuation_lt_one_iff_num_dvd q _ (bernoulli_valuation_le_one_of_lt q k hbound)]
  change v (z : ℚ) < 1 ↔ v (bernoulli k) < 1
  constructor
  · intro h
    rw [show bernoulli k = (z : ℚ) - (q : ℚ) * r by linarith]
    exact v.map_sub_lt h hqr
  · intro h
    rw [he]
    exact v.map_add_lt h hqr

private theorem int_valuation_lt_prime_iff_square_dvd (q : ℕ) [Fact q.Prime] (z : ℤ) :
    Rat.padicValuation q (z : ℚ) < Rat.padicValuation q (q : ℚ) ↔ (q : ℤ) ^ 2 ∣ z := by
  let v := Rat.padicValuation q
  have hq : q.Prime := Fact.out
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hvq : 0 < v (q : ℚ) := by
    rw [zero_lt_iff, ne_eq, Valuation.zero_iff]
    exact hq0
  by_cases hd : (q : ℤ) ∣ z
  · obtain ⟨t, rfl⟩ := hd
    rw [Int.cast_mul, Int.cast_natCast, map_mul, mul_lt_iff_lt_one_right hvq,
      Rat.padicValuation_cast, Int.padicValuation_lt_one_iff, pow_two,
      mul_dvd_mul_iff_left (by exact_mod_cast hq.ne_zero : (q : ℤ) ≠ 0)]
  · have hn := Int.padicValuation_eq_one_iff.mpr hd
    rw [Rat.padicValuation_cast, hn, ← Int.cast_natCast, Rat.padicValuation_cast]
    exact iff_of_false (not_lt_of_ge (Int.padicValuation_le_one q _))
      (fun h => hd ((dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)).trans h))

private theorem rat_valuation_lt_prime_iff_square_dvd_num (q : ℕ) [Fact q.Prime] (x : ℚ)
    (hx : Rat.padicValuation q x ≤ 1) :
    Rat.padicValuation q x < Rat.padicValuation q (q : ℚ) ↔ (q : ℤ) ^ 2 ∣ x.num := by
  have hd : ¬ (q : ℤ) ∣ (x.den : ℤ) := by
    exact fun h => (Rat.padicValuation_le_one_iff.mp hx) (Int.natCast_dvd_natCast.mp h)
  have he : Rat.padicValuation q (x.den : ℚ) = 1 := by
    rw [← Int.cast_natCast, Rat.padicValuation_cast, Int.padicValuation_eq_one_iff]
    exact hd
  nth_rw 1 [← x.num_div_den]
  rw [map_div₀, he, div_one, int_valuation_lt_prime_iff_square_dvd]

private theorem int_valuation_le_prime_pow_iff_dvd (p a : ℕ) [Fact p.Prime] (z : ℤ) :
    Rat.padicValuation p (z : ℚ) ≤ Rat.padicValuation p (p : ℚ) ^ a ↔ (p : ℤ) ^ a ∣ z := by
  let v := Rat.padicValuation p
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hv : 0 < v (p : ℚ) := by
    rw [zero_lt_iff, ne_eq, Valuation.zero_iff]
    exact_mod_cast hp.ne_zero
  have hlt : v (p : ℚ) < 1 := by
    rw [← Int.cast_natCast, Rat.padicValuation_cast, Int.padicValuation_lt_one_iff]
  induction a generalizing z with
  | zero =>
    simp only [pow_zero, one_dvd, iff_true, Rat.padicValuation_cast]
    exact Int.padicValuation_le_one p z
  | succ a ih =>
    by_cases h : (p : ℤ) ∣ z
    · obtain ⟨u, rfl⟩ := h
      rw [Int.cast_mul, Int.cast_natCast, map_mul, pow_succ' (v (p : ℚ)) a,
        mul_le_mul_iff_right₀ hv, pow_succ' (p : ℤ) a, mul_dvd_mul_iff_left hp0]
      exact ih u
    · have hval : v (z : ℚ) = 1 := by
        rw [Rat.padicValuation_cast]
        exact Int.padicValuation_eq_one_iff.mpr h
      rw [hval]
      exact iff_of_false
        (not_le_of_gt (pow_lt_one₀ zero_le hlt (by omega : a + 1 ≠ 0)))
        (fun hd => h ((dvd_pow_self _ (by omega : a + 1 ≠ 0)).trans hd))

private theorem rat_valuation_le_prime_pow_iff_num_dvd (p a : ℕ) [Fact p.Prime] (x : ℚ)
    (hx : Rat.padicValuation p x ≤ 1) :
    Rat.padicValuation p x ≤ Rat.padicValuation p (p : ℚ) ^ a ↔ (p : ℤ) ^ a ∣ x.num := by
  have hd : ¬ (p : ℤ) ∣ (x.den : ℤ) :=
    fun h => (Rat.padicValuation_le_one_iff.mp hx) (Int.natCast_dvd_natCast.mp h)
  have he : Rat.padicValuation p (x.den : ℚ) = 1 := by
    rw [← Int.cast_natCast, Rat.padicValuation_cast, Int.padicValuation_eq_one_iff]
    exact hd
  nth_rw 1 [← x.num_div_den]
  rw [map_div₀, he, div_one, int_valuation_le_prime_pow_iff_dvd]

/-- On a block of length p^a, the moment at precision a + s
detects numerator divisibility at precision s when s ≤ 2a. -/
theorem primePower_dvd_moment_iff_bernoulli_num (p a s k : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (ha : 0 < a) (hs : s ≤ 2 * a) (hk : 4 ≤ k) (he : Even k)
    (hden : ¬ p ∣ k + 1) (hclass : ¬ p - 1 ∣ k) (hpred : ¬ p - 1 ∣ k - 2) :
    (p : ℤ) ^ (a + s) ∣ rangeMoment ℤ (p ^ a) k ↔
      (p : ℤ) ^ s ∣ (bernoulli k).num := by
  let v := Rat.padicValuation p
  let z := rangeMoment ℤ (p ^ a) k
  let w := (p : ℚ) ^ a * bernoulli k
  have hprime : p.Prime := Fact.out
  have hv : 0 < v (p : ℚ) := by
    rw [zero_lt_iff, ne_eq, Valuation.zero_iff]
    exact_mod_cast hprime.ne_zero
  have hb := (bernoulli_valuation_bound p k hp).2 hclass
  have hr := cube_moment_bernoulli_remainder_of_dvd p (p ^ a) k
    (dvd_pow_self _ (by omega)) hp hk he hden hpred
  simp only [Nat.cast_pow, map_pow, ← pow_mul] at hr
  change v ((z : ℚ) - w) ≤ v (p : ℚ) ^ (a * 3) at hr
  have hval : v (p : ℚ) ≤ 1 := by
    rw [← Int.cast_natCast, Rat.padicValuation_cast]
    exact Int.padicValuation_le_one _ _
  have hr' := hr.trans (pow_le_pow_right_of_le_one' hval (show a + s ≤ a * 3 by omega))
  have hdiff : v (z : ℚ) ≤ v (p : ℚ) ^ (a + s) ↔ v w ≤ v (p : ℚ) ^ (a + s) := by
    constructor
    · intro h
      rw [show w = (z : ℚ) - ((z : ℚ) - w) by ring]
      exact v.map_sub_le h hr'
    · intro h
      rw [show (z : ℚ) = w + ((z : ℚ) - w) by ring]
      exact v.map_add_le h hr'
  rw [← int_valuation_le_prime_pow_iff_dvd, hdiff,
    ← rat_valuation_le_prime_pow_iff_num_dvd p _ _ hb]
  change v ((p : ℚ) ^ a * bernoulli k) ≤ v (p : ℚ) ^ (a + s) ↔ _
  rw [map_mul, map_pow, pow_add,
    mul_le_mul_iff_right₀ (pow_pos hv _)]

/-- At every prime power, the cube test sees exactly twice the
prime-power exponent in the Bernoulli numerator. -/
theorem primePower_cube_dvd_moment_iff_bernoulli_num (p a k : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (ha : 0 < a) (hk : 4 ≤ k) (he : Even k)
    (hden : ¬ p ∣ k + 1) (hclass : ¬ p - 1 ∣ k) (hpred : ¬ p - 1 ∣ k - 2) :
    ((p : ℤ) ^ a) ^ 3 ∣ rangeMoment ℤ (p ^ a) k ↔
      (p : ℤ) ^ (2 * a) ∣ (bernoulli k).num := by
  rw [← pow_mul, show a * 3 = a + 2 * a by omega]
  exact primePower_dvd_moment_iff_bernoulli_num p a (2 * a) k hp ha le_rfl hk he hden hclass hpred

/-- For an irregular index k below q−1, the admissible cube class is
determined by a combination of B_k and B_(k+q−1) modulo q². -/
theorem admissible_prime_cube_class_iff_bernoulli (q k : ℕ) [Fact q.Prime]
    (hq : 5 ≤ q) (hk : 4 ≤ k) (hbound : k + 1 < q) (heven : Even k)
    (hd : (q : ℤ) ^ 2 ∣ rangeMoment ℤ q k) :
    let b := bernoulli k
    let b' := bernoulli (k + (q - 1))
    (q : ℤ) ^ 3 ∣ rangeMoment ℤ q (q * (k + 3) - 3) ↔
      (q : ℤ) ^ 2 ∣ (2 * ((k : ℚ) + 1) * b + (k : ℚ) * ((k : ℚ) + 3) * (b' - b)).num := by
  let R := ZMod (q ^ 3)
  let v := Rat.padicValuation q
  let e := k + (q - 1)
  let m := q * (k + 3) - 3
  let a := 2 * ((k : ℤ) + 1)
  let c := (k : ℤ) * ((k : ℤ) + 3)
  let b := bernoulli k
  let b' := bernoulli e
  let n := (a : ℚ) * b + (c : ℚ) * (b' - b)
  let s := rangeMoment ℤ q k
  let s' := rangeMoment ℤ q e
  let z := a * s + c * (s' - s)
  have hprime : q.Prime := Fact.out
  have hknd : ¬ q - 1 ∣ k := fun h =>
    (by omega : ¬ q - 1 ≤ k) (Nat.le_of_dvd (by omega) h)
  have hend : ¬ q - 1 ∣ e := by
    intro h
    exact hknd (by simpa [e] using Nat.dvd_sub h (dvd_refl (q - 1)))
  have he : k + (k + 3) * (q - 1) = m := by
    have hle : k + 3 ≤ (k + 3) * q := by
      simpa using Nat.mul_le_mul_left (k + 3) hprime.one_le
    dsimp [m]
    rw [Nat.mul_sub_left_distrib, mul_one, Nat.mul_comm q (k + 3)]
    omega
  have hcoeff : (q : ℤ) ^ 3 ∣ rangeMoment ℤ q m ↔ (q : ℤ) ^ 3 ∣ z := by
    change (q : ℤ) ^ 3 ∣ rangeMoment ℤ q m ↔ (q : ℤ) ^ 3 ∣ a * s + c * (s' - s)
    simp only [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change Int.castRingHom R (rangeMoment ℤ q m) = 0 ↔
      Int.castRingHom R (a * s + c * (s' - s)) = 0
    simp only [a, c, s, s', map_add, map_sub, map_mul, map_ofNat, map_one, map_natCast,
      map_rangeMoment]
    have hr (j : ℕ) (hj : j ≠ 0) : rangeMoment R q j = ∑ i ∈ Ico 1 q, (i : R) ^ j := by
      unfold rangeMoment
      rw [sum_range_eq_add_Ico _ hprime.pos, Nat.cast_zero, zero_pow hj, zero_add]
    rw [hr m (by dsimp [m]; nlinarith), hr k (by omega), hr e (by dsimp [e]; omega), ← he]
    exact admissible_prime_cube_class_iff_two_moments q k hq (by omega) (by omega) hd hknd
  have hdq : ¬ q ∣ k + 1 := fun h => (by omega : ¬ q ≤ k + 1) (Nat.le_of_dvd (by omega) h)
  have hde : ¬ q ∣ e + 1 := by
    have heq : e + 1 = k + q := by dsimp [e]; omega
    rw [heq]
    intro h
    have hh := Nat.dvd_sub h (dvd_refl q)
    exact (by omega : ¬ q ≤ k) (Nat.le_of_dvd (by omega) (by simpa using hh))
  have hpred : ¬ q - 1 ∣ k - 2 := fun h =>
    (by omega : ¬ q - 1 ≤ k - 2) (Nat.le_of_dvd (by omega) h)
  have hpred' : ¬ q - 1 ∣ e - 2 := by
    rw [show e - 2 = (k - 2) + (q - 1) by dsimp [e]; omega]
    intro h
    apply hpred
    simpa using Nat.dvd_sub h (dvd_refl (q - 1))
  have heven' : Even e := by
    have ho := hprime.odd_of_ne_two (by omega)
    obtain ⟨j, hj⟩ := ho
    exact heven.add ⟨j, by omega⟩
  have hrem := prime_cube_moment_bernoulli_remainder q k hq hk heven hdq hpred
  have hrem' := prime_cube_moment_bernoulli_remainder q e hq (by dsimp [e]; omega) heven' hde hpred'
  have hv (l : ℤ) : v (l : ℚ) ≤ 1 := by
    rw [Rat.padicValuation_cast]
    exact Int.padicValuation_le_one q l
  have hz : v ((z : ℚ) - (q : ℚ) * n) ≤ v (q : ℚ) ^ 3 := by
    rw [show (z : ℚ) - (q : ℚ) * n =
      (a : ℚ) * ((s : ℚ) - (q : ℚ) * b) +
        (c : ℚ) * (((s' : ℚ) - (q : ℚ) * b') - ((s : ℚ) - (q : ℚ) * b)) by
      dsimp [z, n]; push_cast; ring]
    apply v.map_add_le
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (hv a)).trans hrem
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (hv c)).trans (v.map_sub_le hrem' hrem)
  have hq0 : 0 < v (q : ℚ) := by
    rw [zero_lt_iff, ne_eq, Valuation.zero_iff]
    exact_mod_cast hprime.ne_zero
  have hqlt : v (q : ℚ) < 1 := by
    rw [← Int.cast_natCast, Rat.padicValuation_cast, Int.padicValuation_lt_one_iff]
  have hsmall : v ((z : ℚ) - (q : ℚ) * n) < v (q : ℚ) ^ 2 := by
    apply hz.trans_lt
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos hq0 _) hqlt
  have hn : v n ≤ 1 := by
    change v ((a : ℚ) * b + (c : ℚ) * (b' - b)) ≤ 1
    apply v.map_add_le
    · rw [map_mul]
      exact mul_le_one' (hv a) ((bernoulli_valuation_bound q k hq).2 hknd)
    · rw [map_mul]
      exact mul_le_one' (hv c) (v.map_sub_le ((bernoulli_valuation_bound q e hq).2 hend)
        ((bernoulli_valuation_bound q k hq).2 hknd))
  have hqd : (q : ℤ) ∣ z := by
    exact dvd_add (dvd_mul_of_dvd_right (prime_dvd_rangeMoment q k (by omega) hknd) _)
      (dvd_mul_of_dvd_right (dvd_sub (prime_dvd_rangeMoment q e (by dsimp [e]; omega) hend)
        (prime_dvd_rangeMoment q k (by omega) hknd)) _)
  have hval : (q : ℤ) ^ 3 ∣ z ↔ v (z : ℚ) < v (q : ℚ) ^ 2 := by
    obtain ⟨u, hu⟩ := hqd
    rw [hu, pow_succ' _ 2, mul_dvd_mul_iff_left (by exact_mod_cast hprime.ne_zero : (q : ℤ) ≠ 0),
      ← int_valuation_lt_prime_iff_square_dvd, Int.cast_mul, Int.cast_natCast, map_mul, pow_two]
    rw [mul_lt_mul_iff_right₀ hq0]
  have hrel : v (z : ℚ) < v (q : ℚ) ^ 2 ↔ v ((q : ℚ) * n) < v (q : ℚ) ^ 2 := by
    constructor
    · intro h
      rw [show (q : ℚ) * n = (z : ℚ) - ((z : ℚ) - (q : ℚ) * n) by ring]
      exact v.map_sub_lt h hsmall
    · intro h
      rw [show (z : ℚ) = (q : ℚ) * n + ((z : ℚ) - (q : ℚ) * n) by ring]
      exact v.map_add_lt h hsmall
  have hn_eq : n = 2 * ((k : ℚ) + 1) * b + (k : ℚ) * ((k : ℚ) + 3) * (b' - b) := by
    dsimp [n, a, c]
    push_cast
    rfl
  dsimp only
  rw [← hn_eq]
  rw [hcoeff, hval, hrel, map_mul, pow_two, mul_lt_mul_iff_right₀ hq0]
  exact rat_valuation_lt_prime_iff_square_dvd_num q n hn

/-- At even exponents below q−1, the cube test sees exactly two digits
of the Bernoulli numerator. -/
theorem prime_cube_dvd_moment_iff_bernoulli_num (q k : ℕ) [Fact q.Prime]
    (hk : 4 ≤ k) (heven : Even k) (hbound : k + 1 < q) :
    (q : ℤ) ^ 3 ∣ rangeMoment ℤ q k ↔ (q : ℤ) ^ 2 ∣ (bernoulli k).num := by
  let v := Rat.padicValuation q
  have hq : q.Prime := Fact.out
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hvq : 0 < v (q : ℚ) := by
    rw [zero_lt_iff, ne_eq, Valuation.zero_iff]
    exact hq0
  obtain ⟨z, r, hz, he, _, htail⟩ := bernoulli_moment_decomp q k (by omega) hbound
  have hodd : Odd (k - 1) := by
    obtain ⟨j, hj⟩ := heven
    exact ⟨j - 1, by omega⟩
  have hr := htail (bernoulli_eq_zero_of_odd hodd (by omega))
  have hqr : v ((q : ℚ) * r) < v (q : ℚ) := by
    rw [map_mul, mul_lt_iff_lt_one_right hvq]
    exact hr
  rw [hz, pow_succ', mul_dvd_mul_iff_left (by exact_mod_cast hq.ne_zero : (q : ℤ) ≠ 0),
    ← int_valuation_lt_prime_iff_square_dvd,
    ← rat_valuation_lt_prime_iff_square_dvd_num q _ (bernoulli_valuation_le_one_of_lt q k hbound)]
  change v (z : ℚ) < v (q : ℚ) ↔ v (bernoulli k) < v (q : ℚ)
  constructor
  · intro h
    rw [show bernoulli k = (z : ℚ) - (q : ℚ) * r by linarith]
    exact v.map_sub_lt h hqr
  · intro h
    rw [he]
    exact v.map_add_lt h hqr

/-- Quartic vanishing at a prime divisor forces an irregular Bernoulli index.
The index is the residue of n−3 between 2 and p−3. -/
theorem quartic_zero_bernoulli_index (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hpn : p ∣ n)
    (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let r := (n - 3) % (p - 1)
    2 ≤ r ∧ r ≤ p - 3 ∧ Even r ∧ (p : ℤ) ∣ (bernoulli r).num := by
  let r := (n - 3) % (p - 1)
  let j := (n - 3) / (p - 1)
  have he : n - 3 = r + j * (p - 1) := by
    simpa only [r, j, Nat.mul_comm j] using (Nat.mod_add_div (n - 3) (p - 1)).symm
  have hrlt : r < p - 1 := Nat.mod_lt _ (by omega)
  have hrpos : 0 < r := by
    refine Nat.pos_of_ne_zero ?_
    intro h
    exact not_quartic_zero_of_exceptional_prime n p (by omega) ho (by omega) hpn
      (Nat.dvd_iff_mod_eq_zero.mpr h) hd
  have hpodd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hperiod : 2 ∣ p - 1 := by
    obtain ⟨k, hk⟩ := hpodd
    exact ⟨k, by omega⟩
  have hen : Even (n - 3) := by
    obtain ⟨k, hk⟩ := ho
    exact ⟨k - 1, by omega⟩
  have hre : Even r := by
    rw [Nat.even_iff] at hen ⊢
    have hmul := Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right hperiod j)
    rw [he, Nat.add_mod, hmul, add_zero, Nat.mod_mod] at hen
    exact hen
  have hr2 : 2 ≤ r := by rw [Nat.even_iff] at hre; omega
  have hrbound : r ≤ p - 3 := by
    rw [Nat.even_iff] at hre
    rw [Nat.odd_iff] at hpodd
    omega
  have hpe : ¬ p ∣ n - 3 := by
    intro h
    have hh := Nat.dvd_sub hpn h
    rw [show n - (n - 3) = 3 by omega] at hh
    exact (not_le_of_gt (by omega : 3 < p)) (Nat.le_of_dvd (by decide) hh)
  have hnr : ¬ p - 1 ∣ r := fun h =>
    (not_le_of_gt hrlt) (Nat.le_of_dvd hrpos h)
  have hc := ((prime_obstructions_of_quartic_zero n (by omega) ho hd).2 p Fact.out hpn).2
  have hs := (pow_dvd_pow (p : ℤ) (by decide : 2 ≤ 3)).trans hc
  rw [he] at hpe hs
  have hr := (prime_square_dvd_moment_add_period_iff_aux p r j hp hr2 hnr).2 hpe hs
  exact ⟨hr2, hrbound, hre, (prime_square_dvd_moment_iff_bernoulli_num p r (by omega)
    (by omega)).mp hr⟩

private theorem prime_cube_test_at_bernoulli_index (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (hp : 5 ≤ p) (hpn : p ∣ n) :
    let k := (n - 3) % (p - 1)
    (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (n - 3) ↔
      (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (p * (k + 3) - 3) := by
  let k := (n - 3) % (p - 1)
  let N := p * (k + 3)
  have hp' : Nat.Prime p := Fact.out
  have hN : 7 ≤ N := by
    exact (by decide : 7 ≤ 5 * 3).trans (Nat.mul_le_mul hp (show 3 ≤ k + 3 by omega))
  have hNp : p ∣ N := dvd_mul_right p _
  have hm : N - 3 = k + (k + 3) * (p - 1) := by
    have hle : k + 3 ≤ (k + 3) * p := by
      simpa using Nat.mul_le_mul_left (k + 3) hp'.one_le
    dsimp [N]
    rw [Nat.mul_sub_left_distrib, mul_one, Nat.mul_comm p (k + 3)]
    omega
  have hcop := (Nat.coprime_self_sub_right (show 1 ≤ p by omega)).mpr (Nat.coprime_one_right p)
  have hmod : (n - 3) % (p * (p - 1)) = (N - 3) % (p * (p - 1)) := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
    constructor
    · have h : n ≡ N [MOD p] := (Nat.modEq_zero_iff_dvd.mpr hpn).trans
        (Nat.modEq_zero_iff_dvd.mpr hNp).symm
      apply Nat.ModEq.add_right_cancel' 3
      simpa only [Nat.sub_add_cancel (show 3 ≤ n by omega),
        Nat.sub_add_cancel (show 3 ≤ N by omega)] using h
    · have hlt : k < p - 1 := Nat.mod_lt _ (by omega)
      change k = (N - 3) % (p - 1)
      rw [hm, Nat.mul_comm (k + 3), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  change _ ↔ (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (N - 3)
  rw [prime_cube_test_mod_short_period_of_dvd n p hn hp hpn,
    prime_cube_test_mod_short_period_of_dvd N p hN hp hNp, hmod]

/-- Every prime divisor of a quartic-zero odd input satisfies the
two-Bernoulli congruence at the reduced index of n−3. -/
theorem quartic_zero_bernoulli_combo_index (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hpn : p ∣ n)
    (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let k := (n - 3) % (p - 1)
    let b := bernoulli k
    let b' := bernoulli (k + (p - 1))
    4 ≤ k ∧ k ≤ p - 3 ∧ Even k ∧ (p : ℤ) ∣ b.num ∧
      (p : ℤ) ^ 2 ∣ (2 * ((k : ℚ) + 1) * b + (k : ℚ) * ((k : ℚ) + 3) * (b' - b)).num := by
  let k := (n - 3) % (p - 1)
  have hp' : Nat.Prime p := Fact.out
  obtain ⟨hk, hkle, hke, hb⟩ := quartic_zero_bernoulli_index n p hn ho hp hpn hd
  change 2 ≤ k at hk
  change k ≤ p - 3 at hkle
  change Even k at hke
  change (p : ℤ) ∣ (bernoulli k).num at hb
  have hs := (prime_square_dvd_moment_iff_bernoulli_num p k (by omega) (by omega)).mpr hb
  have h4 : 4 ≤ k := by
    by_contra! h
    have hk2 : k = 2 := by rw [Nat.even_iff] at hke; omega
    exact prime_square_not_dvd_second_moment p (hk2 ▸ hs)
  refine ⟨h4, hkle, hke, hb, ?_⟩
  have hc := ((prime_obstructions_of_quartic_zero n (by omega) ho hd).2 p hp' hpn).2
  exact (admissible_prime_cube_class_iff_bernoulli p k hp h4 (by omega) hke hs).mp
    ((prime_cube_test_at_bernoulli_index n p hn hp hpn).mp hc)

/-- The Bernoulli conditions on a reduced exponent that are needed
for the prime-square and admissible prime-cube tests. -/
def bernoulliCubeAdmissible (p k : ℕ) : Prop :=
  let b := bernoulli k
  let b' := bernoulli (k + (p - 1))
  4 ≤ k ∧ k ≤ p - 3 ∧ Even k ∧ (p : ℤ) ∣ b.num ∧
    (p : ℤ) ^ 2 ∣ (2 * ((k : ℚ) + 1) * b + (k : ℚ) * ((k : ℚ) + 3) * (b' - b)).num

/-- For odd squarefree inputs the Bernoulli conditions at the prime
divisors characterize quartic vanishing. -/
theorem quartic_zero_iff_squarefree_bernoulli_tests (n : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hs : Squarefree n) :
    n ^ 4 ∣ (∑ i ∈ Ico 1 n, i ^ (n - 2)) ↔
      ∀ p : ℕ, p.Prime → p ∣ n →
        5 ≤ p ∧ bernoulliCubeAdmissible p ((n - 3) % (p - 1)) := by
  constructor
  · intro hd p hp hpn
    let : Fact p.Prime := ⟨hp⟩
    have h5 := ((prime_obstructions_of_quartic_zero n (by omega) ho hd).2 p hp hpn).1
    exact ⟨h5, quartic_zero_bernoulli_combo_index n p hn ho h5 hpn hd⟩
  · intro hb
    apply (quartic_zero_iff_squarefree_prime_tests n hn ho hs).mpr
    intro p hp hpn
    let : Fact p.Prime := ⟨hp⟩
    let k := (n - 3) % (p - 1)
    obtain ⟨h5, h4, hlt, he, hnum, hcombo⟩ := hb p hp hpn
    change 4 ≤ k at h4
    change k ≤ p - 3 at hlt
    have hbound : k + 1 < p := by omega
    have hsq := (prime_square_dvd_moment_iff_bernoulli_num p k (by omega) hbound).mpr hnum
    exact ⟨h5, (prime_cube_test_at_bernoulli_index n p hn h5 hpn).mpr
      ((admissible_prime_cube_class_iff_bernoulli p k h5 h4 hbound he hsq).mpr hcombo)⟩

/-- For a prime input, quartic vanishing is exactly square divisibility
of the numerator of B_(p−3). -/
theorem quartic_zero_prime_iff_bernoulli_num (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    p ^ 4 ∣ (∑ i ∈ Ico 1 p, i ^ (p - 2)) ↔ (p : ℤ) ^ 2 ∣ (bernoulli (p - 3)).num := by
  let : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two (by omega)
  have he : Even (p - 3) := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j - 1, by omega⟩
  have hc := prime_cube_dvd_moment_iff_bernoulli_num p (p - 3) (by omega) he (by omega)
  rw [quartic_zero_iff_squarefree_prime_tests p h7 ho hp.squarefree, ← hc]
  constructor
  · intro h
    exact (h p hp (dvd_refl p)).2
  · intro h q hq hqd
    have e := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqd
    subst q
    exact ⟨by omega, h⟩

/-- At a prime divisor, alignment is exactly the endpoint Bernoulli
index p−3. -/
theorem prime_divisor_alignment_iff_bernoulli_index (n p : ℕ)
    (hn : 7 ≤ n) (hp : p.Prime) (h5 : 5 ≤ p) (hpn : p ∣ n) :
    (∀ q : ℕ, q.Prime → q ∣ p →
      n ≡ p [MOD (q ^ (2 * p.factorization q)).totient]) ↔
      (n - 3) % (p - 1) = p - 3 := by
  rw [squarefree_alignment_iff n p hp.ne_zero hp.squarefree hpn]
  have hmod : (∀ q : ℕ, q.Prime → q ∣ p → n ≡ p [MOD q - 1]) ↔ n ≡ p [MOD p - 1] := by
    refine ⟨fun h => h p hp (dvd_refl _), ?_⟩
    intro h q hq hqp
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    exact h
  rw [hmod]
  have hshift : (n ≡ p [MOD p - 1]) ↔ (n - 3 ≡ p - 3 [MOD p - 1]) := by
    have hn' : 3 ≤ n := by omega
    have hp' : 3 ≤ p := by omega
    constructor
    · intro h
      apply Nat.ModEq.add_right_cancel' 3
      simpa only [Nat.sub_add_cancel hn', Nat.sub_add_cancel hp'] using h
    · intro h
      simpa only [Nat.sub_add_cancel hn', Nat.sub_add_cancel hp'] using h.add_right 3
  rw [hshift]
  change ((n - 3) % (p - 1) = (p - 3) % (p - 1)) ↔ _
  rw [Nat.mod_eq_of_lt (by omega : p - 3 < p - 1)]

/-- At an aligned prime divisor, the local cube test is precisely
square divisibility of the Bernoulli numerator at p−3. -/
theorem aligned_prime_cube_iff_bernoulli_num (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (hp : 7 ≤ p) (hpn : p ∣ n)
    (halign : ∀ q : ℕ, q.Prime → q ∣ p →
      n ≡ p [MOD (q ^ (2 * p.factorization q)).totient]) :
    (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (n - 3) ↔
      (p : ℤ) ^ 2 ∣ (bernoulli (p - 3)).num := by
  have hp' : p.Prime := Fact.out
  have hc : p.Coprime (p - 1) :=
    (Nat.coprime_self_sub_right hp'.one_le).mpr (Nat.coprime_one_right p)
  have hidx := (prime_divisor_alignment_iff_bernoulli_index n p hn hp' (by omega) hpn).mp halign
  have hmod : (n - 3) % (p * (p - 1)) = p - 3 := by
    have h : n ≡ p [MOD p] := by
      exact (Nat.modEq_zero_iff_dvd.mpr hpn).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).symm
    have h1 : n - 3 ≡ p - 3 [MOD p] := by
      apply Nat.ModEq.add_right_cancel' 3
      simpa only [Nat.sub_add_cancel (show 3 ≤ n by omega),
        Nat.sub_add_cancel (show 3 ≤ p by omega)] using h
    have h2 : n - 3 ≡ p - 3 [MOD p - 1] := by
      change _ = (p - 3) % (p - 1)
      rwa [Nat.mod_eq_of_lt (by omega : p - 3 < p - 1)]
    have hj := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h1, h2⟩
    change _ = (p - 3) % (p * (p - 1)) at hj
    have hlt : p - 3 < p * (p - 1) :=
      (by omega : p - 3 < p).trans_le (by simpa using Nat.mul_le_mul_left p (show 1 ≤ p - 1 by omega))
    simpa only [Nat.mod_eq_of_lt hlt] using hj
  have he : Even (p - 3) := by
    obtain ⟨j, hj⟩ := hp'.odd_of_ne_two (by omega)
    exact ⟨j - 1, by omega⟩
  rw [prime_cube_test_mod_short_period_of_dvd n p hn (by omega) hpn, hmod]
  exact prime_cube_dvd_moment_iff_bernoulli_num p (p - 3) (by omega) he (by omega)

/-- On the branch with no aligned proper divisor, the Bernoulli index
at every prime divisor of a composite quartic-zero input is at most p−5. -/
theorem quartic_zero_unaligned_prime_index (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hpn : p ∣ n)
    (hno : ∀ d : ℕ, 1 < d → d ∣ n → d < n →
      ¬ ∀ q : ℕ, q.Prime → q ∣ d →
        n ≡ d [MOD (q ^ (2 * d.factorization q)).totient])
    (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    (n - 3) % (p - 1) ≤ p - 5 := by
  have hp : p.Prime := Fact.out
  have h5 := ((prime_obstructions_of_quartic_zero n (by omega) ho hd).2 p hp hpn).1
  have hplt : p < n :=
    lt_of_le_of_ne (Nat.le_of_dvd (by omega : 0 < n) hpn) (fun h => hcomp (h ▸ hp))
  have hne : (n - 3) % (p - 1) ≠ p - 3 := fun h =>
    hno p hp.one_lt hpn hplt ((prime_divisor_alignment_iff_bernoulli_index n p hn hp h5 hpn).mpr h)
  obtain ⟨_, hle, he, _⟩ := quartic_zero_bernoulli_combo_index n p hn ho h5 hpn hd
  have hodd := hp.odd_of_ne_two (by omega)
  rw [Nat.odd_iff] at hodd
  rw [Nat.even_iff] at he
  omega

/-- At a repeated prime divisor on the unaligned branch, the
fifth-power moment test sees three Bernoulli numerator digits at the
canonical exponent modulo p²(p−1). -/
theorem quartic_zero_unaligned_square_prime_reduced_bernoulli_num (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hpn : p ^ 2 ∣ n)
    (hno : ∀ d : ℕ, 1 < d → d ∣ n → d < n →
      ¬ ∀ q : ℕ, q.Prime → q ∣ d →
        n ≡ d [MOD (q ^ (2 * d.factorization q)).totient])
    (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let k := (n - 3) % (p - 1)
    (p : ℤ) ^ 3 ∣ (bernoulli (p ^ 2 * (k + 3) - 3)).num := by
  let k := (n - 3) % (p - 1)
  let N := p ^ 2 * (k + 3)
  let e := N - 3
  let v := Rat.padicValuation p
  have hp : p.Prime := Fact.out
  have hpn' : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hpn
  have h5 := ((prime_obstructions_of_quartic_zero n (by omega) ho hd).2 p hp hpn').1
  obtain ⟨hl, _, he, _⟩ := quartic_zero_bernoulli_combo_index n p hn ho h5 hpn' hd
  change 4 ≤ k at hl
  change Even k at he
  have hu : k ≤ p - 5 := quartic_zero_unaligned_prime_index n p hn ho hcomp hpn' hno hd
  have hp7 : 7 ≤ p := by omega
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
  have hkN : k + 3 ≤ N := by
    simpa [N] using Nat.mul_le_mul_right (k + 3) hp2
  have hexp : e = k + (k + 3) * (p ^ 2 - 1) := by
    dsimp [e, N]
    rw [Nat.mul_sub_left_distrib, mul_one, Nat.mul_comm (p ^ 2) (k + 3)]
    dsimp [N] at hkN
    rw [Nat.mul_comm (p ^ 2) (k + 3)] at hkN
    omega
  have hperiod : p - 1 ∣ p ^ 2 - 1 := Nat.sub_one_dvd_pow_sub_one p 2
  have hkmod : e % (p - 1) = k := by
    rw [hexp, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right hperiod (k + 3)),
      add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : k < p - 1)]
  have hexp_bound : e < p ^ 2 * (p - 1) := by
    have hmul := Nat.mul_lt_mul_of_pos_left (show k + 3 < p - 1 by omega)
      (show 0 < p ^ 2 by positivity)
    dsimp [e, N]
    omega
  have hcanon : (n - 3) % (p ^ 2 * (p - 1)) = e := by
    have hcop := ((Nat.coprime_self_sub_right hp.one_le).mpr (Nat.coprime_one_right p)).pow_left 2
    have h1 : n - 3 ≡ e [MOD p ^ 2] := by
      have hh : n ≡ N [MOD p ^ 2] := (Nat.modEq_zero_iff_dvd.mpr hpn).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (p ^ 2) (k + 3))).symm
      apply Nat.ModEq.add_right_cancel' 3
      simpa only [e, Nat.sub_add_cancel (show 3 ≤ n by omega),
        Nat.sub_add_cancel (show 3 ≤ N by omega)] using hh
    have h2 : n - 3 ≡ e [MOD p - 1] := hkmod.symm
    have hm := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    change _ = e % (p ^ 2 * (p - 1)) at hm
    simpa only [Nat.mod_eq_of_lt hexp_bound] using hm
  have he' : Even e := by
    have hodd := hp.odd_of_ne_two (by omega)
    have hN : Odd N := by
      apply (show Odd (p ^ 2) from hodd.pow).mul
      obtain ⟨j, hj⟩ := he
      exact ⟨j + 1, by omega⟩
    obtain ⟨j, hj⟩ := hN
    exact ⟨j - 1, by dsimp [e]; omega⟩
  have hp_le_sq : p ≤ p ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_left p hp.one_le
  have hNmin : 14 ≤ N :=
    Nat.mul_le_mul (show 2 ≤ p ^ 2 by omega) (show 7 ≤ k + 3 by omega)
  have hemin : 6 ≤ e := by
    change 6 ≤ N - 3
    omega
  have hmoment : (6 : ZMod (p ^ 5)) * rangeMoment (ZMod (p ^ 5)) (p ^ 2) e = 0 := by
    by_contra h
    exact not_quartic_zero_of_prime_square_dvd_fifth_residue n p hn ho hp7 hpn
      (by simpa only [hcanon] using hemin) (by rwa [hcanon]) (by rwa [hcanon]) hd
  have h6 : IsUnit (6 : ZMod (p ^ 5)) := by
    have hndvd : ¬ p ∣ 6 := fun h =>
      (by omega : ¬ p ≤ 6) (Nat.le_of_dvd (by decide) h)
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 5)).mpr hndvd
  have hdiv : (p : ℤ) ^ 5 ∣ rangeMoment ℤ (p ^ 2) e := by
    rw [← Nat.cast_pow]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change Int.castRingHom (ZMod (p ^ 5)) _ = 0
    rw [map_rangeMoment]
    exact h6.mul_left_cancel (hmoment.trans (mul_zero _).symm)
  have heclass : ¬ p - 1 ∣ e := by
    rw [Nat.dvd_iff_mod_eq_zero, hkmod]
    omega
  have hepred : ¬ p - 1 ∣ e - 2 := by
    rw [show e - 2 = (k - 2) + (k + 3) * (p ^ 2 - 1) by rw [hexp]; omega]
    intro h
    have hk2 := Nat.dvd_sub h (dvd_mul_of_dvd_right hperiod (k + 3))
    have hle := Nat.le_of_dvd (by omega : 0 < k - 2) (by simpa using hk2)
    omega
  have heden : ¬ p ∣ e + 1 := by
    intro h
    have hN : p ∣ N := dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 2 ≠ 0)) _
    have hh := Nat.dvd_sub hN h
    rw [show N - (e + 1) = 2 by dsimp [e]; omega] at hh
    exact (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) hh)
  have hrem := cube_moment_bernoulli_remainder_of_dvd p (p ^ 2) e
    (dvd_pow_self p (by decide : 2 ≠ 0)) h5 (by omega) he' heden hepred
  simp only [Nat.cast_pow, map_pow, ← pow_mul] at hrem
  have hval : v (p : ℚ) ≤ 1 := by
    rw [← Int.cast_natCast, Rat.padicValuation_cast]
    exact Int.padicValuation_le_one p p
  have hrem' : v (((rangeMoment ℤ (p ^ 2) e : ℤ) : ℚ) - (p : ℚ) ^ 2 * bernoulli e) ≤
      v (p : ℚ) ^ 5 :=
    hrem.trans (pow_le_pow_right_of_le_one' hval (by decide : 5 ≤ 2 * 3))
  have hs := (int_valuation_le_prime_pow_iff_dvd p 5 _).mpr hdiv
  have hb : v ((p : ℚ) ^ 2 * bernoulli e) ≤ v (p : ℚ) ^ 5 := by
    rw [show (p : ℚ) ^ 2 * bernoulli e =
      ((rangeMoment ℤ (p ^ 2) e : ℤ) : ℚ) -
        (((rangeMoment ℤ (p ^ 2) e : ℤ) : ℚ) - (p : ℚ) ^ 2 * bernoulli e) by ring]
    exact v.map_sub_le hs hrem'
  have hv : 0 < v (p : ℚ) := by
    rw [zero_lt_iff, ne_eq, Valuation.zero_iff]
    exact_mod_cast hp.ne_zero
  rw [map_mul, map_pow, show 5 = 2 + 3 by decide, pow_add, mul_le_mul_iff_right₀ (pow_pos hv _)] at hb
  exact (rat_valuation_le_prime_pow_iff_num_dvd p 3 _ ((bernoulli_valuation_bound p e h5).2 heclass)).mp hb

/-- A prime larger than its odd cofactor must divide the numerator of
the Bernoulli number indexed by the cofactor minus three. -/
theorem cofactor_bernoulli_num_dvd_of_quartic_zero (c q : ℕ) (hc : Odd c) (hq : q.Prime)
    (hcq : c < q) (h5 : 5 ≤ c)
    (hd : (c * q) ^ 4 ∣ ∑ i ∈ Ico 1 (c * q), i ^ (c * q - 2)) :
    (q : ℤ) ∣ (bernoulli (c - 3)).num := by
  let : Fact q.Prime := ⟨hq⟩
  have ho := hc.mul (hq.odd_of_ne_two (by omega))
  have hn : 1 < c * q := by
    have hh := Nat.mul_le_mul h5 (show 5 ≤ q by omega)
    omega
  have hcube := ((prime_obstructions_of_quartic_zero (c * q) hn ho hd).2
    q hq (dvd_mul_left q c)).2
  have hsq := (pow_dvd_pow (q : ℤ) (by decide : 2 ≤ 3)).trans hcube
  exact (prime_square_dvd_moment_iff_bernoulli_num q (c - 3) (by omega) (by omega)).mp
    ((semiprime_large_factor_square_test c q h5 hcq).mp hsq)

/-- For an odd cofactor c below the prime q, quartic vanishing forces
the two-Bernoulli congruence at the larger factor. -/
theorem cofactor_bernoulli_combo_dvd_of_quartic_zero (c q : ℕ) [Fact q.Prime]
    (hc : Odd c) (hcq : c < q) (h7 : 7 ≤ c)
    (hd : (c * q) ^ 4 ∣ ∑ i ∈ Ico 1 (c * q), i ^ (c * q - 2)) :
    let k := c - 3
    let b := bernoulli k
    let b' := bernoulli (k + (q - 1))
    (q : ℤ) ^ 2 ∣ (2 * ((k : ℚ) + 1) * b + (k : ℚ) * ((k : ℚ) + 3) * (b' - b)).num := by
  have hq : q.Prime := Fact.out
  have ho := hc.mul (hq.odd_of_ne_two (by omega))
  have hn : 1 < c * q := by
    have hh := Nat.mul_le_mul h7 (show 7 ≤ q by omega)
    omega
  have he : Even (c - 3) := by
    obtain ⟨j, hj⟩ := hc
    exact ⟨j - 1, by omega⟩
  have hcube := ((prime_obstructions_of_quartic_zero (c * q) hn ho hd).2
    q hq (dvd_mul_left q c)).2
  have hsq := (semiprime_large_factor_square_test c q (by omega) hcq).mp
    ((pow_dvd_pow (q : ℤ) (by decide : 2 ≤ 3)).trans hcube)
  apply (admissible_prime_cube_class_iff_bernoulli q (c - 3)
    (by omega) (by omega) (by omega) he hsq).mp
  rw [show c - 3 + 3 = c by omega, Nat.mul_comm q c]
  exact hcube

/-- A semiprime with quartic vanishing has larger factor q dividing
the numerator of the fixed Bernoulli number B_(p−3). -/
theorem semiprime_bernoulli_num_dvd_of_quartic_zero (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (h5 : 5 ≤ p)
    (hd : (p * q) ^ 4 ∣ ∑ i ∈ Ico 1 (p * q), i ^ (p * q - 2)) :
    (q : ℤ) ∣ (bernoulli (p - 3)).num :=
  cofactor_bernoulli_num_dvd_of_quartic_zero p q (hp.odd_of_ne_two (by omega)) hq hpq h5 hd

private theorem bernoulli_even_ne_zero (j : ℕ) (hj : 0 < j) : bernoulli (2 * j) ≠ 0 := by
  intro hb
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let s := (range (2 * j + 2)).filter fun p => p.Prime ∧ (p - 1) ∣ 2 * j
  let r := ∑ p ∈ s.erase 2, (1 : ℚ) / p
  have hm : 2 ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_two, one_dvd _⟩
  have hr : Rat.padicValuation 2 r ≤ 1 := by
    apply Rat.padicValuation_le_one_iff.mpr
    have hc : (∏ p ∈ s.erase 2, ((1 : ℚ) / p).den).Coprime 2 := by
      refine Nat.Coprime.prod_left fun p hp => ?_
      have ⟨hne, hin⟩ := mem_erase.mp hp
      have hprime := (mem_filter.mp hin).2.1
      rw [show ((1 : ℚ) / p).den = p by simp [hprime.ne_zero]]
      exact (Nat.coprime_primes hprime Nat.prime_two).mpr hne
    exact (Nat.prime_two.coprime_iff_not_dvd).mp
      (Nat.Coprime.of_dvd_left (Rat.den_sum_dvd_prod_den _ _) hc).symm
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen j
  change (z : ℚ) = bernoulli (2 * j) + ∑ p ∈ s, (1 : ℚ) / p at hz
  rw [hb, zero_add, ← sum_erase_add _ _ hm] at hz
  have he : (1 / 2 : ℚ) = (z : ℚ) - r := by
    change (z : ℚ) = r + (1 : ℚ) / ↑(2 : ℕ) at hz
    push_cast at hz
    linarith
  have hval : Rat.padicValuation 2 (1 / 2 : ℚ) ≤ 1 := by
    rw [he]
    have hvz : Rat.padicValuation 2 (z : ℚ) ≤ 1 := by
      rw [Rat.padicValuation_cast]
      exact Int.padicValuation_le_one 2 z
    exact (Rat.padicValuation 2).map_sub_le hvz hr
  have hd := Rat.padicValuation_le_one_iff.mp hval
  norm_num at hd

private theorem cofactor_bernoulli_num_natAbs_pos (c : ℕ) (hc : Odd c) (h5 : 5 ≤ c) :
    0 < (bernoulli (c - 3)).num.natAbs := by
  rw [Int.natAbs_pos, Rat.num_ne_zero]
  obtain ⟨j, hj⟩ := hc
  have he : c - 3 = 2 * (j - 1) := by omega
  rw [he]
  exact bernoulli_even_ne_zero (j - 1) (by omega)

/-- For odd inputs the full prime-power tests are equivalent to
Bernoulli numerator divisibility at the actual exponent n−3,
together with the two exceptional-class exclusions. -/
theorem quartic_zero_iff_primePower_bernoulli_num (n : ℕ) (hn : 7 ≤ n) (ho : Odd n) :
    n ^ 4 ∣ (∑ i ∈ Ico 1 n, i ^ (n - 2)) ↔
      (¬ 3 ∣ n) ∧
        ∀ p a t : ℕ, p.Prime → n = p ^ (a + 1) * t → 0 < t → t.Coprime p →
          5 ≤ p ∧ (¬ p - 1 ∣ n - 3) ∧ (¬ p - 1 ∣ n - 5) ∧
            (p : ℤ) ^ (2 * (a + 1)) ∣ (bernoulli (n - 3)).num := by
  have he : Even (n - 3) := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j - 1, by omega⟩
  have hden (p : ℕ) (hp : 5 ≤ p) (hpn : p ∣ n) : ¬ p ∣ (n - 3) + 1 := by
    intro h
    have hh := Nat.dvd_sub hpn h
    rw [show n - ((n - 3) + 1) = 2 by omega] at hh
    exact (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) hh)
  have heq : n - 3 - 2 = n - 5 := by omega
  constructor
  · intro hd
    obtain ⟨h3, hprime⟩ := prime_obstructions_of_quartic_zero n (by omega) ho hd
    refine ⟨h3, ?_⟩
    intro p a t hp hfactor ht htp
    let : Fact p.Prime := ⟨hp⟩
    have hpn : p ∣ n := ⟨p ^ a * t, by rw [hfactor, pow_succ', mul_assoc]⟩
    obtain ⟨h5, hc⟩ := hprime p hp hpn
    have hclass : ¬ p - 1 ∣ n - 3 := fun h =>
      not_quartic_zero_of_exceptional_prime n p (by omega) ho (by omega) hpn h hd
    have hpred := lower_nonexceptional_of_prime_square n p hn h5 hpn
      ((pow_dvd_pow (p : ℤ) (by decide : 2 ≤ 3)).trans hc)
    refine ⟨h5, hclass, hpred, ?_⟩
    exact (primePower_cube_dvd_moment_iff_bernoulli_num p (a + 1) (n - 3) h5 (by omega)
      (by omega) he (hden p h5 hpn) hclass (by rwa [heq])).mp
      (primePower_cube_dvd_of_quartic_zero n p a t hn ho h5 ht hfactor htp hd)
  · rintro ⟨h3, htests⟩
    apply (quartic_zero_iff_primePower_tests n hn ho).mpr
    refine ⟨h3, ?_⟩
    intro p a t hp hfactor ht htp
    let : Fact p.Prime := ⟨hp⟩
    have hpn : p ∣ n := ⟨p ^ a * t, by rw [hfactor, pow_succ', mul_assoc]⟩
    obtain ⟨h5, hclass, hpred, hb⟩ := htests p a t hp hfactor ht htp
    exact (primePower_cube_dvd_moment_iff_bernoulli_num p (a + 1) (n - 3) h5 (by omega)
      (by omega) he (hden p h5 hpn) hclass (by rwa [heq])).mpr hb

/-- For odd n ≥ 7, quartic vanishing is equivalent to one Bernoulli
numerator divisibility condition and the two residue exclusions at
each prime divisor. The numerator is at the original index n−3. -/
theorem quartic_zero_iff_bernoulli_num (n : ℕ) (hn : 7 ≤ n) (ho : Odd n) :
    n ^ 4 ∣ (∑ i ∈ Ico 1 n, i ^ (n - 2)) ↔
      (∀ p : ℕ, p.Prime → p ∣ n →
        5 ≤ p ∧ (¬ p - 1 ∣ n - 3) ∧ (¬ p - 1 ∣ n - 5)) ∧
      (n : ℤ) ^ 2 ∣ (bernoulli (n - 3)).num := by
  let b := (bernoulli (n - 3)).num
  have hn0 : n ≠ 0 := by omega
  have hb0 : b.natAbs ≠ 0 := Nat.ne_of_gt (cofactor_bernoulli_num_natAbs_pos n ho (by omega))
  have hfac (p a t : ℕ) (hp : p.Prime) (hfactor : n = p ^ (a + 1) * t)
      (htp : t.Coprime p) : n.factorization p = a + 1 := by
    rw [hfactor, Nat.factorization_mul_apply_of_coprime (htp.symm.pow_left _),
      Nat.factorization_pow_self hp,
      Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp htp.symm), add_zero]
  constructor
  · intro hd
    have htests := ((quartic_zero_iff_primePower_bernoulli_num n hn ho).mp hd).2
    have hall (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) :
        5 ≤ p ∧ (¬ p - 1 ∣ n - 3) ∧ (¬ p - 1 ∣ n - 5) ∧
          (p : ℤ) ^ (2 * n.factorization p) ∣ b := by
      let : Fact p.Prime := ⟨hp⟩
      obtain ⟨a, t, hfactor, ht, htp⟩ := exact_prime_factor_exists n p hn0 hpn
      rw [hfac p a t hp hfactor htp]
      exact htests p a t hp hfactor ht htp
    refine ⟨fun p hp hpn => ?_, ?_⟩
    · obtain ⟨h5, hclass, hpred, _⟩ := hall p hp hpn
      exact ⟨h5, hclass, hpred⟩
    · change (n : ℤ) ^ 2 ∣ b
      rw [← Nat.cast_pow]
      apply Int.natCast_dvd.mpr
      apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ hn0) hb0).mp
      intro p hp
      rw [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
      by_cases hpn : p ∣ n
      · have hb := (hall p hp hpn).2.2.2
        rw [← Nat.cast_pow] at hb
        exact (hp.pow_dvd_iff_le_factorization hb0).mp (Int.natCast_dvd.mp hb)
      · rw [Nat.factorization_eq_zero_of_not_dvd hpn, mul_zero]
        exact Nat.zero_le _
  · rintro ⟨hprimes, hb⟩
    have h3 : ¬ 3 ∣ n := fun h => (by decide : ¬ 5 ≤ 3) (hprimes 3 Nat.prime_three h).1
    apply (quartic_zero_iff_primePower_bernoulli_num n hn ho).mpr
    refine ⟨h3, ?_⟩
    intro p a t hp hfactor ht htp
    have hpn : p ∣ n := ⟨p ^ a * t, by rw [hfactor, pow_succ', mul_assoc]⟩
    obtain ⟨h5, hclass, hpred⟩ := hprimes p hp hpn
    refine ⟨h5, hclass, hpred, ?_⟩
    have hpow : (p : ℤ) ^ (2 * (a + 1)) ∣ (n : ℤ) ^ 2 := by
      refine ⟨(t : ℤ) ^ 2, ?_⟩
      rw [hfactor, Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul, Nat.mul_comm (a + 1) 2]
    exact hpow.trans hb

/-- For fixed smaller prime p, only finitely many larger primes can
pass the quartic test. This bound is in terms of B_(p−3). -/
theorem semiprime_larger_factor_le_bernoulli_num (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (h5 : 5 ≤ p)
    (hd : (p * q) ^ 4 ∣ ∑ i ∈ Ico 1 (p * q), i ^ (p * q - 2)) :
    q ≤ (bernoulli (p - 3)).num.natAbs :=
  Nat.le_of_dvd (cofactor_bernoulli_num_natAbs_pos p (hp.odd_of_ne_two (by omega)) h5)
    (Int.natCast_dvd.mp (semiprime_bernoulli_num_dvd_of_quartic_zero p q hp hq hpq h5 hd))

/-- The fixed-cofactor Bernoulli numerator is nonzero at every odd
cofactor c ≥ 5, so its prime factors cover every prime divisor. -/
theorem cofactor_bernoulli_num_natAbs_ne_zero (c : ℕ) (hc : Odd c) (h5 : 5 ≤ c) :
    (bernoulli (c - 3)).num.natAbs ≠ 0 :=
  (cofactor_bernoulli_num_natAbs_pos c hc h5).ne'

/-- A fixed odd cofactor gives an explicit finite candidate set:
the primes through c and the prime factors of the Bernoulli numerator. -/
theorem prime_mem_cofactor_candidates (c q : ℕ) (hc : Odd c) (hq : q.Prime) (h5 : 5 ≤ c)
    (hd : (c * q) ^ 4 ∣ ∑ i ∈ Ico 1 (c * q), i ^ (c * q - 2)) :
    q ∈ ((range (c + 1)).filter Nat.Prime ∪ (bernoulli (c - 3)).num.natAbs.primeFactors) := by
  apply mem_union.mpr
  by_cases h : q ≤ c
  · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega), hq⟩)
  · have hnum := cofactor_bernoulli_num_dvd_of_quartic_zero c q hc hq (lt_of_not_ge h) h5 hd
    exact Or.inr (hq.mem_primeFactors (Int.natCast_dvd.mp hnum)
      (Nat.ne_of_gt (cofactor_bernoulli_num_natAbs_pos c hc h5)))

/-- A fixed odd cofactor gives a finite bound on the adjoining prime. -/
theorem prime_le_cofactor_bernoulli_bound (c q : ℕ) (hc : Odd c) (hq : q.Prime) (h5 : 5 ≤ c)
    (hd : (c * q) ^ 4 ∣ ∑ i ∈ Ico 1 (c * q), i ^ (c * q - 2)) :
    q ≤ max c (bernoulli (c - 3)).num.natAbs := by
  by_cases h : q ≤ c
  · exact h.trans (le_max_left _ _)
  · have hnum := cofactor_bernoulli_num_dvd_of_quartic_zero c q hc hq (lt_of_not_ge h) h5 hd
    exact (Nat.le_of_dvd (cofactor_bernoulli_num_natAbs_pos c hc h5)
      (Int.natCast_dvd.mp hnum)).trans (le_max_right _ _)

/-- Fixing the first two odd prime factors gives a finite bound on the
third prime in the quartic test. -/
theorem three_prime_largest_factor_le_bernoulli_bound (p q r : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (h3p : 3 ≤ p) (h3q : 3 ≤ q)
    (hd : (p * q * r) ^ 4 ∣ ∑ i ∈ Ico 1 (p * q * r), i ^ (p * q * r - 2)) :
    r ≤ max (p * q) (bernoulli (p * q - 3)).num.natAbs := by
  apply prime_le_cofactor_bernoulli_bound (p * q) r
    ((hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega))) hr _ hd
  exact (by decide : 5 ≤ 3 * 3).trans (Nat.mul_le_mul h3p h3q)

/-- A prime factor of a quartic-zero input has an admissible odd index
and the index also determines the input modulo p−1. -/
theorem admissible_prime_cube_class_of_quartic_zero (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hpn : p ∣ n)
    (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ j : Fin p, Odd j.val ∧ n ≡ j.val [MOD p - 1] ∧
      (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (p * j.val - 3) := by
  let m := p * (p - 1)
  have hm : 0 < m := Nat.mul_pos (by omega) (by omega)
  let r : Fin m := ⟨(n - 3) % m, Nat.mod_lt _ hm⟩
  have hrn : r.val + m * ((n - 3) / m) = n - 3 := Nat.mod_add_div _ _
  have hrp : p ∣ 3 + r.val := by
    have hm' : p ∣ m * ((n - 3) / m) := (dvd_mul_right p _).trans (dvd_mul_right m _)
    have h := Nat.dvd_sub hpn hm'
    rwa [show n - m * ((n - 3) / m) = 3 + r.val by omega] at h
  obtain ⟨j, hj⟩ := hrp
  have hpodd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hm2 : 2 ∣ m := by
    obtain ⟨k, hk⟩ := hpodd
    exact dvd_mul_of_dvd_right ⟨k, by omega⟩ _
  have hmr := Nat.dvd_mul_right m ((n - 3) / m)
  have hje : Odd j := by
    rw [Nat.odd_iff]
    have htwo := Nat.dvd_iff_mod_eq_zero.mp (hm2.trans hmr)
    have hmul := Nat.mul_mod p j 2
    rw [Nat.odd_iff.mp hpodd, one_mul, Nat.mod_mod] at hmul
    rw [Nat.odd_iff] at ho
    omega
  have hjlt : j < p := by
    have hrlt := r.isLt
    have hpp : m + p = p * p := by
      have h := Nat.mul_succ p (p - 1)
      rw [show (p - 1).succ = p by omega] at h
      exact h.symm
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    omega
  have hrex : p * j - 3 = r.val := by rw [← hj]; omega
  have hc := ((prime_obstructions_of_quartic_zero n (by omega) ho hd).2 p Fact.out hpn).2
  have hnj : n = p * j + m * ((n - 3) / m) := by omega
  have hnmod : n ≡ p * j [MOD p - 1] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (by omega : p * j ≤ n)).mpr
    rw [show n - p * j = m * ((n - 3) / m) by omega]
    exact (dvd_mul_left (p - 1) p).trans (dvd_mul_right m _)
  have hpmod : p ≡ 1 [MOD p - 1] :=
    ((Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mpr (dvd_refl _)).symm
  have hjmod : p * j ≡ j [MOD p - 1] := by simpa only [one_mul] using hpmod.mul_right j
  exact ⟨⟨j, hjlt⟩, hje, hnmod.trans hjmod, by
    simpa only [hrex] using (prime_cube_test_mod_short_period_of_dvd n p hn hp hpn).mp hc⟩

private theorem not_quartic_zero_of_cube_certificate (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hpn : p ∣ n)
    (hcert : ∀ j : Fin p, Odd j.val →
      ¬ (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (p * j.val - 3)) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  intro hd
  obtain ⟨j, he, _, hcube⟩ := admissible_prime_cube_class_of_quartic_zero n p hn ho hp hpn hd
  exact hcert j he hcube

/-- A finite single-survivor prime screen, a repeated-factor exclusion,
and a Bernoulli cofactor screen suffice to exclude a bounded composite. -/
theorem not_quartic_zero_of_unique_cube_survivor (n bound p c : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < (bound + 1) ^ 2)
    (hcert : ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ bound → ∀ j : Fin q, Odd j.val →
      (q : ℤ) ^ 3 ∣ rangeMoment ℤ q (q * j.val - 3) → q = p ∧ j.val = c)
    (hrepeat : n ≡ c [MOD p - 1] → p ^ 2 ∣ n →
      ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2))
    (hcofactor : ∀ q : ℕ, q.Prime → bound < q → n = p * q →
      q ≡ c [MOD p - 1] → ¬ (q : ℤ) ∣ (bernoulli (p - 3)).num) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  intro hd
  have htests := (prime_obstructions_of_quartic_zero n (by omega) ho hd).2
  have hsmall (r : ℕ) (hr : r.Prime) (hrd : r ∣ n) (hrb : r ≤ bound) :
      r = p ∧ n ≡ c [MOD p - 1] := by
    let : Fact r.Prime := ⟨hr⟩
    have hr5 := (htests r hr hrd).1
    obtain ⟨j, hodd, hj, hcube⟩ := admissible_prime_cube_class_of_quartic_zero n r hn ho hr5 hrd hd
    obtain ⟨hprime, hclass⟩ := hcert r hr hr5 hrb j hodd hcube
    exact ⟨hprime, by rwa [hclass, hprime] at hj⟩
  let d := n.minFac
  have hdp : d.Prime := Nat.minFac_prime (by omega)
  have hdd : d ∣ n := Nat.minFac_dvd n
  have hdb : d ≤ bound := by
    by_contra! h
    exact (not_le_of_gt hbound)
      ((Nat.pow_le_pow_left (by omega : bound + 1 ≤ d) 2).trans
        (Nat.minFac_sq_le_self (by omega) hcomp))
  obtain ⟨heq, hclass⟩ := hsmall d hdp hdd hdb
  have hp : p.Prime := heq ▸ hdp
  have hp5 : 5 ≤ p := heq ▸ (htests d hdp hdd).1
  have hpb : p ≤ bound := heq ▸ hdb
  have hnorepeat : ¬ p ^ 2 ∣ n := fun h => hrepeat hclass h hd
  obtain ⟨q, hq, hqbound, hnq⟩ := semiprime_of_unique_small_factor n bound p (by omega)
    hcomp hbound (fun r hr hrd hrb => (hsmall r hr hrd hrb).1) hnorepeat
  have hpmod : p ≡ 1 [MOD p - 1] :=
    ((Nat.modEq_iff_dvd' hp.one_le).mpr (dvd_refl _)).symm
  have hqmod : n ≡ q [MOD p - 1] := by simpa only [hnq, one_mul] using hpmod.mul_right q
  exact hcofactor q hq hqbound hnq (hqmod.symm.trans hclass)
    (semiprime_bernoulli_num_dvd_of_quartic_zero p q hp hq (by omega) hp5 (hnq ▸ hd))

private def modularPowerAux (m x k : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 =>
    if k = 0 then 1 % m else
      let y := modularPowerAux m x (k / 2) fuel
      (y ^ 2 * (if k % 2 = 0 then 1 else x)) % m

def modularPower (m x k : ℕ) : ℕ :=
  modularPowerAux m x k (k + 1)

private theorem cast_modularPowerAux (m x k fuel : ℕ) (hbound : k < fuel) :
    (modularPowerAux m x k fuel : ZMod m) = (x : ZMod m) ^ k := by
  induction fuel generalizing k with
  | zero => omega
  | succ fuel ih =>
    rw [modularPowerAux]
    split
    · rename_i h
      rw [h, pow_zero, ZMod.natCast_mod, Nat.cast_one]
    · rename_i h
      have hrec := ih (k / 2) (by omega)
      simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, hrec]
      have he : k = k / 2 + k / 2 + k % 2 := by omega
      conv_rhs => rw [he, pow_add, pow_add, ← pow_two]
      congr 1
      split
      · rename_i h0
        rw [h0, pow_zero, Nat.cast_one]
      · rename_i h0
        rw [show k % 2 = 1 by omega, pow_one]

private theorem cast_modularPower (m x k : ℕ) :
    (modularPower m x k : ZMod m) = (x : ZMod m) ^ k :=
  cast_modularPowerAux m x k (k + 1) (Nat.lt_succ_self k)

/-- The binary modular evaluator agrees with exponentiation in ZMod. -/
theorem modularPower_cast (m x k : ℕ) :
    (modularPower m x k : ZMod m) = (x : ZMod m) ^ k :=
  cast_modularPower m x k

theorem scaled_moment_eq_of_modular_sum (p a b k x : ℕ)
    (h : (∑ i ∈ range p, modularPower (p ^ b) i k) % p ^ b = x) :
    let R := ZMod (p ^ (a + b))
    (p : R) ^ a * rangeMoment R p k = (p : R) ^ a * (x : R) := by
  let R := ZMod (p ^ (a + b))
  have hs : (x : ZMod (p ^ b)) = rangeMoment (ZMod (p ^ b)) p k := by
    rw [← h, ZMod.natCast_mod, Nat.cast_sum]
    simp only [cast_modularPower, rangeMoment]
  have hd : (p : ℤ) ^ b ∣ rangeMoment ℤ p k - (x : ℤ) := by
    rw [← Nat.cast_pow]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change Int.castRingHom (ZMod (p ^ b)) _ = 0
    rw [map_sub, map_rangeMoment, map_natCast, hs, sub_self]
  obtain ⟨z, hz⟩ := hd
  have hh := congrArg (Int.castRingHom R) hz
  simp only [map_sub, map_rangeMoment, map_mul, map_pow, map_natCast] at hh
  have hp0 : (p : R) ^ (a + b) = 0 := by
    change (p : ZMod (p ^ (a + b))) ^ (a + b) = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  change (p : R) ^ a * rangeMoment R p k = (p : R) ^ a * (x : R)
  rw [pow_add] at hp0
  linear_combination (p : R) ^ a * hh + (z : R) * hp0

private def advancePowerRow (m : ℕ) (row : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  row.map fun (value, multiplier) => (value * multiplier % m, multiplier)

private def checkPowerRows (m : ℕ) (row : List (ℕ × ℕ)) : ℕ → Bool
  | 0 => true
  | count + 1 =>
    (row.map Prod.fst).sum % m != 0 && checkPowerRows m (advancePowerRow m row) count

private def castPowerRow (m : ℕ) (row : List (ℕ × ℕ)) : List (ZMod m × ZMod m) :=
  row.map fun (value, multiplier) => (value, multiplier)

private theorem cast_advancePowerRow (m : ℕ) (row : List (ℕ × ℕ)) :
    castPowerRow m (advancePowerRow m row) =
      (castPowerRow m row).map (fun (value, multiplier) => (value * multiplier, multiplier)) := by
  induction row with
  | nil => rfl
  | cons pair row ih =>
    obtain ⟨a, b⟩ := pair
    simp [advancePowerRow, castPowerRow, ZMod.natCast_mod]

private theorem cast_powerRow_sum (m : ℕ) (row : List (ℕ × ℕ)) :
    ((row.map Prod.fst).sum : ZMod m) = ((castPowerRow m row).map Prod.fst).sum := by
  induction row with
  | nil => simp [castPowerRow]
  | cons pair row ih => simp [castPowerRow, ih]

private theorem rangeMoment_eq_list_sum (m p k : ℕ) :
    rangeMoment (ZMod m) p k = ((List.range p).map (fun (i : ℕ) => (i : ZMod m) ^ k)).sum := by
  induction p with
  | zero => simp [rangeMoment]
  | succ p ih => simp [rangeMoment, sum_range_succ, List.range_succ, ← ih]

private theorem checkPowerRows_sound (m p e step count : ℕ) (row : List (ℕ × ℕ))
    (hrow : castPowerRow m row =
      (List.range p).map (fun (i : ℕ) => ((i : ZMod m) ^ e, (i : ZMod m) ^ step)))
    (hcheck : checkPowerRows m row count = true) :
    ∀ j < count, rangeMoment (ZMod m) p (e + j * step) ≠ 0 := by
  induction count generalizing row e with
  | zero => omega
  | succ count ih =>
    intro j hj
    rw [checkPowerRows, Bool.and_eq_true] at hcheck
    cases j with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero]
      intro hzero
      have hsum : ((row.map Prod.fst).sum : ZMod m) = 0 := by
        rw [cast_powerRow_sum, hrow, List.map_map]
        exact (rangeMoment_eq_list_sum m p e).symm ▸ hzero
      have hmod := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hsum)
      simp [hmod] at hcheck
    | succ j =>
      have hnext : castPowerRow m (advancePowerRow m row) =
          (List.range p).map (fun (i : ℕ) => ((i : ZMod m) ^ (e + step), (i : ZMod m) ^ step)) := by
        rw [cast_advancePowerRow, hrow, List.map_map]
        simp [Function.comp_def, pow_add]
      simpa only [Nat.succ_mul, ← Nat.add_assoc, Nat.add_right_comm] using
        ih (e + step) (advancePowerRow m row) hnext hcheck.2 j (by omega)

private def initialPowerRow (m p e step : ℕ) : List (ℕ × ℕ) :=
  (List.range p).map fun i => (modularPower m i e, modularPower m i step)

private theorem checkPrimeRows_sound (p count : ℕ) (hp : 3 ≤ p)
    (hcheck : checkPowerRows (p ^ 3) (initialPowerRow (p ^ 3) p (p - 3) (2 * p)) count = true) :
    ∀ j < count, ¬ (p : ℤ) ^ 3 ∣ rangeMoment ℤ p (p * (2 * j + 1) - 3) := by
  intro j hj hd
  have hv := checkPowerRows_sound (p ^ 3) p (p - 3) (2 * p) count _ (by
    simp [initialPowerRow, castPowerRow, List.map_map, Function.comp_def, cast_modularPower]) hcheck j hj
  have he : p * (2 * j + 1) - 3 = p - 3 + j * (2 * p) := by
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm p 2, Nat.mul_comm (2 * p) j]
    omega
  rw [he] at hd
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 3)).mpr
    (by simpa only [Nat.cast_pow] using hd)
  change Int.castRingHom (ZMod (p ^ 3)) (rangeMoment ℤ p _) = 0 at hz
  rw [map_rangeMoment] at hz
  exact hv hz

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
set_option exponentiation.threshold 9409 in
/-- The finite cube tests exclude every prime factor from 5 through 97. -/
theorem not_quartic_zero_of_small_prime_dvd (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hp97 : p ≤ 97) (hpn : p ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  apply not_quartic_zero_of_cube_certificate n p hn ho hp hpn
  have hcert : ∀ q : Fin 98, q.val.Prime → 5 ≤ q.val →
      ∀ j : Fin q.val, Odd j.val →
        ¬ (q.val : ℤ) ^ 3 ∣ rangeMoment ℤ q.val (q.val * j.val - 3) := by decide
  exact hcert ⟨p, by omega⟩ Fact.out hp

private def primeRowsCheck (p : ℕ) : Bool :=
  checkPowerRows (p ^ 3) (initialPowerRow (p ^ 3) p (p - 3) (2 * p)) (p / 2)

set_option maxRecDepth 8192 in
private theorem primeRowsCheck_98_113 :
    ∀ q : Fin 114, q.val.Prime → 98 ≤ q.val → primeRowsCheck q.val = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem primeRowsCheck_114_139 :
    ∀ q : Fin 140, q.val.Prime → 114 ≤ q.val → primeRowsCheck q.val = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem primeRowsCheck_140_157 :
    ∀ q : Fin 158, q.val.Prime → 140 ≤ q.val → primeRowsCheck q.val = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem primeRowsCheck_158_173 :
    ∀ q : Fin 174, q.val.Prime → 158 ≤ q.val → primeRowsCheck q.val = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem primeRowsCheck_174_191 :
    ∀ q : Fin 192, q.val.Prime → 174 ≤ q.val → primeRowsCheck q.val = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem primeRowsCheck_192_197 :
    ∀ q : Fin 198, q.val.Prime → 192 ≤ q.val → primeRowsCheck q.val = true := by
  decide +kernel

/-- The modular recurrence extends the prime-factor exclusions through 197. -/
theorem not_quartic_zero_of_prime_dvd_up_to_197 (n p : ℕ) [Fact p.Prime]
    (hn : 7 ≤ n) (ho : Odd n) (hp : 5 ≤ p) (hbound : p ≤ 197) (hpn : p ∣ n) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases h97 : p ≤ 97
  · exact not_quartic_zero_of_small_prime_dvd n p hn ho hp h97 hpn
  apply not_quartic_zero_of_cube_certificate n p hn ho hp hpn
  have hrows : primeRowsCheck p = true := by
    by_cases h : p ≤ 113
    · exact primeRowsCheck_98_113 ⟨p, by omega⟩ Fact.out (show 98 ≤ p by omega)
    by_cases h : p ≤ 139
    · exact primeRowsCheck_114_139 ⟨p, by omega⟩ Fact.out (show 114 ≤ p by omega)
    by_cases h : p ≤ 157
    · exact primeRowsCheck_140_157 ⟨p, by omega⟩ Fact.out (show 140 ≤ p by omega)
    by_cases h : p ≤ 173
    · exact primeRowsCheck_158_173 ⟨p, by omega⟩ Fact.out (show 158 ≤ p by omega)
    by_cases h : p ≤ 191
    · exact primeRowsCheck_174_191 ⟨p, by omega⟩ Fact.out (show 174 ≤ p by omega)
    exact primeRowsCheck_192_197 ⟨p, by omega⟩ Fact.out (show 192 ≤ p by omega)
  intro j hj
  obtain ⟨k, hk⟩ := hj
  have hjlt := j.isLt
  have hpodd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rw [Nat.odd_iff] at hpodd
  change j.val = 2 * k + 1 at hk
  rw [hk]
  exact checkPrimeRows_sound p (p / 2) (by omega) hrows k (by omega)

/-- Odd composite inputs below 199² fail the quartic divisibility test. -/
theorem not_quartic_zero_of_small_composite (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hcomp : ¬ n.Prime) (hbound : n < 199 ^ 2) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  intro hd
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hpn : p ∣ n := Nat.minFac_dvd n
  have h5 := ((prime_obstructions_of_quartic_zero n (by omega) ho hd).2 p hp hpn).1
  have hsq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
  have hlt : p < 199 := by
    by_contra! h
    exact (not_le_of_gt hbound) ((Nat.pow_le_pow_left h 2).trans hsq)
  have h197 : p ≤ 197 := by
    by_contra! h
    have hp198 : Nat.Prime 198 := (show p = 198 by omega) ▸ hp
    exact (by decide : (198 : ℕ) ≠ 2) (hp198.even_iff.mp ⟨99, by decide⟩)
  let : Fact p.Prime := ⟨hp⟩
  exact not_quartic_zero_of_prime_dvd_up_to_197 n p hn ho h5 h197 hpn hd

end OMA.A284760
