import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace Radical
open Finset

def mass (p q x : ℕ) :=
  ∑ j ∈ range (Nat.log q x + 1),
    q^j * ∑ i ∈ range (Nat.log p (x / q^j) + 1), p^i

/-- Only the last row contributes after geometric summation modulo
`p^(a+t+1)`. The normalized threshold is `p^a*q^b`. -/
theorem lift {p q a b t : ℕ} (hp : 1 < p) (hq : 1 < q)
    (h : p^a < q) (ht : p^t ≤ q) :
    mass p q (p^a*q^b) * (p-1) + (∑ j ∈ range (b+1), q^j) ≡
      q^b * p^(a+1) [MOD p^(a+t+1)] := by
  have pq : 0 < q := by omega
  have pp : 0 < p := by omega
  have top : Nat.log q (p^a*q^b) = b := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · exact Nat.le_mul_of_pos_left _ (pow_pos pp _)
    · rw [pow_succ', Nat.mul_lt_mul_right (pow_pos pq _)]
      exact h
  unfold mass
  rw [top, sum_mul, ← sum_add_distrib]
  let r := fun j => Nat.log p (p^a*q^b / q^j) + 1
  have rows : (∑ j ∈ range (b+1),
      (q^j * (∑ i ∈ range (r j), p^i) * (p-1) + q^j)) =
      ∑ j ∈ range (b+1), q^j * p^(r j) := by
    apply sum_congr rfl
    intro j _
    have g := geom_sum_mul_add (p-1) (r j)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at g
    rw [mul_assoc, ← g, mul_add, mul_one]
  rw [rows, sum_range_succ]
  have last : r b = a + 1 := by
    unfold r
    rw [Nat.mul_div_cancel _ (pow_pos pq _), Nat.log_pow hp]
  rw [last]
  have hd : p^(a+t+1) ∣ ∑ j ∈ range b, q^j * p^(r j) := by
    apply Finset.dvd_sum
    intro j hj
    apply dvd_mul_of_dvd_right
    apply pow_dvd_pow
    apply Nat.succ_le_succ
    apply Nat.le_log_of_pow_le hp
    apply (Nat.le_div_iff_mul_le (pow_pos pq _)).mpr
    rw [pow_add, mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ ht).trans (by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right pq (mem_range.mp hj)))
  simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add
    (Nat.ModEq.refl (q^b*p^(a+1)))

/-- For an odd number of rows and odd q the binary mass cannot be
a product of powers of 2 and q above this explicit cutoff. -/
theorem binary_cutoff {a b q u v : ℕ} (ha : 0 < a) (hq : 1 < q)
    (oddq : q % 2 = 1) (oddb : (b+1) % 2 = 1)
    (eq : mass 2 q (2^a*q^b) = q^v * 2^u) :
    q ≤ (b+1)*2^(a+1) := by
  by_contra! h
  have pq : 0 < q := by omega
  have hsmall : 2^a < q := lt_of_le_of_lt
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ a)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos b))) h
  have hm := lift (a := a) (b := b) (t := 0) (by decide : 1 < 2) hq hsmall (by simp; omega)
  rw [eq] at hm
  have hg (n : ℕ) : (∑ j ∈ range n, q^j) ≡ n [MOD 2] := by
    induction n with
    | zero => simp [Nat.ModEq]
    | succ n ih =>
      rw [sum_range_succ]
      have hq1 : q ≡ 1 [MOD 2] := oddq
      simpa using ih.add (hq1.pow n)
  have he : u = 0 := by
    by_contra hu
    have hu' : 2 ∣ q^v * 2^u * (2-1) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ hu) _) _
    have hz : 2 ∣ q^b * 2^(a+1) := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    have hh := Nat.ModEq.of_dvd (dvd_pow_self 2 (by omega : a+0+1 ≠ 0)) hm
    have bad := ((Nat.modEq_zero_iff_dvd.mpr hu').add (hg (b+1))).symm.trans
      (hh.trans (Nat.modEq_zero_iff_dvd.mpr hz))
    rw [zero_add] at bad
    exact absurd (Nat.modEq_zero_iff_dvd.mp bad) (by omega)
  rw [he, pow_zero, mul_one] at eq
  have top : Nat.log q (2^a*q^b) = b := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · exact Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < (2:ℕ)) _)
    · rw [pow_succ', Nat.mul_lt_mul_right (pow_pos pq _)]
      exact hsmall
  unfold mass at eq
  rw [top] at eq
  have lower : q^b < q^v := by
    rw [← eq, sum_range_succ, Nat.mul_div_cancel _ (pow_pos pq _), Nat.log_pow (by decide : 1 < 2)]
    have lo : 1 < ∑ i ∈ range (a+1), 2^i := by
      rw [sum_range_succ]
      exact lt_of_lt_of_le (one_lt_pow₀ (by decide : (1:ℕ) < 2) ha.ne') (Nat.le_add_left _ _)
    exact lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_left lo (pow_pos pq b))
      (Nat.le_add_left _ _)
  have hi : q^v ≤ (b+1)*(2^(a+1)*q^b) := by
    have hc : (b+1)*(2^(a+1)*q^b) = ∑ _j ∈ range (b+1), 2^(a+1)*q^b := by simp
    rw [← eq, hc]
    apply sum_le_sum
    intro j hj
    let x := 2^a*q^b / q^j
    have g := geom_sum_mul_add (1:ℕ) (Nat.log 2 x+1)
    simp only [one_add_one_eq_two, mul_one, pow_succ] at g
    have hl : (∑ i ∈ range (Nat.log 2 x+1), 2^i) ≤ x*2 := by
      have hx : 0 < x := Nat.div_pos
        ((Nat.pow_le_pow_right pq (Nat.le_of_lt_succ (mem_range.mp hj))).trans
          (Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < (2:ℕ)) _))) (pow_pos pq _)
      have := Nat.pow_log_le_self 2 hx.ne'
      omega
    change q^j * (∑ i ∈ range (Nat.log 2 x+1), 2^i) ≤ _
    apply le_trans (Nat.mul_le_mul_left _ hl)
    rw [← mul_assoc, pow_succ, Nat.mul_right_comm (2^a)]
    exact Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
  have hv : b < v := by
    by_contra! hn
    exact lower.not_ge (Nat.pow_le_pow_right pq hn)
  have hbad := (Nat.pow_le_pow_right pq hv).trans hi
  rw [pow_succ', ← mul_assoc] at hbad
  exact h.not_ge ((le_of_mul_le_mul_right · (pow_pos pq b)) hbad)

#print axioms lift
#print axioms binary_cutoff
end Radical
