import Products

/-!
For any positive n < p, expanding the shifted product modulo p² gives

  ∏ (j²+p) ≡ (n!)² (1 + p r) (mod p²)

where r represents the reciprocal-square sum through n. This lets two
certified scalar products replace all the divisions in a large test.
-/
namespace Intervals

open Finset

noncomputable def total (p n : ℕ) : ZMod p :=
  ∑ j ∈ range (n+1), ((j : ZMod p)⁻¹)^2

private theorem next (e c n : ℕ) :
    segment e c 0 (n+1) = segment e c 0 n * ((n+1)^e+c) := by
  rw [split, single, zero_add, atom]

private theorem insert_term {p j w r : ℕ} (hw : j^2*w ≡ 1 [MOD p]) :
    (1+p*r)*(j^2+p) ≡ j^2*(1+p*(r+w)) [MOD p^2] := by
  have a : p*(j^2*w) ≡ p*1 [MOD p^2] := by
    rw [sq]
    exact hw.mul_left' p
  have b : p^2*r ≡ 0 [MOD p^2] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  rw [show (1+p*r)*(j^2+p) = j^2*(1+p*r) + p*1 + p^2*r by ring,
      show j^2*(1+p*(r+w)) = j^2*(1+p*r) + p*(j^2*w) by ring]
  simpa only [add_zero] using ((a.symm.add_left (j^2*(1+p*r))).add b)

theorem shifted {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : n < p) :
    ∃ r : ℕ, total p n = (r : ZMod p) ∧
      segment 2 p 0 n ≡ segment 2 0 0 n * (1+p*r) [MOD p^2] := by
  let : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero => exact ⟨0, by simp [total], by simp [segment, Nat.ModEq]⟩
  | succ n ih =>
    obtain ⟨r, hr, h⟩ := ih (by omega)
    let j := n+1
    let w := (((j : ZMod p)⁻¹)^2).val
    have hw : (w : ZMod p) = ((j : ZMod p)⁻¹)^2 := ZMod.natCast_zmod_val _
    have inv : j^2*w ≡ 1 [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, hw, Nat.cast_pow, ← mul_pow]
      rw [ZMod.coe_mul_inv_eq_one j (Nat.coprime_of_lt_prime (Nat.succ_ne_zero n) hn hp).symm]
      simp
    refine ⟨r+w, ?_, ?_⟩
    · rw [Nat.cast_add, hw, ← hr]
      exact sum_range_succ _ _
    · rw [next, next 2 0, add_zero, mul_assoc]
      have a := h.mul_right (j^2+p)
      rw [mul_assoc (segment 2 0 0 n)] at a
      exact a.trans ((insert_term (r := r) inv).mul_left _)

theorem reciprocal {p n a b t : ℕ} (hp : p.Prime) (hn : n < p)
    (x : Batch (p^2) 2 0 0 n 1 a) (y : Batch (p^2) 2 p 0 n 1 b)
    (h : b ≡ a*(1+p*t) [MOD p^2]) : total p n = (t : ZMod p) := by
  obtain ⟨r, hr, hx⟩ := shifted hp hn
  have ht := hx.symm.trans (y.exact.trans (h.trans (x.exact.symm.mul_right _)))
  have eq : segment 2 0 0 n = n.factorial^2 := by
    simp only [segment, atom, zero_add, add_zero, Nat.factorial_eq_prod_range_add_one, prod_pow]
  rw [eq] at ht
  have cop := ((hp.coprime_factorial_of_lt hn).pow_left 2).pow_right 2
  have t1 := Nat.ModEq.add_left_cancel' 1 (Nat.ModEq.cancel_left_of_coprime cop.gcd_eq_one ht)
  rw [sq] at t1
  rw [hr, ZMod.natCast_eq_natCast_iff]
  exact Nat.ModEq.mul_left_cancel' hp.ne_zero t1

#print axioms Intervals.shifted
#print axioms Intervals.reciprocal

end Intervals
