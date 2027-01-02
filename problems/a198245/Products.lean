import Intervals
import Mathlib

/-! A Batch certifies a product, including its initial multiplier.
The formulas below recover binomial tests and reciprocal sums from these products. -/
namespace Intervals

open Finset

def segment (e c i n : ℕ) := ∏ j ∈ range n, atom e c (i+j)

theorem split (e c i n k : ℕ) :
    segment e c i (n + k) = segment e c i n * segment e c (i+n) k := by
  simp only [segment, prod_range_add, add_assoc]

theorem single (e c i : ℕ) : segment e c i 1 = atom e c i := by
  simp [segment]

theorem chunk (e c i : ℕ) : segment e c i 16 = sixteen e c i := by
  have two' (j : ℕ) : segment e c j 2 = two e c j := by
    rw [show 2 = 1+1 from rfl, split, single, single, two]
  have four' (j : ℕ) : segment e c j 4 = four e c j := by
    rw [show 4 = 2+2 from rfl, split, two', two', four]
  have eight' (j : ℕ) : segment e c j 8 = eight e c j := by
    rw [show 8 = 4+4 from rfl, split, four', four', eight]
  rw [show 16 = 8+8 from rfl, split, eight', eight', sixteen]

theorem run_ok (m e c : ℕ) (f : ℕ → ℕ → ℕ → ℕ) (d : ℕ)
    (hf : ∀ i, segment e c i d = f e c i) (n i x : ℕ) :
    x * segment e c i (n*d) ≡ run m e c f d n i x [MOD m] := by
  induction n generalizing i x with
  | zero => simp [run, segment, Nat.ModEq]
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm (n*d), split, hf, ← mul_assoc, run]
    have a : x * f e c i ≡ x * f e c i % m [MOD m] := by
      exact (Nat.mod_modEq _ _).symm
    exact (a.mul_right _).trans (ih _ _)

theorem Batch.correct {m e c i n x y : ℕ} (a : Batch m e c i n x y) :
    x * segment e c i n ≡ y [MOD m] := by
  induction a with
  | @small i n x y h =>
    rw [← h]
    simpa only [mul_one] using run_ok m e c atom 1 (single e c) n i x
  | @large i n x y h =>
    rw [← h]
    exact run_ok m e c sixteen 16 (chunk e c) n i x
  | chain _ _ ih ih' =>
    rw [split, ← mul_assoc]
    exact (ih.mul_right _).trans ih'

theorem Batch.exact {m e c n y : ℕ} (a : Batch m e c 0 n 1 y) :
    segment e c 0 n ≡ y [MOD m] := by simpa only [one_mul] using a.correct

/-- Cancel the unit factorial in a binomial coefficient. No division in the kernel test. -/
theorem binomial {p a b k t : ℕ} (hp : p.Prime)
    (x : Batch (p^k) 1 0 0 (p-1) 1 a) (y : Batch (p^k) 1 p 0 (p-1) 1 b)
    (h : b ≡ a*t [MOD p^k]) : (2*p-1).choose (p-1) ≡ t [MOD p^k] := by
  have e (r : ℕ) : segment 1 r 0 (p-1) = (p-1).factorial * (r+(p-1)).choose (p-1) := by
    rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
    apply prod_congr rfl
    intro i _
    simp only [atom, zero_add, pow_one]
    omega
  have u := x.exact
  have v := y.exact
  rw [e, zero_add, Nat.choose_self, mul_one] at u
  rw [e, show p+(p-1) = 2*p-1 by have := hp.pos; omega] at v
  apply Nat.ModEq.cancel_left_of_coprime
    ((hp.coprime_factorial_of_lt (Nat.sub_lt hp.pos Nat.one_pos)).pow_left k).gcd_eq_one
  exact v.trans (h.trans (u.symm.mul_right _))

#print axioms Intervals.Batch.correct
#print axioms Intervals.binomial

end Intervals
