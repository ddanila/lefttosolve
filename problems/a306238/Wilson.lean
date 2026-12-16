import Mathlib
namespace QuotientSieve
open Nat
variable {p : ℕ} [Fact p.Prime]

lemma reflected (n j : ℕ) (h : n+j+1=p) :
    (n.factorial : ZMod p) * j.factorial = (-1 : ZMod p)^(j+1) := by
  induction j generalizing n with
  | zero =>
    have e : n = p-1 := by omega
    rw [e, ZMod.wilsons_lemma]
    simp
  | succ j ih =>
    have e : (n : ZMod p)+1 = -((j : ZMod p)+1) := by
      apply eq_neg_of_add_eq_zero_left
      have hh := congrArg (fun x : ℕ => (x : ZMod p)) h
      push_cast at hh
      rw [ZMod.natCast_self] at hh
      linear_combination hh
    have v := ih (n+1) (by omega)
    rw [factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, e] at v
    rw [factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ _ (j+1), ← v]
    ring

/-- A short factorial certificate forces the least odd quotient into the near range. -/
theorem near {n j r k : ℕ} (hn : 2 ≤ n) (h : n+j+1=p) (hp : p ≤ 2*n)
    (hr : r < p) (ho : Odd r)
    (hc : (r : ZMod p) * j.factorial = (-1 : ZMod p)^(j+1))
    (least : ∀ t : ℕ, 1 ≤ t → Odd (n.factorial / t) → k ≤ t) : k ≤ 2*n := by
  have prime : p.Prime := Fact.out
  have nz : (j.factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, prime.dvd_factorial]
    omega
  have same := mul_right_cancel₀ nz ((reflected n j h).trans hc.symm)
  have rem := congrArg ZMod.val same
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr] at rem
  have even : n.factorial % 2 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.prime_two.dvd_factorial.mpr hn)
  have e := congrArg (fun x : ℕ => x%2) (Nat.mod_add_div n.factorial p)
  change (n.factorial % p + p * (n.factorial / p)) % 2 = n.factorial % 2 at e
  rw [rem, even, Nat.add_mod, Nat.mul_mod, Nat.odd_iff.mp ho,
      Nat.odd_iff.mp (prime.odd_of_ne_two (by omega)), one_mul] at e
  exact (least p prime.pos (Nat.odd_iff.mpr (by omega))).trans hp

#print axioms near
end QuotientSieve
