import Mathlib.Data.Nat.Factors
import Mathlib.NumberTheory.LucasPrimality

namespace SemiprimePrimeCertificate

/-- Modular exponentiation by repeated squaring, keeping intermediate values small. -/
def powMod (base modulus exponent : ℕ) : ℕ :=
  if h : exponent = 0 then 1 % modulus
  else
    let half := powMod base modulus (exponent / 2)
    if exponent % 2 = 0 then half * half % modulus
    else ((half * half % modulus) * (base % modulus)) % modulus
termination_by exponent
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem powMod_eq (base modulus exponent : ℕ) :
    powMod base modulus exponent = base ^ exponent % modulus := by
  rw [powMod]
  split <;> rename_i zero
  · simp [zero]
  · have half := powMod_eq base modulus (exponent / 2)
    have square : powMod base modulus (exponent / 2) *
        powMod base modulus (exponent / 2) % modulus =
        base ^ (exponent / 2 + exponent / 2) % modulus := by
      rw [half, ← Nat.mul_mod, ← pow_add]
    by_cases parity : exponent % 2 = 0
    · have h : exponent / 2 + exponent / 2 = exponent := by omega
      rw [if_pos parity, square, h]
    · have h : exponent / 2 + exponent / 2 + 1 = exponent := by omega
      rw [if_neg parity, square, Nat.mul_mod_mod, Nat.mod_mul_mod, ← pow_succ, h]
termination_by exponent
decreasing_by apply Nat.div_lt_self <;> omega

/-- Lucas primality with a supplied complete factorization of `n - 1`. -/
theorem prime_of_certificate {n base : ℕ} (size : 1 < n) (factors : List ℕ)
    (product : factors.prod = n - 1) (primes : ∀ p ∈ factors, Nat.Prime p)
    (full : powMod base n (n - 1) = 1)
    (proper : factors.all (fun p => decide (powMod base n ((n - 1) / p) ≠ 1)) = true) :
    n.Prime := by
  let : NeZero n := ⟨by omega⟩
  let : Fact (1 < n) := ⟨size⟩
  apply lucas_primality n (base : ZMod n)
  · apply ZMod.val_injective n
    rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one, ← powMod_eq]
    exact full
  · intro p prime divides eq
    have mem : p ∈ factors := by
      have perm := Nat.primeFactorsList_unique product primes
      exact perm.mem_iff.mpr ((Nat.mem_primeFactorsList_iff_dvd (by omega) prime).mpr divides)
    apply of_decide_eq_true (List.all_eq_true.mp proper p mem)
    have value := congrArg ZMod.val eq
    rwa [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one, ← powMod_eq] at value

end SemiprimePrimeCertificate
