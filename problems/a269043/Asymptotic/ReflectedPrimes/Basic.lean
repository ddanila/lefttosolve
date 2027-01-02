module

public import TauCeti.NumberTheory.Chebyshev.DeLaValleePoussin
public import TauCeti.NumberTheory.NthPrime
public import TauCeti.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter Asymptotics Finset
open Real (log exp sqrt)
open scoped Topology
noncomputable section
namespace Reflected

/-- The j-th prime, for j positive. -/
def prime (j : ℕ) := Nat.nth Nat.Prime (j - 1)

def p (j : ℕ) : ℝ := prime j

def theta (j : ℕ) := Chebyshev.theta (p j)

def reflected (n k : ℕ) := prime (n + k) + prime (n - k)

/-- Sums represented by at least r distinct positive offsets below n. -/
def repeatedValues (n r : ℕ) : Finset ℕ :=
  ((Ico 1 n).image (reflected n)).filter fun v =>
     r ≤ ((Ico 1 n).filter (fun k => reflected n k = v)).card

theorem p_mono : Monotone p := by
  intro i j h
  have hn := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
    (Nat.sub_le_sub_right h 1)
  exact Nat.cast_le.mpr hn

theorem p_pos (j : ℕ) : 0 < p j :=
  Nat.cast_pos.mpr (Nat.prime_nth_prime _).pos

theorem theta_sum {j : ℕ} (hj : 0 < j) :
    theta j = ∑ i ∈ range j, log (p (i+1)) := by
  rw [theta, p, prime, Chebyshev.theta_eq_sum_primesLE_log,
    Nat.sum_primesLE_eq_sum_range_nth, Nat.primeCounting_nth_prime, Nat.sub_add_cancel hj]
  simp [p, prime]

theorem theta_inc {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    theta b - theta a = ∑ i ∈ Ico a b, log (p (i+1)) := by
  rw [theta_sum (ha.trans_le hab), theta_sum ha,
    ← sum_range_add_sum_Ico _ hab, add_sub_cancel_left]

/-- A common window for ranks near n. The small error is imposed on
Chebyshev's theta at the ranks, leaving the second order term of p implicit. -/
structure Window (n L R : ℕ) : Prop where
  size : 4096 ≤ R
  width : R ≤ L
  low : L * R ≤ n
  high : n ≤ 2 * L * R
  logs : 1 ≤ log n
  bounds : ∀ i : ℕ, n ≤ 2*i → i ≤ 2*n →
    (n:ℝ) * log n ≤ 8 * p i ∧ p i ≤ 8 * (n:ℝ) * log n ∧
    log n ≤ 2 * log (p i) ∧ log (p i) ≤ 2 * log n ∧
    |theta i - p i| * R^2 ≤ L

#print axioms Reflected.theta_inc

end Reflected
