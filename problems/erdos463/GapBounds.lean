import Mathlib

namespace Erdos463

/-- A witness at distance h ahead of n requires n at least h²+h+1. -/
theorem gap_bound {n m h : ℕ} (hm : 0 < m) (hc : ¬ m.Prime)
    (he : m = n+h) (hgap : m < n+m.minFac) : h^2+h+1 ≤ n := by
  have hp : h+1 ≤ m.minFac := by omega
  have hs := (Nat.pow_le_pow_left hp 2).trans (Nat.minFac_sq_le_self hm hc)
  nlinarith

/-- At the lower endpoint of the allowed range for n, the witness is a prime square. -/
theorem equality_case {n m h : ℕ} (hh : 0 < h) (hc : ¬ m.Prime)
    (he : m = n+h) (hgap : m < n+m.minFac) (hexact : n = h^2+h+1) :
    m = (h+1)^2 ∧ (h+1).Prime := by
  have hm : m = (h+1)^2 := by nlinarith
  have hp : h+1 ≤ m.minFac := by omega
  have hsq := Nat.minFac_sq_le_self (show 0 < m by omega) hc
  have hple : m.minFac ≤ h+1 := by
    by_contra! hlt
    have H := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    omega
  have hmin := Nat.minFac_prime (show m ≠ 1 by nlinarith)
  rw [show m.minFac = h+1 by omega] at hmin
  exact ⟨hm, hmin⟩

/-- Each prime square achieves equality in the gap bound. -/
theorem prime_square_witness {p : ℕ} (hp : p.Prime) :
    let h := p-1
    let n := h^2+h+1
    ¬ (p^2).Prime ∧ p^2 = n+h ∧ p^2 < n+(p^2).minFac := by
  have hpp := hp.two_le
  have hmin : (p^2).minFac = p := by
    rw [Nat.pow_minFac (by decide : 2 ≠ 0), hp.minFac_eq]
  have hsub : p-1+1 = p := by omega
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have H := h.minFac_eq
    rw [hmin] at H
    nlinarith [mul_nonneg (show 0 ≤ p-2 by omega) (show 0 ≤ p by omega)]
  · nlinarith
  · rw [hmin]
    nlinarith

/-- If the quotient by the least prime factor is composite, the gap
obeys the stronger bound from a cube. -/
theorem cube_gap_bound {n m h : ℕ} (hm : 1 < m) (hc : ¬ m.Prime)
    (he : m = n+h) (hgap : m < n+m.minFac)
    (hq : ¬ (m/m.minFac).Prime) :
    (h+1)^3 ≤ n+h := by
  let p := m.minFac
  let q := m/p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have heq : q*p = m := Nat.div_mul_cancel (Nat.minFac_dvd m)
  have hpq : p ≤ q := Nat.minFac_le_div (by omega) hc
  have hqge : 2 ≤ q := hp.two_le.trans hpq
  have hqpos : 0 < q := by omega
  have hf : q.minFac ∣ m :=
    (Nat.minFac_dvd q).trans ⟨p, heq.symm⟩
  have hfp : p ≤ q.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (show q ≠ 1 by omega)).two_le hf
  have hp2 := (Nat.pow_le_pow_left hfp 2).trans (Nat.minFac_sq_le_self hqpos hq)
  have hmul := Nat.mul_le_mul_right p hp2
  rw [heq, he] at hmul
  have hh : h+1 ≤ p := by dsimp [p]; omega
  apply (Nat.pow_le_pow_left hh 3).trans
  simpa only [pow_succ] using hmul

#print axioms gap_bound
#print axioms equality_case
#print axioms prime_square_witness
#print axioms cube_gap_bound

end Erdos463
