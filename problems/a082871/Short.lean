import Long

namespace FactorialSquares

/-- 4(x+1) is small compared with a dyadic scale far below √x. -/
lemma dyadic (k : ℕ) (hk : 240 ≤ k) :
    4*(k+1)^2 ≤ 2^(k/4) := by
  have large (l : ℕ) (hl : 60 ≤ l) : 64*(l+1)^2 ≤ 2^l := by
    induction l, hl using Nat.le_induction with
    | base => decide
    | succ l hl ih =>
      rw [pow_succ 2 l]
      nlinarith [Nat.mul_self_le_mul_self hl]
  refine le_trans ?_ (large (k/4) (by omega))
  have h := Nat.pow_le_pow_left (show k+1 ≤ 4*(k/4+1) by omega) 2
  nlinarith only [h]

/-- At a short distance, even an exponential coefficient cannot compensate
    for the product of the primes between x/2 and x. -/
lemma short_bound (x y a : ℕ) (hx : 115200 ≤ x)
    (hy : x ≤ y) (hs : y < x + 2 * (x/2).sqrt)
    (ha : a ≤ 2^(x/4)) :
    1+a*(x+1).ascFactorial (y-x) < 2^(x/2) := by
  let n := x/2
  let k := n.sqrt
  let e := k/4
  have hn : k*k ≤ n := Nat.sqrt_le n
  have hk : 240 ≤ k := Nat.le_sqrt.mpr (by unfold n; omega)
  have he : 60 ≤ e := by unfold e; omega
  have he' : 4*e ≤ k := by unfold e; omega
  change y < x + 2*k at hs
  have hx' : x ≤ 2*n+1 := by unfold n; omega
  have hv : n < (k+1)*(k+1) := Nat.lt_succ_sqrt _
  have small : y ≤ 2^e := by
    refine le_trans ?_ (dyadic k hk)
    nlinarith
  have span : x/4 + e*(y-x) + 2 ≤ x/2 := by
    have d := Nat.mul_le_mul_left e (show y-x+1 ≤ 2*k by omega)
    have b := Nat.mul_le_mul_right k he'
    have r : x/4 = n/2 := by unfold n; omega
    change x/4 + e*(y-x) + 2 ≤ n
    nlinarith [show 2*(n/2) ≤ n by omega]
  have low : (x+1).ascFactorial (y-x) ≤ 2^(e*(y-x)) := by
    refine le_trans (Nat.ascFactorial_le_pow_add x (y-x)) ?_
    rw [Nat.add_sub_of_le hy, pow_mul]
    exact Nat.pow_le_pow_left small _
  have pp := Nat.mul_le_mul ha low
  rw [← pow_add] at pp
  have ub := Nat.pow_le_pow_right (by decide : 0 < 2) span
  rw [pow_add _ _ 2] at ub
  have : 0 < 2^(x/4+e*(y-x)) := by positivity
  omega

end FactorialSquares
