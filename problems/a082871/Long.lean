import Binomial

/-! A uniform obstruction for every coefficient on the larger factorial. -/

namespace FactorialSquares

lemma divisor_in_block {n k : ℕ} (hn : k * k ≤ n) (hk : 240 ≤ k) :
    ∃ p m : ℕ, Nat.Prime p ∧ 2*k < p ∧ n < m ∧ m ≤ n + k ∧ p ∣ m := by
  obtain ⟨p,hp,hk',hd⟩ := large_prime hn hk
  have hh : p ∣ (n+1).ascFactorial k := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose]
    exact dvd_mul_of_dvd_right hd _
  rw [Nat.ascFactorial_eq_prod_range, (Nat.prime_iff.mp hp).dvd_finsetProd_iff] at hh
  obtain ⟨i,hi,hh⟩ := hh
  have := Finset.mem_range.mp hi
  exact ⟨p,n+1+i,hp,hk',by omega,by omega,hh⟩

/-- The first multiple of p after x is even. When p² > x this fixes the parity of vₚ(x!). -/
lemma large_odd {x p m : ℕ} (hp : Nat.Prime p) (h1 : x < 2*m)
    (h2 : 2*m ≤ x+p) (h3 : x < p^2) (hd : p ∣ m) :
    Odd (x.factorial.factorization p) := by
  have h0 : 0 < x := by
    have hm : 0 < m := by omega
    have := Nat.le_of_dvd hm hd
    omega
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow h0.ne' h3)]
  simp only [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, pow_one]
  obtain ⟨q,hq⟩ := hd
  have hq0 : 0 < q := by
    by_contra! h
    rw [show q=0 by omega, mul_zero] at hq
    omega
  have h : (2*(q-1)+1+1)*p = 2*m := by
    rw [show 2*(q-1)+1+1 = 2*q by omega, hq]
    ring
  have hdiv : x/p = 2*(q-1)+1 := by
    apply Nat.div_eq_of_lt_le
    · rw [add_mul, one_mul] at h
      omega
    · omega
  exact ⟨q-1,hdiv⟩

/-- There is a prime at which x! has odd valuation, dividing the quotient y!/x!. -/
theorem obstruction (x y : ℕ) (hx : 115200 ≤ x)
    (h : x + 2 * (x/2).sqrt ≤ y) :
    ∃ p, Nat.Prime p ∧ Odd (x.factorial.factorization p) ∧
      p ∣ (x+1).ascFactorial (y-x) := by
  let n := x/2
  let k := n.sqrt
  have hn : k*k ≤ n := Nat.sqrt_le n
  have hk : 240 ≤ k := Nat.le_sqrt.mpr (by unfold n; omega)
  obtain ⟨p,m,hp,hl,hm,hu,hd⟩ := divisor_in_block hn hk
  have hv : n < (k+1)*(k+1) := Nat.lt_succ_sqrt _
  have hx' : x ≤ 2*n+1 := by unfold n; omega
  have hx'' : 2*n ≤ x := by unfold n; omega
  have hs : x < p^2 := by
    have := Nat.mul_self_le_mul_self (show 2*k+1 ≤ p by omega)
    nlinarith only [this, hv, hx', show 240*240 ≤ k*k from Nat.mul_self_le_mul_self hk]
  change x + 2*k ≤ y at h
  refine ⟨p, hp, large_odd hp (m := m) (by omega) (by omega) hs hd, ?_⟩
  apply dvd_trans (show p ∣ 2*m from dvd_mul_of_dvd_right hd _)
  rw [Nat.ascFactorial_eq_prod_range]
  have hmem : 2*m-x-1 ∈ Finset.range (y-x) := Finset.mem_range.mpr (by omega)
  have := Finset.dvd_prod_of_mem (fun i => x+1+i) hmem
  rwa [show x+1+(2*m-x-1) = 2*m by omega] at this

lemma must_divide {x Q p : ℕ} (odd : Odd (x.factorial.factorization p))
    (sq : IsSquare (x.factorial * (1+Q))) : p ∣ 1+Q := by
  by_contra h
  obtain ⟨z,hz⟩ := sq
  have hz0 : z ≠ 0 := by
    intro hz0
    rw [hz0, mul_zero] at hz
    exact (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (by omega)) hz
  have hh := congrArg (fun t : ℕ => t.factorization p) hz
  simp only [Nat.factorization_mul (Nat.factorial_ne_zero _) (by omega : 1+Q ≠ 0),
    Nat.factorization_mul hz0 hz0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h] at hh
  exact (by rw [Nat.odd_iff] at odd; omega : False)

/-- Uniform in the natural multiplier a, including zero. -/
theorem long_gap (x y a : ℕ) (hx : 115200 ≤ x) (h : x + 2 * (x/2).sqrt ≤ y) :
    ¬ IsSquare (x.factorial + a*y.factorial) := by
  obtain ⟨p,hp,ho,hd⟩ := obstruction x y hx h
  intro sq
  have fac : x.factorial * (x+1).ascFactorial (y-x) = y.factorial := by
    rw [Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le (by omega : x ≤ y)]
  have he : x.factorial * (1+a*(x+1).ascFactorial (y-x)) =
      x.factorial + a*y.factorial := by rw [← fac]; ring
  rw [← he] at sq
  exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_right hd a)).mp
    (must_divide ho sq))

end FactorialSquares
