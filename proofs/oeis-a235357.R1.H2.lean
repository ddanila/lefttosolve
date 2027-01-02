import OMAReductions.R_oeis_a235357_R1

-- Step oeis-a235357.R1.H2: hypothesis H2 of reduction oeis-a235357.R1
-- Credit: @ddanila
-- H2 := ∀ n k m : ℕ, 0 < k → k < n →     8 * m = 8 * Nat.totient k + Nat.totient (n - k) →     n ≤ 2 * (8 * m - 7) ^ 2

-- The reduction cites DSM.totient_sq_ge for the general square bound.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/914b25ff6c19f1eda37b22945f10191e4c634574/proofs/Erdos999.erdos_999.R1.H1.lean#L2217-L2257 (via LTS Wiki)
-- We give an integer product argument and sharpen it for a totient divisible by eight.

namespace Weighted235357

open Finset

private theorem product (s : Finset ℕ) (pr : ∀ p ∈ s, Nat.Prime p) :
    (∏ p ∈ s, p) ≤ 2 * (∏ p ∈ s, (p-1))^2 := by
  have cmp : (∏ p ∈ s, p) ≤ ∏ p ∈ s, (if p = 2 then 2 else 1) * (p-1)^2 := by
    refine prod_le_prod' fun p h => ?_
    have := (pr p h).two_le
    split_ifs with h2
    · subst p; decide
    · have h3 : 3 ≤ p := by omega
      nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega)]
  rw [prod_mul_distrib, prod_ite_eq', prod_pow] at cmp
  split_ifs at cmp <;> omega

private theorem lift_square {x a b : ℕ} (hx : 0 < x)
    (h : a * (∏ p ∈ x.primeFactors, p) ≤ b * (∏ p ∈ x.primeFactors, (p-1))^2) :
    a*x ≤ b*x.totient^2 := by
  let d := x / ∏ p ∈ x.primeFactors, p
  have e : d * (∏ p ∈ x.primeFactors, p) = x := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd _)
  have dp : 0 < d := Nat.pos_of_mul_pos_right (e.symm ▸ hx)
  rw [Nat.totient_eq_div_primeFactors_mul]
  calc
    _ = d * (a * ∏ p ∈ x.primeFactors, p) := by rw [mul_left_comm,e]
    _ ≤ d^2 * (b * (∏ p ∈ x.primeFactors, (p-1))^2) :=
      Nat.mul_le_mul (by nlinarith) h
    _ = b * (d * ∏ p ∈ x.primeFactors, (p-1))^2 := by ring

/-- If a prime ≥ 7 occurs, the improved square bound is strict. -/
private theorem large {x p : ℕ} (hx : 0 < x) (hp : p ∈ x.primeFactors) (big : 7 ≤ p) :
    64*x ≤ 25*x.totient^2 := by
  apply lift_square hx
  let s := x.primeFactors.erase p
  have h := product s fun q hq => Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2
  have cmp : 64*p*2 ≤ 25*(p-1)^2 := by
    have e : p-1+1 = p := by omega
    nlinarith [show 6 ≤ p-1 by omega]
  rw [← mul_prod_erase x.primeFactors (fun q => q) hp,
    ← mul_prod_erase x.primeFactors (fun q => q-1) hp]
  calc
    _ ≤ 64 * (p * (2 * (∏ q ∈ s, (q-1))^2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
    _ = (64*p*2)*(∏ q ∈ s, (q-1))^2 := by ring
    _ ≤ (25*(p-1)^2)*(∏ q ∈ s, (q-1))^2 := Nat.mul_le_mul_right _ cmp
    _ = 25 * ((p-1) * (∏ q ∈ s, (q-1)))^2 := by ring

private theorem small {x : ℕ} (h : ∀ p ∈ x.primeFactors, p < 7) :
    8*x ≤ 30*x.totient := by
  have all : ∀ S ∈ ({2,3,5} : Finset ℕ).powerset,
      8*(∏ p ∈ S, p) ≤ 30*(∏ p ∈ S, (p-1)) := by decide
  have sub : x.primeFactors ⊆ ({2,3,5} : Finset ℕ) := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have := h p hp
    interval_cases p <;> first | decide | exact absurd hp' (by decide)
  have le := all _ (mem_powerset.mpr sub)
  let d := x / ∏ p ∈ x.primeFactors, p
  have e : d * (∏ p ∈ x.primeFactors, p) = x := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd _)
  rw [Nat.totient_eq_div_primeFactors_mul]
  calc
    _ = d * (8 * ∏ p ∈ x.primeFactors, p) := by rw [mul_left_comm,e]
    _ ≤ d * (30 * ∏ p ∈ x.primeFactors, (p-1)) := Nat.mul_le_mul_left d le
    _ = 30 * (d * ∏ p ∈ x.primeFactors, (p-1)) := by ring

theorem eight {x r : ℕ} (hx : 0 < x) (e : x.totient = 8*r) :
    x ≤ 30*r^2 ∧ (x = 30*r^2 → r = 1) := by
  have rp := Nat.totient_pos.mpr hx
  rw [e] at rp
  have rr : 1 ≤ r := by omega
  by_cases h : ∀ p ∈ x.primeFactors, p < 7
  · have l := small h
    rw [e] at l
    constructor
    · nlinarith
    · intro he
      by_contra hn
      nlinarith [show 2 ≤ r by omega]
  · push Not at h
    obtain ⟨p,hp,big⟩ := h
    have l := large hx hp big
    rw [e] at l
    have c : x < 30*r^2 := by nlinarith
    exact ⟨c.le, fun eq => (c.ne eq).elim⟩

/-- Sharp at n=32, k=m=2. This applies before imposing any primality
conditions on the center or on the strict partition count. -/
theorem sharp {n k m : ℕ} (a : 0 < k) (b : k < n)
    (eq : 8*m = 8*k.totient + (n-k).totient) :
    n ≤ 2 + 30*(m-1)^2 ∧ (n = 2 + 30*(m-1)^2 → n = 32 ∧ k = 2 ∧ m = 2) := by
  let r := m-k.totient
  have x : 0 < n-k := by omega
  have h : (n-k).totient = 8*r := by dsimp [r]; omega
  obtain ⟨u,eu⟩ := eight x h
  have l : k ≤ 2*k.totient^2 := by
    simpa only [one_mul] using lift_square (a := 1) a
      (by rw [one_mul]; exact product _ fun p hp => Nat.prime_of_mem_primeFactors hp :
        1 * (∏ p ∈ k.primeFactors, p) ≤ 2 * (∏ p ∈ k.primeFactors, (p-1))^2)
  have f := Nat.totient_pos.mpr a
  have g := Nat.totient_pos.mpr x
  have de : m-1+1 = k.totient + r := by omega
  by_cases ht : k.totient = 1
  · rw [ht] at l de
    rw [show m-1 = r by omega]
    refine ⟨by omega,?_⟩
    intro he
    have := eu (by omega)
    rw [this] at he u
    omega
  · have h2 : 2 ≤ k.totient := by omega
    have h3 : 1 ≤ r := by omega
    have t : n < 2 + 30*(m-1)^2 := by
      obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h2
      have fix : m-1 = 1+z+r := by omega
      have left : 2*k.totient^2 + 30*r^2 < 2 + 30*(m-1)^2 := by
        rw [fix,hz]
        nlinarith only [Nat.zero_le (z*r),Nat.zero_le z,Nat.zero_le r,sq_nonneg z]
      omega
    exact ⟨t.le,fun he => (t.ne he).elim⟩

theorem attained : 8*2 = 8*Nat.totient 2 + Nat.totient (32-2) ∧
    32 = 2 + 30*((2:ℕ)-1)^2 := by decide

end Weighted235357

theorem OMA.solution : OMA.R_oeis_a235357_R1.H2 := by
  intro n k m a b h
  have L := (Weighted235357.sharp a b h).1
  have := Nat.totient_pos.mpr a
  have x := Nat.totient_pos.mpr (show 0 < n-k by omega)
  have h' : 8*m-7 = 8*(m-1)+1 := by omega
  rw [h']
  nlinarith
