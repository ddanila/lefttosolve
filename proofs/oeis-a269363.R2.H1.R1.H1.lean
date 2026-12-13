import OMAReductions.R_oeis_a269363_R2_H1_R1
import Mathlib

/-!
Adapt the repunits of desk note #512491 to two simultaneous products.
A gap of k bits between successive ones leaves a separating zero even
after multiplication by a. Euler's theorem guarantees divisibility by u.
-/

open OMA.S_oeis_a269363

lemma block {a b k : ℕ} (ha : IsFibbinary a) (hb : IsFibbinary b) (hk : 2*a < 2^k) :
    IsFibbinary (2^k*b+a) := by
  intro i
  simp only [Nat.testBit_two_pow_mul_add b (show a < 2^k by omega)]
  by_cases h : i+1 < k
  · simpa only [if_pos h, if_pos (show i < k by omega)] using ha i
  by_cases g : i < k
  · have eq : k = i+1 := by omega
    rw [eq, pow_succ] at hk
    simp [g, Nat.testBit_eq_false_of_lt (show a < 2^i by omega)]
  simpa only [if_neg h, if_neg g, show i+1-k = i-k+1 by omega] using hb (i-k)

lemma repeated {a k : ℕ} (ha : IsFibbinary a) (hk : 2*a < 2^k) (n : ℕ) :
    IsFibbinary (a * ∑ i ∈ Finset.range n, (2^k)^i) := by
  induction n with
  | zero => simp [IsFibbinary]
  | succ n ih =>
    rw [geom_sum_succ, mul_add, mul_one, mul_left_comm a]
    exact block ha ih hk

theorem OMA.solution : OMA.R_oeis_a269363_R2_H1_R1.H1 := by
  intro u a hu ha hf
  let k := u.totient * (2*a+2)
  have ht := Nat.totient_pos.mpr (show 0 < u by omega)
  have hl : 2*a+2 ≤ k := Nat.le_mul_of_pos_left _ ht
  have hk : 2*a < 2^k := by have := Nat.lt_two_pow_self (n := k); omega
  have hc : Nat.Coprime 2 u := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  have he : 2^k ≡ 1 [MOD u] := by
    unfold k
    rw [pow_mul]
    simpa using (Nat.ModEq.pow_totient hc).pow (2*a+2)
  have hd : u ∣ ∑ i ∈ Finset.range u, (2^k)^i := by
    apply Nat.modEq_zero_iff_dvd.mp
    have hs : (∑ i ∈ Finset.range u, (2^k)^i) ≡ ∑ i ∈ Finset.range u, (1:ℕ)^i [MOD u] :=
      Nat.ModEq.sum fun i _ => he.pow i
    simpa [Nat.ModEq] using hs
  obtain ⟨z, hz⟩ := hd
  refine ⟨z, ?_, ?_, ?_⟩
  · have h4 : 4 ∣ 2^k := pow_dvd_pow 2 (show 2 ≤ k by omega)
    have hm : (u*z) % 4 = 1 := by
      rw [← hz, show u = u-1+1 by omega, geom_sum_succ, Nat.add_mod,
        Nat.mul_mod, Nat.mod_eq_zero_of_dvd h4]
      simp
    rw [Nat.mul_mod, hu] at hm
    omega
  · have h1 : IsFibbinary 1 := by
      intro i
      simp [Nat.testBit_eq_false_of_lt (show 1 < 2^(i+1) by
        have := Nat.lt_two_pow_self (n := i+1); omega)]
    rw [← hz, ← one_mul (∑ i ∈ Finset.range u, (2^k)^i)]
    exact repeated h1 (by omega) u
  · rw [mul_comm u a, mul_assoc, ← hz]
    exact repeated hf hk u
