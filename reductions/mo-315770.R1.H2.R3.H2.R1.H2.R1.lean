import OMAReductions.R_mo_315770_R1_H2_R3_H2_R1
import Mathlib

/-!
# Sun's shifted divisor sum for four primes and a residue test

For the problem posed at https://mathoverflow.net/questions/315770,
H1 covers four distinct primes by interval arithmetic. H2 restricts
larger supports using the ordinary divisor sum modulo n. Replace
1/(d(d+1)) by 1/d² above the square root. Telescoping bounds the
scaled overestimate strictly below one, so rounding down recovers
the exact residue whenever the shifted sum is integral.
-/
namespace OMA.R_mo_315770_R1_H2_R3_H2_R1_H2_R1
open OMA.R_mo_315770_R1_H2_R3_H2_R1

namespace ResidueTest
open Finset

lemma tail {s : Finset ℕ} (k n : ℕ) (hkn : k ≤ n)
    (h : ∀ d ∈ s, k < d ∧ d ≤ n) :
    ∑ d ∈ s, (1 / ((d : ℚ) * (d+1:ℚ))) ≤ 1 / ((k:ℚ)+1) - 1 / ((n:ℚ)+1) := by
  have e : ∑ d ∈ Ico (k+1) (n+1), (1 / ((d : ℚ) * (d+1:ℚ))) =
      ∑ d ∈ Ico (k+1) (n+1), (1 / (d:ℚ) - 1 / ((d:ℚ)+1)) := by
    apply sum_congr rfl
    intro d hd
    have h0 : 0 < d := by have := mem_Ico.mp hd; omega
    field_simp
    ring
  apply le_trans (b := ∑ d ∈ Ico (k+1) (n+1), (1 / ((d : ℚ) * (d+1:ℚ))))
  · apply sum_le_sum_of_subset_of_nonneg
    · exact fun d hd => mem_Ico.mpr ⟨(h d hd).1,Nat.lt_succ_of_le (h d hd).2⟩
    · intros
      positivity
  · rw [e]
    have eq := sum_Ico_sub (fun d : ℕ => 1 / (d:ℚ)) (show k+1 ≤ n+1 by omega)
    push_cast at eq
    rw [sum_sub_distrib] at eq ⊢
    linarith

lemma approximation {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (hs : n < (k+1)^2) :
    let a := (n:ℚ) * ∑ d ∈ n.divisors, (1 / ((d : ℚ) * (d+1:ℚ)))
    a ≤ ((n:ℚ) * ∑ d ∈ n.divisors, if d ≤ k then (1 / ((d : ℚ) * (d+1:ℚ))) else 1 / (d:ℚ)^2) ∧ ((n:ℚ) * ∑ d ∈ n.divisors, if d ≤ k then (1 / ((d : ℚ) * (d+1:ℚ))) else 1 / (d:ℚ)^2) < a + 1 := by
  let big := n.divisors.filter (fun d => k < d)
  have hbig : ∀ d ∈ big, k < d ∧ d ≤ n := by
    intro d hd
    exact ⟨(mem_filter.mp hd).2, Nat.le_of_dvd hn
      (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)⟩
  have ht := tail k n hk hbig
  have err : ((n:ℚ) * ∑ d ∈ n.divisors, if d ≤ k then (1 / ((d : ℚ) * (d+1:ℚ))) else 1 / (d:ℚ)^2) - (n:ℚ) * (∑ d ∈ n.divisors, (1 / ((d : ℚ) * (d+1:ℚ)))) =
      (n:ℚ) * ∑ d ∈ big, (1 / ((d : ℚ) * (d+1:ℚ))) / d := by
    rw [ ← mul_sub, ← sum_sub_distrib]
    unfold big
    rw [sum_filter]
    congr 1
    apply sum_congr rfl
    intro d hd
    have hd0 := Nat.pos_of_mem_divisors hd
    by_cases h : d ≤ k
    · simp [h,not_lt.mpr h]
    · rw [if_neg h, if_pos (not_le.mp h)]
      field_simp
      ring
  have bound : (∑ d ∈ big, (1 / ((d : ℚ) * (d+1:ℚ))) / d) ≤ (∑ d ∈ big, (1 / ((d : ℚ) * (d+1:ℚ)))) / ((k:ℚ)+1) := by
    rw [sum_div]
    apply sum_le_sum
    intro d hd
    have hd' : (k:ℚ)+1 ≤ d := by exact_mod_cast (show k+1 ≤ d from (hbig d hd).1)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hd'
  have small : (n:ℚ) * (∑ d ∈ big, (1 / ((d : ℚ) * (d+1:ℚ))) / d) < 1 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (by positivity))
    have ht' : (∑ d ∈ big, (1 / ((d : ℚ) * (d+1:ℚ)))) ≤ 1 / ((k:ℚ)+1) :=
      ht.trans (sub_le_self _ (by positivity))
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right ht' (by positivity)) (by positivity))
    have hs' : (n:ℚ) < ((k:ℚ)+1)^2 := by exact_mod_cast hs
    field_simp
    linarith
  constructor
  · apply sub_nonneg.mp
    rw [err]
    positivity
  · linarith


theorem necessary {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (hs : n < (k+1)^2)
    {z : ℤ} (hz : (∑ d ∈ n.divisors, (1:ℚ)/((d:ℚ)+1)) = z) :
    ⌊((n:ℚ) * ∑ d ∈ n.divisors, if d ≤ k then (1 / ((d : ℚ) * (d+1:ℚ))) else 1 / (d:ℚ)^2)⌋ = ((∑ d ∈ n.divisors, d) % n : ℕ) := by
  let D := ∑ d ∈ n.divisors, (1 / ((d : ℚ) * (d+1:ℚ)))
  let sigma := ∑ d ∈ n.divisors, d
  have n0 : (0:ℚ) < n := by exact_mod_cast hn
  have bounds : 0 ≤ D ∧ D < 1 := by
    constructor
    · exact sum_nonneg fun d _ => by positivity
    · have h := tail 0 n (Nat.zero_le _) (s := n.divisors)
        (fun d hd => ⟨Nat.pos_of_mem_divisors hd,Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)⟩)
      simp only [Nat.cast_zero,zero_add,div_one] at h
      exact h.trans_lt (sub_lt_self _ (by positivity))
  have eq : (sigma:ℚ) = (n:ℚ) * (z+D) := by
    have e : sigma = ∑ d ∈ n.divisors, n/d := (Nat.sum_div_divisors n id).symm
    unfold D
    rw [e, Nat.cast_sum, ← hz, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro d hd
    have hd0 := Nat.pos_of_mem_divisors hd
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by positivity)]
    field_simp
  have decomp : ((sigma%n:ℕ):ℚ)+(n:ℚ)*(sigma/n:ℕ) = sigma := by
    exact_mod_cast Nat.mod_add_div sigma n
  have lt : ((sigma%n:ℕ):ℚ) < n := by exact_mod_cast Nat.mod_lt sigma hn
  have ge : (0:ℚ) ≤ ((sigma%n:ℕ):ℚ) := by positivity
  have e : z = (sigma/n:ℕ) := by
    rcases lt_trichotomy z (↑(sigma/n:ℕ):ℤ) with h|h|h
    · have h' : (z:ℚ)+1 ≤ (sigma/n:ℕ) := by
        simpa only [Int.cast_natCast, Int.cast_add, Int.cast_one] using (Int.cast_le (R := ℚ)).mpr (show z+1 ≤ ((sigma/n:ℕ):ℤ) by omega)
      have := mul_lt_mul_of_pos_left (show (z:ℚ)+D < (sigma/n:ℕ) by linarith [bounds.2]) n0
      linarith only [this,eq,ge,decomp]
    · exact h
    · have h' : ((sigma/n:ℕ):ℚ)+1 ≤ z := by
        simpa only [Int.cast_natCast, Int.cast_add, Int.cast_one] using (Int.cast_le (R := ℚ)).mpr (show ((sigma/n:ℕ):ℤ)+1 ≤ z by omega)
      have := mul_le_mul_of_nonneg_left (show ((sigma/n:ℕ):ℚ)+1 ≤ z+D by linarith [bounds.1]) n0.le
      linarith only [this,eq,lt,decomp]
  rw [e,Int.cast_natCast] at eq
  have ident : (n:ℚ)*D = ((sigma%n:ℕ):ℚ) := by linarith only [eq,decomp]
  apply Int.floor_eq_iff.mpr
  rw [Int.cast_natCast, ← ident]
  exact approximation hn hk hs

end ResidueTest

def H1 : Prop :=
  ∀ p a : Fin 4 → ℕ, (∀ i, (p i).Prime) → StrictMono p → (∀ i, 0 < a i) →
    ∀ z : ℤ, (∑ d ∈ (∏ j, p j ^ a j).divisors, 1 / ((d : ℚ)+1)) ≠ z

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ p k : ℕ, p.Prime → n ≠ p ^ k) →
    (∀ p q a b : ℕ, p.Prime → q.Prime → p < q → 0 < a → 0 < b → n ≠ p^a*q^b) →
    (∀ p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p < q → q < r →
      0 < a → 0 < b → 0 < c → n ≠ p^a*q^b*r^c) →
    (∀ p a : Fin 4 → ℕ, (∀ i, (p i).Prime) → StrictMono p → (∀ i, 0 < a i) →
      n ≠ ∏ j, p j ^ a j) →
    ⌊((n:ℚ) * ∑ d ∈ n.divisors, if d ≤ n.sqrt then (1 / ((d : ℚ) * (d+1:ℚ))) else 1 / (d:ℚ)^2)⌋ = ((∑ d ∈ n.divisors, d) % n : ℕ) →
    ∀ z : ℤ, (∑ d ∈ n.divisors, 1 / ((d : ℚ)+1)) ≠ z

theorem main : H1 → H2 → OMA.R_mo_315770_R1_H2_R3_H2_R1.H2 := by
  intro four rest n hn h₁ h₂ h₃
  have two : 2 ≤ n := by
    have := h₁ 2 0 Nat.prime_two
    simp only [pow_zero] at this
    omega
  have np : ¬ n.Prime := fun h => h₁ n 1 h (pow_one n).symm
  obtain ⟨x,y,hx,hy,e⟩ := (Nat.not_prime_iff_exists_mul_eq two).mp np
  have x1 : 1 < x := by
    by_contra! h
    have := Nat.mul_le_mul_right y h
    rw [one_mul,e] at this
    omega
  have y1 : 1 < y := by
    by_contra! h
    have := Nat.mul_le_mul_left x h
    rw [mul_one,e] at this
    omega
  subst n
  refine ⟨x,y,x1,y1,rfl,?_⟩
  let s := ∑ e ∈ (x*y).divisors, (1 : ℚ) / ((e : ℚ) + 1)
  let t := fun d => ∑ e ∈ (x*y).divisors.erase d, (1 : ℚ) / ((e : ℚ) + 1)
  by_contra! no
  have test (d : ℕ) (hd : d = x ∨ d = y ∨ d = x*y) :
      s.den ∣ d+1 ∧ (d%4 = 1 → s.den ≠ 2) := by
    have dm : d ∈ (x*y).divisors := by
      apply Nat.mem_divisors.mpr
      exact ⟨by rcases hd with rfl|rfl|rfl <;> simp, hn.ne'⟩
    have dt : (t d).den = d+1 := no d (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hd)
    have se : s = 1/((d:ℚ)+1)+t d := (Finset.add_sum_erase _ _ dm).symm
    refine ⟨?_,fun hmod hs => cancel s (t d) d hmod hs dt se⟩
    rw [se]
    apply (Rat.add_den_dvd_lcm _ _).trans
    rw [dt, one_div, ← Nat.cast_add_one, Rat.inv_natCast_den_of_pos (by omega)]
    exact Nat.lcm_dvd (dvd_refl _) (dvd_refl _)
  have hden := three_deletions s x y (test _ (.inl rfl)).1
    (test _ (.inr (.inl rfl))).1 (test _ (.inr (.inr rfl))).1 (fun d hd => (test d hd).2)
  have hz : s = (s.num:ℚ) := by
    simpa only [hden, Nat.cast_one, div_one] using (Rat.num_div_den s).symm
  refine rest _ hn h₁ h₂ h₃ ?_ (ResidueTest.necessary hn (Nat.sqrt_le_self _)
    (Nat.lt_succ_sqrt' _) hz) s.num hz
  intro p a hp ord pos eq
  apply four p a hp ord pos s.num
  rw [← eq]
  exact hz

end OMA.R_mo_315770_R1_H2_R3_H2_R1_H2_R1
