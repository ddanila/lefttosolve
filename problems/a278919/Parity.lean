import OMAStatements.S_oeis_a278919
import Mathlib

/-! Restrictions on every solution, including a bound for the second count in R1.H2.R1. -/
namespace ParitySolutions
open OMA.S_oeis_a278919

private def shape (n : ℕ) := ∃ x : ℕ, n = x^2 ∨ n = 2*x^2

private theorem shape_mul {a b : ℕ} (ha : shape a) (hb : shape b) : shape (a*b) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact ⟨x*y,.inl (by ring)⟩
  · exact ⟨x*y,.inr (by ring)⟩
  · exact ⟨x*y,.inr (by ring)⟩
  · exact ⟨2*x*y,.inl (by ring)⟩

private theorem sigma_shape (n : ℕ) : Odd (sigma n) → shape n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact fun _ => ⟨0,.inl (by decide)⟩
  | prime_pow p e hp =>
    intro h
    rcases Nat.even_or_odd e with ⟨a,rfl⟩|⟨a,rfl⟩
    · exact ⟨p^a,.inl (by rw [pow_add,sq])⟩
    rcases hp.eq_two_or_odd with rfl|ho
    · exact ⟨2^a,.inr (by rw [pow_succ, ← pow_mul, mul_comm 2 a, mul_comm])⟩
    unfold sigma at h
    rw [Nat.divisors_prime_pow hp, Finset.sum_map] at h
    change Odd (∑ i ∈ Finset.range (2*a+1+1), p^i) at h
    have hm : (∑ i ∈ Finset.range (2*a+1+1), p^i) ≡
        ∑ _i ∈ Finset.range (2*a+1+1), 1 [MOD 2] := by
      apply Nat.ModEq.sum
      intro i _
      simpa using (show p ≡ 1 [MOD 2] from ho).pow i
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hm
    rw [Nat.odd_iff] at h
    unfold Nat.ModEq at hm
    omega
  | coprime a b _ _ hab ha hb =>
    have h : sigma (a*b) = sigma a * sigma b := by
      unfold sigma
      simp only [← ArithmeticFunction.sigma_one_apply]
      exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab
    rw [h, Nat.odd_mul]
    exact fun ⟨x,y⟩ => shape_mul (ha x) (hb y)

theorem support {k : ℕ} (hk : k ∈ S) (hl : 5 ≤ k) :
    ∃ x : ℕ, k-1 = x^2 ∨ k-1 = 2*x^2 := by
  apply sigma_shape
  have he := (even_iff_two_dvd.mp (Nat.totient_even (show 2 < k-2 by omega))).trans hk.2
  rw [Nat.odd_iff]
  omega

private theorem odd_part (n : ℕ) :
    2^((n.primeFactors.erase 2).card) ∣ ∏ p ∈ n.primeFactors, (p-1) := by
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 n.primeFactors))
  rw [← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hp
  have h := (Nat.prime_of_mem_primeFactors hm).eq_two_or_odd.resolve_left hne
  omega

private theorem powers (n : ℕ) (h : 2 ∣ n → 8 ∣ n) :
    2^n.primeFactors.card ∣ n.totient := by
  rw [Nat.totient_eq_div_primeFactors_mul]
  have ho := odd_part n
  by_cases hm : 2 ∈ n.primeFactors
  · have hd := h (Nat.dvd_of_mem_primeFactors hm)
    have hrad : 2 ∣ n / ∏ p ∈ n.primeFactors, p := by
      have he := Nat.mul_div_cancel' (Nat.prod_primeFactors_dvd n)
      rw [← Finset.mul_prod_erase _ _ hm] at he
      have odd : Odd (∏ p ∈ n.primeFactors.erase 2, p) := by
        have cp : Nat.Coprime 2 (∏ p ∈ n.primeFactors.erase 2, p) := by
          apply Nat.Coprime.prod_right
          intro i hi
          obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
          exact Nat.coprime_two_left.mpr (Nat.odd_iff.mpr
            ((Nat.prime_of_mem_primeFactors hi).eq_two_or_odd.resolve_left hne))
        exact Nat.coprime_two_left.mp cp
      rw [← Finset.mul_prod_erase _ _ hm]
      rw [← he, mul_assoc] at hd
      have d := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
        (show 2*4 ∣ _ from hd)
      have ev := Nat.even_mul.mp (even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans d))
      exact even_iff_two_dvd.mp (ev.resolve_left (Nat.not_even_iff_odd.mpr odd))
    have hh := Nat.mul_dvd_mul hrad ho
    rw [← pow_succ', Finset.card_erase_of_mem hm, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨2,hm⟩)] at hh
    exact hh
  · rw [Finset.erase_eq_of_notMem hm] at ho
    exact dvd_mul_of_dvd_right ho _

theorem count {k : ℕ} (hk : k ∈ S) (hl : 5 ≤ k) :
    (k-2).primeFactors.card ≤ (sigma (k-1)+1).factorization 2 := by
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : sigma (k-1)+1 ≠ 0)).mp
  apply dvd_trans _ hk.2
  apply powers
  intro hd
  obtain ⟨x,hx|hx⟩ := support hk hl
  · have odd : Odd x := by
      rw [← Nat.not_even_iff_odd]
      intro he
      have := even_iff_two_dvd.mp (he.pow_of_ne_zero (by decide : 2 ≠ 0))
      omega
    obtain ⟨a,rfl⟩ := odd
    have hh : ∃ t, (2*a+1)^2 = 8*t+1 := by
      rcases Nat.even_or_odd a with ⟨b,rfl⟩|⟨b,rfl⟩
      · exact ⟨2*b^2+b, by ring⟩
      · exact ⟨2*b^2+3*b+1, by ring⟩
    obtain ⟨t,ht⟩ := hh
    exact ⟨t, by omega⟩
  · omega

/-- Only k = 4 can escape the square support or the count bound. -/
theorem restrictions {k : ℕ} (hk : k ∈ S) :
    k = 4 ∨ ((∃ x : ℕ, k-1 = x^2 ∨ k-1 = 2*x^2) ∧
      (k-2).primeFactors.card ≤ (sigma (k-1)+1).factorization 2) := by
  by_cases h : 5 ≤ k
  · exact .inr ⟨support hk h, count hk h⟩
  have hl := hk.1
  interval_cases k
  · exact .inr ⟨⟨1,.inr rfl⟩, by norm_num⟩
  · exact .inl rfl

#print axioms restrictions
end ParitySolutions
