import PowerProof
import Mathlib

/-! A repunit obstruction for all odd prime powers in A278919. -/
namespace RepunitSolutions
open OMA.S_oeis_a278919

def rep (p e : ℕ) := ∑ i ∈ Finset.range e, p^i

private theorem factor (p e : ℕ) (hp : p.Prime) :
    rep p e * (p-1) = p^e-1 := geom_sum_mul_of_one_le hp.pos e

private theorem test (p e : ℕ) (hp : p.Prime) (hs : p^e+1 ∈ S) :
    (p^e-1).totient ∣ p * rep p e + 2 := by
  have hd := hs.2
  rw [Nat.add_sub_cancel, show p^e+1-2 = p^e-1 by omega] at hd
  unfold sigma at hd
  rw [Nat.divisors_prime_pow hp, Finset.sum_map] at hd
  change _ ∣ (∑ i ∈ Finset.range (e+1), p^i) + 1 at hd
  rw [Finset.sum_range_succ', pow_zero] at hd
  simp only [pow_succ', ← Finset.mul_sum] at hd
  unfold rep
  simpa [add_assoc] using hd

theorem common (p e d : ℕ) (hp : p.Prime) (hs : p^e+1 ∈ S)
    (hr : d ∣ rep p e) (ht : d ∣ (p^e-1).totient) : d ∣ 2 :=
  (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hr p)).mpr (ht.trans (test p e hp hs))

theorem squarefree (p e : ℕ) (hp : p.Prime) (ho : Odd p) (hs : p^e+1 ∈ S) :
    Squarefree (rep p e) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro r hr hd
  have hn := factor p e hp
  rcases hr.eq_two_or_odd with rfl|hodd
  · have h2 : 2 ∣ p-1 := by obtain ⟨x,hx⟩ := ho; omega
    have h8 : 8 ∣ p^e-1 := hn ▸ Nat.mul_dvd_mul hd h2
    have h4 : 4 ∣ (p^e-1).totient := by
      have h := Nat.totient_dvd_of_dvd h8
      rw [show 8 = 2^3 by decide, Nat.totient_prime_pow Nat.prime_two (by decide)] at h
      exact h
    exact (by decide : ¬4 ∣ 2) (common p e 4 hp hs hd h4)
  have hsq : r^2 ∣ p^e-1 := by
    rw [sq, ← hn]
    exact dvd_mul_of_dvd_left hd _
  have ht := Nat.totient_dvd_of_dvd hsq
  rw [Nat.totient_prime_pow hr (by decide), show 2-1 = 1 by decide, pow_one] at ht
  have h2 := common p e r hp hs ((dvd_mul_right _ _).trans hd) ((dvd_mul_right _ _).trans ht)
  have := Nat.le_of_dvd (by decide : 0 < 2) h2
  have := hr.two_le
  omega

private theorem multiple (p a b : ℕ) (hp : p.Prime) (hab : a ∣ b) :
    rep p a ∣ rep p b := by
  apply Nat.dvd_of_mul_dvd_mul_right (show 0 < p-1 by have := hp.two_le; omega)
  rw [factor p a hp, factor p b hp]
  exact Nat.pow_sub_one_dvd_pow_sub_one p hab

private theorem parity (p e : ℕ) (ho : Odd p) : rep p e ≡ e [MOD 2] := by
  have h : rep p e ≡ ∑ _i ∈ Finset.range e, 1 [MOD 2] := by
    apply Nat.ModEq.sum
    intro i _
    simpa using (show p ≡ 1 [MOD 2] from Nat.odd_iff.mp ho).pow i
  simpa using h

theorem residues (p e : ℕ) (hp : p.Prime) (ho : Odd p) (hs : p^e+1 ∈ S)
    (hl : 5 ≤ p^e+1) :
    p % 4 = 1 ∧ e % 4 = 2 ∧ Squarefree (p+1) := by
  have ht := Nat.totient_even (show 2 < p^e-1 by omega)
  have he := (even_iff_two_dvd.mp ht).trans (test p e hp hs)
  have hprod : Even (p * rep p e) := even_iff_two_dvd.mpr (by omega)
  have hr := (Nat.even_mul.mp hprod).resolve_left (Nat.not_even_iff_odd.mpr ho)
  have h2 := (parity p e ho).dvd_iff (dvd_refl 2) |>.mp (even_iff_two_dvd.mp hr)
  have sf := squarefree p e hp ho hs
  have two : p+1 ∣ rep p e := by
    simpa [rep, Finset.sum_range_succ, add_comm] using multiple p 2 e hp h2
  have no4 := Nat.squarefree_iff_prime_squarefree.mp sf 2 Nat.prime_two
  have h4 : ¬4 ∣ e := by
    intro h
    apply no4
    apply dvd_trans _ (multiple p 4 e hp h)
    have hrep : rep p 4 = (p+1)*(p^2+1) := by
      simp only [rep, Finset.sum_range_succ, Finset.sum_range_zero]
      ring
    rw [hrep]
    have hodd : Odd (p^2) := ho.pow
    rw [Nat.odd_iff] at hodd ho
    exact Nat.mul_dvd_mul (by omega) (by omega)
  have hn : ¬4 ∣ p+1 := fun h => no4 (h.trans two)
  have hop := Nat.odd_iff.mp ho
  exact ⟨by omega, by omega, sf.squarefree_of_dvd two⟩

theorem exponent (p e : ℕ) (hp : p.Prime) (ho : Odd p) (hs : p^e+1 ∈ S)
    (hl : 5 ≤ p^e+1) : ¬ p ∣ e ∧ ¬ 3 ∣ e := by
  have he : 0 < e := by by_contra! h; simp [show e = 0 by omega] at hl
  have ht := PowerSolutions.exponent_dvd p e hp.one_lt he
  have hnp : ¬ p ∣ e := by
    intro hd
    have h := (Nat.dvd_add_iff_right (dvd_mul_right p (rep p e))).mpr
      (hd.trans (ht.trans (test p e hp hs)))
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    have := hp.two_le
    have := Nat.odd_iff.mp ho
    omega
  refine ⟨hnp, ?_⟩
  intro h3
  have hn : ¬ 3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h
    exact hnp (this ▸ h3)
  have he2 := (residues p e hp ho hs hl).2.1
  have hd : 3 ∣ rep p e := by
    by_cases h : p % 3 = 1
    · apply dvd_trans _ (multiple p 3 e hp h3)
      simp only [rep, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
      rw [Nat.dvd_iff_mod_eq_zero]
      simp [Nat.add_mod, Nat.pow_mod p 2 3, h]
    · apply dvd_trans _ (multiple p 2 e hp (by omega))
      simp only [rep, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
      omega
  exact (by decide : ¬ 3 ∣ 2) (common p e 3 hp hs hd (h3.trans ht))

#print axioms residues
#print axioms exponent
end RepunitSolutions
