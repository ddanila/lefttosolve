import Mathlib
open scoped ArithmeticFunction.omega
open Finset
namespace Erdos891Rays

/- Adapted from @bdharris26's fresh-prime argument in
Erdos891.erdos_891.variants.case_k_2.R1.H2.R1. For the bases used here and odd exponents the
2-adic valuation cannot increase, even when the base is odd. -/
private lemma freshOdd {u d : ℕ} (hu : 2 ≤ u) (hd : 2 ≤ d) (odd : Odd d) (mod4 : u % 4 ≠ 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ u^d-1 ∧ ¬ p ∣ u-1 := by
  have grow : d*(u-1) < u^d-1 := by
    clear odd
    induction d, hd using Nat.le_induction with
    | base => rw [sq]; have := Nat.mul_le_mul_right u hu; omega
    | succ d hd ih =>
      rw [pow_succ, Nat.succ_mul]
      have h := Nat.le_self_pow (by omega : d ≠ 0) u
      have := Nat.mul_le_mul_left (u^d) hu
      omega
  have pos : 0 < u-1 := by omega
  obtain ⟨p,hp⟩ := Nat.exists_factorization_lt_of_lt (by positivity) grow
  have prime : p.Prime := by
    by_contra h
    simp only [Nat.factorization_eq_zero_of_not_prime _ h] at hp
    omega
  have dv := Nat.dvd_of_factorization_pos (show (u^d-1).factorization p ≠ 0 by omega)
  refine ⟨p,prime,dv,?_⟩
  intro old
  have cop : ¬p ∣ u := by
    intro h
    have := Nat.dvd_sub h old
    rw [show u-(u-1)=1 by omega] at this
    exact prime.not_dvd_one this
  by_cases two : p = 2
  · subst p
    have low := (Nat.prime_two.dvd_iff_one_le_factorization
      (show d*(u-1) ≠ 0 by positivity)).mp (dvd_mul_of_dvd_right old d)
    have high := (Nat.prime_two.pow_dvd_iff_le_factorization
      (show u^d-1 ≠ 0 by omega)).mpr (show 2 ≤ (u^d-1).factorization 2 by omega)
    have eq : u^d ≡ u [MOD 4] := by
      obtain ⟨t, rfl⟩ := odd
      rw [pow_succ,pow_mul]
      have h : u^2 ≡ 1 [MOD 4] := by
        have h8 := Nat.eight_dvd_sq_sub_one_of_odd (show Odd u from Nat.odd_iff.mpr (by omega))
        have : 0 < u^2 := by positivity
        unfold Nat.ModEq
        omega
      simpa using (h.pow t).mul_right u
    unfold Nat.ModEq at eq
    omega
  have : Fact p.Prime := ⟨prime⟩
  rw [Nat.factorization_mul (by omega : d ≠ 0) pos.ne', Finsupp.add_apply] at hp
  simp only [Nat.factorization_def _ prime] at hp
  have h := padicValNat.pow_sub_pow (x:=u) (y:=1) (prime.odd_of_ne_two two)
    (by omega) old cop (by omega : d ≠ 0)
  rw [one_pow] at h
  omega

private lemma oddPower {x n : ℕ} (h : Odd n) (hx : x = 2 ∨ x = 3) :
    x^n % 4 ≠ 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [pow_succ,pow_mul]
  rcases hx with rfl|rfl
  · omega
  · have eq := ((show 3^2 ≡ 1 [MOD 4] by decide).pow k).mul_right 3
    rw [one_pow,one_mul] at eq
    unfold Nat.ModEq at eq
    omega

private lemma notBase {x c n : ℕ} (h : Odd n)
    (pair : x = 2 ∧ c = 3 ∨ x = 3 ∧ c = 2) (p : ℕ)
    (dvd : p ∣ x^n-1) (fresh : ¬ p ∣ x-1) : p ≠ c := by
  rintro rfl
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨k,rfl⟩ := h
    rw [pow_succ,pow_mul] at dvd
    have eq := ((show 2^2 ≡ 1 [MOD 3] by decide).pow k).mul_right 2
    rw [one_pow,one_mul] at eq
    unfold Nat.ModEq at eq
    have : 0 < (2^2)^k := by positivity
    omega
  · exact (fresh (by decide)).elim

theorem composite {x c n : ℕ} (pair : x = 2 ∧ c = 3 ∨ x = 3 ∧ c = 2)
    (hn : 2 ≤ n) (odd : Odd n) (np : ¬ n.Prime) :
    ∀ i : ℕ, 3 ≤ i → i ≤ 5 →
      ∃ m ∈ Ico (c*x^n-i) (c*x^n-i+6), 3 ≤ ω m := by
  obtain ⟨d,e,hd,he,de⟩ := (Nat.not_prime_iff_exists_mul_eq hn).mp np
  have d2 : 2 ≤ d := by
    by_contra! h
    interval_cases d <;> simp at de <;> omega
  have e2 : 2 ≤ e := by
    by_contra! h
    interval_cases e <;> simp at de <;> omega
  have ⟨od,oe⟩ := Nat.odd_mul.mp (de.symm ▸ odd : Odd (d*e))
  have hx : 2 ≤ x := by omega
  have hxd : 2 ≤ x^d := hx.trans (Nat.le_self_pow (by omega) x)
  obtain ⟨p,hp,dp,fp⟩ := freshOdd hx d2 od (by omega)
  obtain ⟨q,hq,dq,fq⟩ := freshOdd hxd e2 oe (oddPower od (by omega))
  rw [← pow_mul,de] at dq
  have pc := notBase od pair p dp fp
  have qc := notBase odd pair q dq (fun h => fq
    (dvd_trans h (by simpa using Nat.pow_sub_one_dvd_pow_sub_one x (one_dvd d))))
  have pq : p ≠ q := by rintro rfl; exact fq dp
  have cp : c.Prime := by rcases pair with h|h <;> rw [h.2] <;> decide
  have large : 2 ≤ x^n := hx.trans (Nat.le_self_pow (by omega) x)
  have hc := cp.pos
  have pos : 0 < c*(x^n-1) := Nat.mul_pos hc (by omega)
  intro i hi hj
  refine ⟨c*(x^n-1),mem_Ico.mpr ?_,?_⟩
  · rw [Nat.mul_sub,mul_one]; omega
  have sub : ({p,q,c} : Finset ℕ) ⊆ (c*(x^n-1)).primeFactors := by
    intro r hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_of_dvd_right
        (dp.trans (Nat.pow_sub_one_dvd_pow_sub_one x ⟨e,de.symm⟩)) _,pos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq,dvd_mul_of_dvd_right dq _,pos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨cp,dvd_mul_right _ _,pos.ne'⟩
  have h := Finset.card_le_card sub
  rw [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset] at *
  simpa [pq,pc,qc] using h

open Filter

/-- Statement of H1 from upstream reduction blob f6ca1c0c42889c35fdf1921db5701284fdfcb436. -/
def H1 : Prop := ∀ᶠ M : ℕ in atTop, ∀ a b : ℕ, 0 < a → 0 < b →
  M = 2^a * 3^b → Odd a → Odd b → (a = 1 ∨ b = 1) → ∀ i : ℕ, 3 ≤ i → i ≤ 5 →
  ∃ m ∈ Ico (M - i) (M - i + 6), 3 ≤ ω m

def PrimeRays : Prop := ∀ᶠ M : ℕ in atTop, ∀ a b : ℕ, 0 < a → 0 < b →
  M = 2^a * 3^b → Odd a → Odd b → (a = 1 ∨ b = 1) → (a*b).Prime →
  ∀ i : ℕ, 3 ≤ i → i ≤ 5 → ∃ m ∈ Ico (M - i) (M - i + 6), 3 ≤ ω m

theorem boundary_iff : H1 ↔ PrimeRays := by
  constructor
  · intro h
    filter_upwards [h] with M hm a b ha hb eq oa ob ray _
    exact hm a b ha hb eq oa ob ray
  · intro h
    filter_upwards [h, eventually_ge_atTop 7] with M hm large a b ha hb eq oa ob ray
    by_cases prime : (a*b).Prime
    · exact hm a b ha hb eq oa ob ray prime
    rcases ray with rfl|rfl
    · rw [one_mul] at prime
      rw [pow_one] at eq
      have hb2 : 2 ≤ b := by
        by_contra! hsmall
        rw [show b = 1 by omega] at eq
        norm_num at eq
        omega
      rw [eq]
      exact composite (Or.inr ⟨rfl,rfl⟩) hb2 ob prime
    · rw [mul_one] at prime
      rw [pow_one,mul_comm] at eq
      have ha2 : 2 ≤ a := by
        by_contra! hsmall
        rw [show a = 1 by omega] at eq
        norm_num at eq
        omega
      rw [eq]
      exact composite (Or.inl ⟨rfl,rfl⟩) ha2 oa prime

#print axioms boundary_iff
end Erdos891Rays
