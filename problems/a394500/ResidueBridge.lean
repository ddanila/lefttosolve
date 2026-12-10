import Mathlib
import A394500SmallCover
import A394500MediumCover
import A394500Cover29
import A394500Cover31
import A394500Cover37
import A394500Cover41
import A394500Cover43
import A394500Cover47
import A394500Cover53
import A394500Cover59
import A394500PolynomialTail
import A394500ExplicitTail
import OMAReductions.R_oeis_a394500_R1_H2_R1_H2_R1

namespace A394500

/-- A prime representative leaves room for a positive multiple of a prime square. -/
def ResidueCover : Prop :=
  ∀ q a : ℕ, q.Prime → a < q ^ 2 → ¬ q ∣ a →
    ∃ p : ℕ, p.Prime ∧ p % q ^ 2 = a ∧
      p + q ^ 2 ≤ max 3786 (primorial (q - 1))

/-- Beyond the checked bases the earlier prime product is the target bound. -/
def LargeResidueCover : Prop :=
  ∀ q a : ℕ, 61 ≤ q → q.Prime → a < q ^ 2 → ¬ q ∣ a →
    ∃ p : ℕ, p.Prime ∧ p % q ^ 2 = a ∧ p + q ^ 2 ≤ primorial (q - 1)

private theorem cover_checked (q a : ℕ) (hq : q.Prime) (hlt : q < 61)
    (ha : a < q ^ 2) (hc : ¬ q ∣ a) :
    ∃ p : ℕ, p.Prime ∧ p % q ^ 2 = a ∧
      p + q ^ 2 ≤ max 3786 (primorial (q - 1)) := by
  by_cases hq17 : 17 ≤ q
  · have hrep : ∃ p : ℕ, p.Prime ∧ p % q ^ 2 = a ∧ p + q ^ 2 ≤ primorial (q - 1) := by
      by_cases hq29 : q < 29
      · exact cover_medium q a hq hq17 hq29 ha hc
      have heq : q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨
          q = 43 ∨ q = 47 ∨ q = 53 ∨ q = 59 := by
        interval_cases q <;> first | decide | norm_num at hq
      rcases heq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cover29 a ha hc
      · exact cover31 a ha hc
      · exact cover37 a ha hc
      · exact cover41 a ha hc
      · exact cover43 a ha hc
      · exact cover47 a ha hc
      · exact cover53 a ha hc
      · exact cover59 a ha hc
    obtain ⟨p, hp, hm, hb⟩ := hrep
    exact ⟨p, hp, hm, hb.trans (le_max_right _ _)⟩
  · obtain ⟨p, hp, hm, hb⟩ := cover_small q a hq (by omega) ha hc
    exact ⟨p, hp, hm, hb.trans (le_max_left _ _)⟩

theorem cover_of_large (h : LargeResidueCover) : ResidueCover := by
  intro q a hq ha hc
  by_cases hq61 : 61 ≤ q
  · obtain ⟨p, hp, hm, hb⟩ := h q a hq61 hq ha hc
    exact ⟨p, hp, hm, hb.trans (le_max_right _ _)⟩
  · exact cover_checked q a hq (by omega) ha hc

theorem exists_least_missing_prime {n : ℕ} (hn : 0 < n) :
    ∃ q : ℕ, q.Prime ∧ ¬ q ∣ n ∧ ∀ r < q, r.Prime → r ∣ n := by
  have hex : ∃ q : ℕ, q.Prime ∧ ¬ q ∣ n := by
    obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (n + 1)
    exact ⟨q, hp, fun hd => by have := Nat.le_of_dvd hn hd; omega⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro r hr hrp
  by_contra hrd
  exact (not_le_of_gt hr) (Nat.find_min' hex ⟨hrp, hrd⟩)

private theorem representation_of_least_missing_prime {n q : ℕ}
    (hn : 3786 ≤ n) (hq : q.Prime) (hqn : ¬ q ∣ n)
    (hsmall : ∀ r < q, r.Prime → r ∣ n)
    (cover : ∀ a < q ^ 2, ¬ q ∣ a →
      ∃ p : ℕ, p.Prime ∧ p % q ^ 2 = a ∧
        p < max 3786 (primorial (q - 1))) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
  have hprimorial : primorial (q - 1) ∣ n := by
    unfold primorial
    apply Finset.prod_primes_dvd
    · intro r hr
      exact (Finset.mem_filter.mp hr).2.prime
    · intro r hr
      obtain ⟨hrange, hrp⟩ := Finset.mem_filter.mp hr
      exact hsmall r (by have := Finset.mem_range.mp hrange; have := hq.pos; omega) hrp
  have hq2 : 0 < q ^ 2 := pow_pos hq.pos 2
  have ha : ¬ q ∣ n % q ^ 2 := by
    intro hd
    apply hqn
    rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢
    rw [Nat.mod_mod_of_dvd n (by simp [pow_two] : q ∣ q ^ 2)] at hd
    exact hd
  obtain ⟨p, hp, hmod, hbound⟩ := cover (n % q ^ 2) (Nat.mod_lt n hq2) ha
  have hlt : p < n :=
    hbound.trans_le (max_le hn (Nat.le_of_dvd (by omega : 0 < n) hprimorial))
  have hpn : p ≤ n := hlt.le
  have hdiv : q ^ 2 ∣ n - p := by
    rw [← Int.natCast_dvd_natCast, Int.ofNat_sub hpn]
    exact (show p ≡ n [MOD q ^ 2] from hmod).dvd
  refine ⟨n - p, p, ?_, ?_, hp, Nat.sub_add_cancel hpn⟩
  · exact Nat.sub_pos_of_lt hlt
  · intro hs
    exact (Nat.squarefree_iff_prime_squarefree.mp hs q hq) (by simpa [pow_two] using hdiv)

theorem representation_of_cover (cover : ResidueCover) {n : ℕ} (hn : 3786 ≤ n) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
  obtain ⟨q, hq, hqn, hsmall⟩ := exists_least_missing_prime (by omega : 0 < n)
  exact representation_of_least_missing_prime hn hq hqn hsmall
    (fun a ha hc => by
      obtain ⟨p, hp, hm, hb⟩ := cover q a hq ha hc
      have hq2 := pow_pos hq.pos 2
      exact ⟨p, hp, hm, by omega⟩)

/-- The finite certificates settle every sufficiently large n outside multiples of 59#. -/
theorem representation_of_not_dvd_primorial {n : ℕ} (hn : 3786 ≤ n)
    (hd : ¬ primorial 59 ∣ n) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
  obtain ⟨q, hq, hqn, hsmall⟩ := exists_least_missing_prime (by omega : 0 < n)
  have hlt : q < 61 := by
    by_contra! hge
    apply hd
    unfold primorial
    apply Finset.prod_primes_dvd
    · intro r hr
      exact (Finset.mem_filter.mp hr).2.prime
    · intro r hr
      obtain ⟨hrange, hrp⟩ := Finset.mem_filter.mp hr
      exact hsmall r (by have := Finset.mem_range.mp hrange; omega) hrp
  exact representation_of_least_missing_prime hn hq hqn hsmall (fun a ha hc => by
    obtain ⟨p, hp, hm, hb⟩ := cover_checked q a hq hlt ha hc
    have hq2 := pow_pos hq.pos 2
    exact ⟨p, hp, hm, by omega⟩)

/-- A prime below the primorial suffices: the congruence supplies the square gap. -/
theorem exact_H4_of_prime_lt_primorial
    (bound : ∀ q a : ℕ, 61 ≤ q → q.Prime → a < q ^ 2 → ¬ q ∣ a →
      ∃ p : ℕ, p.Prime ∧ p % q ^ 2 = a ∧ p < primorial (q - 1)) :
    OMA.R_oeis_a394500_R1_H2_R1_H2_R1.H4 := by
  intro n hn _
  by_cases hd : primorial 59 ∣ n
  · obtain ⟨q, hq, hqn, hsmall⟩ := exists_least_missing_prime (by omega : 0 < n)
    have hq61 : 61 ≤ q := by
      by_contra! hlt
      have hq59 : q ≤ 59 := by
        by_contra! hgt
        have heq : q = 60 := by omega
        subst q
        norm_num at hq
      exact hqn ((hq.dvd_primorial_iff.mpr hq59).trans hd)
    apply representation_of_least_missing_prime (by omega) hq hqn hsmall
    intro a ha hc
    obtain ⟨p, hp, hm, hb⟩ := bound q a hq61 hq ha hc
    exact ⟨p, hp, hm, hb.trans_le (le_max_right _ _)⟩
  · exact representation_of_not_dvd_primorial (by omega) hd

#print axioms exact_H4_of_prime_lt_primorial

#print axioms representation_of_not_dvd_primorial

end A394500

theorem A394500.exact_H4_of_cover (h : A394500.ResidueCover) :
    OMA.R_oeis_a394500_R1_H2_R1_H2_R1.H4 := by
  intro n hn _
  exact A394500.representation_of_cover h (by omega)
#print axioms A394500.exact_H4_of_cover

theorem A394500.exact_H4_of_large_cover (h : A394500.LargeResidueCover) :
    OMA.R_oeis_a394500_R1_H2_R1_H2_R1.H4 :=
  A394500.exact_H4_of_cover (A394500.cover_of_large h)

#print axioms A394500.exact_H4_of_large_cover

theorem A394500.exact_H4_of_polynomial_cover {B k : ℕ}
    (polynomial : ∀ q a : ℕ, 61 ≤ q → q.Prime → a < q ^ 2 → ¬ q ∣ a →
      ∃ p : ℕ, p.Prime ∧ p % q ^ 2 = a ∧ p ≤ B * q ^ k)
    (initial : ∀ q a : ℕ, 61 ≤ q → q < A394500.polynomialCutoff B k →
      q.Prime → a < q ^ 2 → ¬ q ∣ a →
      ∃ p : ℕ, p.Prime ∧ p % q ^ 2 = a ∧ p + q ^ 2 ≤ primorial (q - 1)) :
    OMA.R_oeis_a394500_R1_H2_R1_H2_R1.H4 := by
  apply A394500.exact_H4_of_large_cover
  intro q a hq61 hq ha hc
  by_cases hcut : A394500.polynomialCutoff B k ≤ q
  · obtain ⟨p, hp, hm, hb⟩ := polynomial q a hq61 hq ha hc
    exact ⟨p, hp, hm, (Nat.add_le_add_right hb _).trans (A394500.primorial_dominates B k q hcut)⟩
  · exact initial q a hq61 (lt_of_not_ge hcut) hq ha hc

#print axioms A394500.exact_H4_of_polynomial_cover

/-- The explicit Bach–Sorenson bound suffices for H4 with the checked small tables. -/
theorem A394500.exact_H4_of_explicit_prime_bound
    (bound : ∀ m a : ℕ, 3 ≤ m → m.Coprime a →
      ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD m] ∧
        (p : ℝ) ≤ 2 * ((m : ℝ) * Real.log (m : ℝ)) ^ 2) :
    OMA.R_oeis_a394500_R1_H2_R1_H2_R1.H4 := by
  apply A394500.exact_H4_of_large_cover
  intro q a hq61 hq ha hc
  have hq2 : 3 ≤ q ^ 2 := by nlinarith
  have hcop := (hq.coprime_iff_not_dvd.mpr hc).pow_left 2
  obtain ⟨p, hp, hm, hb⟩ := bound (q ^ 2) a hq2 hcop
  have hb' : (p : ℝ) ≤ 2 * ((q : ℝ) ^ 2 * Real.log ((q : ℝ) ^ 2)) ^ 2 := by
    simpa only [Nat.cast_pow] using hb
  refine ⟨p, hp, (show p % q ^ 2 = a % q ^ 2 from hm).trans (Nat.mod_eq_of_lt ha), ?_⟩
  have hprim := A394500.explicit_primorial_bound (q - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at hprim
  calc
    p + q ^ 2 ≤ 32 * q ^ 5 + q ^ 2 :=
      Nat.add_le_add_right (A394500.bound_of_log_square hq.pos hb') _
    _ ≤ 32 * q ^ 5 + q ^ 5 := Nat.add_le_add_left (Nat.pow_le_pow_right hq.pos (by decide)) _
    _ = 33 * q ^ 5 := by ring
    _ ≤ primorial (q - 1) := hprim

#print axioms A394500.exact_H4_of_explicit_prime_bound
