import OMAReductions.R_mo_315770_R3
import Mathlib

/-!
For any divisor of p*r+1, the other entry p*s+1 is divisible by it
exactly when |r-s| is. Use the determinant r*(p*s+1)-s*(p*r+1)
in one direction, and the difference of the two entries in the other.
Prime powers transfer this equivalence through lcm, including zero entries.
The factorization argument follows @lb7932's mo-315770.R1.H2.R1.
-/

namespace PrimeExtension

lemma transfer {a p r : ℕ} (hr : a ∣ p*r+1) (s : ℕ) :
    a ∣ p*s+1 ↔ a ∣ Nat.dist r s := by
  constructor
  · intro hs
    have hu := dvd_mul_of_dvd_right hs r
    have hv := dvd_mul_of_dvd_right hr s
    rcases le_total r s with h|h
    · rw [Nat.dist_eq_sub_of_le h]
      convert Nat.dvd_sub hv hu using 1
      rw [mul_add, mul_add r, mul_one, mul_one, show s*(p*r) = r*(p*s) by ring]
      omega
    · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h]
      convert Nat.dvd_sub hu hv using 1
      rw [mul_add, mul_add s, mul_one, mul_one, show s*(p*r) = r*(p*s) by ring]
      omega
  · intro hs
    have ht := dvd_mul_of_dvd_right hs p
    rcases le_total r s with h|h
    · rw [Nat.dist_eq_sub_of_le h, Nat.mul_sub] at ht
      have := Nat.mul_le_mul_left p h
      rw [show p*s+1 = (p*r+1)+(p*s-p*r) by omega]
      exact dvd_add hr ht
    · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, Nat.mul_sub] at ht
      have := Nat.mul_le_mul_left p h
      rw [show p*s+1 = (p*r+1)-(p*r-p*s) by omega]
      exact Nat.dvd_sub hr ht

lemma pow_lcm {q : ℕ} (hq : q.Prime) (a x y : ℕ) :
    q^a ∣ Nat.lcm x y ↔ q^a ∣ x ∨ q^a ∣ y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [hq.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hx hy), Nat.factorization_lcm hx hy,
    Finsupp.sup_apply, le_sup_iff, hq.pow_dvd_iff_le_factorization hx,
    hq.pow_dvd_iff_le_factorization hy]

lemma through_lcm {q : ℕ} (hq : q.Prime) (a : ℕ) (f g : ℕ → ℕ)
    (h : ∀ s, q^a ∣ f s ↔ q^a ∣ g s) (T : Finset ℕ) :
    q^a ∣ T.lcm f ↔ q^a ∣ T.lcm g := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert s T _ ih =>
    rw [Finset.lcm_insert, Finset.lcm_insert]
    change q^a ∣ Nat.lcm (f s) (T.lcm f) ↔ q^a ∣ Nat.lcm (g s) (T.lcm g)
    rw [pow_lcm hq, pow_lcm hq, h s, ih]

end PrimeExtension

open PrimeExtension in
theorem OMA.solution : OMA.R_mo_315770_R3.H1 := by
  intro T p r B
  rw [Nat.dvd_iff_prime_pow_dvd_dvd, Nat.dvd_iff_prime_pow_dvd_dvd _ (p*r+1)]
  refine forall_congr' fun q => forall_congr' fun a => ?_
  apply forall_congr'
  intro hq
  apply forall_congr'
  intro hr
  rw [pow_lcm hq, pow_lcm hq]
  exact or_congr_right' (fun _ => through_lcm hq a _ _ (transfer hr) T)
