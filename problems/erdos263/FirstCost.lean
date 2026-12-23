import SevenTest

/-! A single monic relation forbids cancellation at its first step. -/
namespace FirstCost263
open Finset Filter HistoryPrimes263 Joint263 HankelOrbit263 OriginContrast263

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem content (i : ℕ) : Nat.gcd (X g u i) (X g u (i+1)) = G g i := by
  have cp : (u i).Coprime (g i*u (i+1)) := by
    apply Nat.eq_one_of_dvd_one
    let a := Nat.gcd (u i) (g i*u (i+1))
    have l : a ∣ u i := Nat.gcd_dvd_left _ _
    have r : a ∣ g i*u (i+1) := Nat.gcd_dvd_right _ _
    have t : a ∣ v i := (Nat.dvd_add_left r).mp
      ((h.move i).2.1 ▸ dvd_mul_of_dvd_right l (b i))
    exact (Nat.dvd_gcd l t).trans (show (u i).gcd (v i) ∣ 1 by rw [(h.data i).1.gcd_eq_one])
  unfold X G
  rw [prod_range_succ,mul_assoc,Nat.gcd_mul_left,cp.gcd_eq_one,mul_one]

theorem recovered (i : ℕ) :
    Nat.gcd (X g u (i+1)) (X g u (i+2)) / Nat.gcd (X g u i) (X g u (i+1)) = g i := by
  rw [content h (i+1),content h i]
  have e : G g (i+1) = G g i*g i := prod_range_succ _ _
  rw [e,Nat.mul_div_cancel_left _ (gp h i)]

theorem monic {i : ℕ} (div : G g (i+1) ∣ X g u i) : g i = 1 := by
  have d := Nat.dvd_gcd div (show G g (i+1) ∣ X g u (i+1) from dvd_mul_right _ _)
  rw [content h i] at d
  have e : G g (i+1) = G g i*g i := prod_range_succ _ _
  rw [e] at d
  have t := Nat.le_of_dvd (gp h i) d
  have l := Nat.le_of_mul_le_mul_left (t.trans (mul_one _).symm.le) (gp h i)
  exact le_antisymm l (h.move i).1

theorem silent {i : ℕ} (eq : left (X g u) i = right (X g u) i) : g i = 1 := by
  have dv (j : ℕ) (l : 1 ≤ j) : G g (i+1) ∣ X g u (i+j) := by
    have e : G g (i+1) ∣ G g (i+j) := prod_dvd_prod_of_subset _ _ g
      (range_mono (by omega))
    exact dvd_mul_of_dvd_left e _
  apply monic h
  unfold left right at eq
  have a := dvd_add (dv 24 (by decide)) (dvd_mul_of_dvd_right (dv 13 (by decide)) 2)
  apply (Nat.dvd_add_right a).mp
  rw [← eq]
  exact dvd_add (dvd_add (dv 25 (by decide)) (dvd_mul_of_dvd_right (dv 12 (by decide)) _))
    (dv 1 (by decide))

theorem account (N : ℕ) :
    (∏ i ∈ (range N).filter (fun i => left (X g u) i ≠ right (X g u) i), g i) = G g N := by
  rw [prod_filter]
  apply prod_congr rfl
  intro i _
  split
  · rfl
  · next e => exact (silent h (not_not.mp e)).symm

#print axioms content
#print axioms recovered
#print axioms monic
#print axioms silent
#print axioms account
end FirstCost263
