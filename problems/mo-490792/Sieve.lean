import Mathlib

namespace Leyland

def F (n : ℕ) := n^6 + 6^n

lemma base (B r : ℕ) (hr : r = 7 ∨ r = 35) :
    ∃ a : ℕ, B < a ∧ a % 42 = r ∧ ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ B → p ∣ a := by
  induction B with
  | zero =>
    exact ⟨r, by omega, by omega, fun p _ _ _ => by omega⟩
  | succ B ih =>
    obtain ⟨a,ha,ar,d⟩ := ih
    let m := if (B+1).Prime ∧ 5 ≤ B+1 then B+1 else 5
    have hm : 5 ≤ m := by unfold m; split <;> omega
    have mp : m.Prime := by unfold m; split; exact (by tauto); decide
    have odd := mp.eq_two_or_odd
    have three : ¬ 3 ∣ m := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) mp).mp h
      omega
    have sq : m^2 % 6 = 1 := by
      have h : m % 6 = 1 ∨ m % 6 = 5 := by
        omega
      rw [Nat.pow_mod]
      rcases h with h|h <;> rw [h]
    refine ⟨a*m^2, by nlinarith [show 2 ≤ m^2 by nlinarith], ?_, ?_⟩
    · rw [Nat.mul_mod,ar]
      have h := Nat.mod_add_div (m^2) 6
      have h' := Nat.mod_add_div (m^2) 42
      rcases hr with rfl|rfl <;> omega
    · intro p hp h5 hb
      by_cases h : p ≤ B
      · exact dvd_mul_of_dvd_left (d p hp h5 h) _
      have e : m = p := by unfold m; rw [show B+1 = p by omega,if_pos ⟨hp,h5⟩]
      rw [e]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _

lemma composite (a : ℕ) (ha : 1 < a) (h7 : 7 ∣ a) : ¬ (F (a^7)).Prime := by
  obtain ⟨k,hk⟩ := dvd_pow h7 (by decide : 7 ≠ 0)
  have e : F (a^7) = (a^6)^7 + (6^k)^7 := by
    unfold F
    congr 1
    · rw [← pow_mul, ← pow_mul, Nat.mul_comm 7 6]
    · rw [← pow_mul,hk,Nat.mul_comm 7 k]
  rw [e]
  intro hp
  have div := Odd.nat_add_dvd_pow_add_pow (a^6) (6^k) (by decide : Odd 7)
  have a6 : 1 < a^6 := one_lt_pow₀ ha (by decide)
  have big : a^6 < (a^6)^7 := by
    simpa using pow_lt_pow_right₀ a6 (by decide : 1 < (7 : ℕ))
  have small : 6^k ≤ (6^k)^7 := Nat.le_self_pow (by decide) _
  have lt := Nat.add_lt_add_of_lt_of_le big small
  rcases hp.eq_one_or_self_of_dvd _ div with h|h
  · exact (ne_of_gt (lt_of_lt_of_le a6 (Nat.le_add_right _ _))) h
  exact (ne_of_lt lt) h

theorem escape (B r : ℕ) (hr : r = 7 ∨ r = 35) :
    ∃ n : ℕ, B < n ∧ n % 42 = r ∧ ¬ (F n).Prime ∧
      ∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ F n := by
  obtain ⟨a,ha,ar,d⟩ := base B r hr
  have h7 : 7 ∣ a := by omega
  have h2 : ¬ 2 ∣ a := by omega
  have h3 : ¬ 3 ∣ a := by omega
  refine ⟨a^7, lt_of_lt_of_le ha (Nat.le_self_pow (by decide) _), ?_,
    composite a (by omega) h7, ?_⟩
  · rw [Nat.pow_mod, ar]
    rcases hr with rfl|rfl <;> decide
  intro p hp le div
  unfold F at div
  by_cases h : 5 ≤ p
  · have u : p ∣ (a^7)^6 := dvd_pow (dvd_pow (d p hp h le) (by decide)) (by decide)
    have v := hp.dvd_of_dvd_pow ((Nat.dvd_add_right u).mp div)
    have w : p = 2 ∨ p = 3 := by
      rcases hp.dvd_mul.mp (show p ∣ 2*3 from v) with e|e
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp e)
      exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp e)
    omega
  have p23 : p = 2 ∨ p = 3 := by interval_cases p <;> norm_num at *
  have v : p ∣ 6 := by rcases p23 with rfl|rfl <;> decide
  have u := hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow
    ((Nat.dvd_add_left (dvd_pow v (pow_ne_zero 7 (by omega) : a^7 ≠ 0))).mp div))
  rcases p23 with rfl|rfl <;> contradiction

#print axioms escape
end Leyland
