import Mathlib

namespace CommonRestart

private lemma pair_dvd {a b k : ℕ} (ha : 0 < a) (lt : a < b) (le : b ≤ k) :
    a * b ∣ k.factorial := by
  apply dvd_trans _ (Nat.factorial_dvd_factorial le)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  rw [Nat.factorial_succ,mul_comm a]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_factorial ha (by omega))

private lemma composite_dvd {k : ℕ} (hk : 3 ≤ k) (np : ¬ (k+2).Prime) :
    k+2 ∣ k.factorial := by
  obtain ⟨a,b,la,lb,e⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ k+2)).mp np
  wlog ab : a ≤ b generalizing a b
  · exact this b a lb la (by rwa [mul_comm]) (by omega)
  have ha : 2 ≤ a := by
    by_contra! h
    interval_cases a <;> simp_all
  rw [← e]
  rcases ab.eq_or_lt with rfl|lt
  · have hb : 3 ≤ a := by
      by_contra! h
      interval_cases a; omega
    exact dvd_trans (Nat.mul_dvd_mul_left a (dvd_mul_left a 2))
      (pair_dvd (by omega) (by omega) (by nlinarith))
  · exact pair_dvd (by omega) lt (by nlinarith)

theorem barrier {k S : ℕ} (hk : 3 ≤ k) (sum : 2*S = k*(k+1)) :
    S + (k+1) ∣ k.factorial * (k+1) ↔ ¬ (k+2).Prime := by
  rw [← Nat.mul_dvd_mul_iff_left (by decide : 0 < 2),
      show 2*(S+(k+1)) = (k+2)*(k+1) by nlinarith,
      ← mul_assoc, Nat.mul_dvd_mul_iff_right (by omega : 0 < k+1)]
  constructor
  · intro d hp
    rcases hp.dvd_mul.mp d with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · have := hp.dvd_factorial.mp h
      omega
  · exact fun np => dvd_mul_of_dvd_right (composite_dvd hk np) _

/-- A fresh admissible extension close to the first unused integer. -/
theorem short_jump {k S : ℕ} (hk : 23 ≤ k) (sum : 2*S = k*(k+1)) :
    ∃ x : ℕ, k < x ∧ x ≤ k+1+2*Nat.sqrt (k+2) ∧ S+x ∣ k.factorial*x := by
  let r := Nat.sqrt (k+2)
  have low : r*r ≤ k+2 := Nat.sqrt_le _
  have high : k+2 < (r+1)*(r+1) := Nat.lt_succ_sqrt _
  have hr : 5 ≤ r := by nlinarith
  obtain ⟨t,a,ht,ht',ea⟩ : ∃ t a : ℕ, t ≤ r ∧ r ≤ t+1 ∧ 2*a=k+2+t := by
    refine ⟨r - (k+2+r)%2, (k+2+r)/2, ?_, ?_, ?_⟩ <;> omega
  let b := k+2-t
  have tr : t*t ≤ r*r := Nat.mul_self_le_mul_self ht
  have kr : 3*r < k+2 := by nlinarith
  have eb : b+t = k+2 := by unfold b; omega
  have div : a*b ∣ k.factorial := pair_dvd (by omega) (by omega) (by omega)
  have eq : 2*(a*b)+t*t = (k+2)*(k+2) := by
    rw [← mul_assoc,ea,show k+2+t=b+t+t by omega,← eb]
    ring
  have upper : k+2 ≤ t*t+4*r := by
    have := Nat.mul_self_le_mul_self ht'
    nlinarith
  have lo : S+k < a*b := by nlinarith
  have hi : a*b ≤ S+k+1+2*r := by nlinarith
  refine ⟨a*b-S,by omega,by omega,?_⟩
  rw [Nat.add_sub_of_le (show S ≤ a*b by nlinarith)]
  exact dvd_mul_of_dvd_left div _

#print axioms barrier
#print axioms short_jump
end CommonRestart
