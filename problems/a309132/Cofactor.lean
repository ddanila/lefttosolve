import Mathlib

namespace A309132

/-- At each prime the joint cofactor conditions impose a quadratic lower bound. -/
theorem cofactor_ge {p m : ℕ} (hp : p.Prime) (hm : 1 < m)
    (hc : (p-1) ∣ m-1) (hg : p ∣ m-1) :
    p*(p-1)+1 ≤ m := by
  have hcop : p.Coprime (p-1) := by
    rw [← Nat.sub_add_cancel (show 1 ≤ p from hp.pos)]
    simp
  have hd := hcop.mul_dvd_of_dvd_of_dvd hg hc
  have hle := Nat.le_of_dvd (show 0 < m-1 by omega) hd
  omega

/-- The two cofactor conditions cannot both hold at the largest of
two or three distinct prime factors. -/
theorem small_support (s : Finset ℕ) (hlo : 1 < s.card) (hhi : s.card ≤ 3)
    (hp : ∀ p ∈ s, p.Prime)
    (hc : ∀ p ∈ s, (p-1) ∣ (∏ q ∈ s.erase p, q)-1) :
    ∃ p ∈ s, ¬ p ∣ (∏ q ∈ s.erase p, q)-1 := by
  classical
  have hs : s.Nonempty := Finset.card_pos.mp (by omega)
  let p := s.max' hs
  have hpm : p ∈ s := Finset.max'_mem s hs
  let t := s.erase p
  have htcard : 0 < t.card ∧ t.card ≤ 2 := by
    have h := Finset.card_erase_of_mem hpm
    dsimp [t]
    omega
  have hlt : ∀ q ∈ t, q < p := by
    intro q hq
    have h := Finset.mem_erase.mp hq
    exact lt_of_le_of_ne (Finset.le_max' s q h.2) h.1
  have hq : ∀ q ∈ t, 2 ≤ q :=
    fun q h => (hp q (Finset.mem_of_mem_erase h)).two_le
  have hb : 1 < ∏ q ∈ t, q ∧ (∏ q ∈ t, q) ≤ (p-1)^2 := by
    by_cases h : t.card = 1
    · obtain ⟨q, ht⟩ := Finset.card_eq_one.mp h
      have hq' := hq q (by simp [ht])
      have hl := hlt q (by simp [ht])
      rw [ht, Finset.prod_singleton]
      have hpp := (hp p hpm).two_le
      constructor
      · omega
      · calc
          q ≤ p-1 := by omega
          _ ≤ (p-1)^2 := by
            rw [pow_two]
            exact Nat.le_mul_of_pos_right _ (by omega)
    · obtain ⟨q, r, hqr, ht⟩ := Finset.card_eq_two.mp (show t.card = 2 by omega)
      have hq' := hq q (by simp [ht])
      have hr' := hq r (by simp [ht])
      have hql := hlt q (by simp [ht])
      have hrl := hlt r (by simp [ht])
      rw [ht, Finset.prod_insert (by simpa using hqr), Finset.prod_singleton, pow_two]
      exact ⟨by nlinarith, Nat.mul_le_mul (by omega) (by omega)⟩
  refine ⟨p, hpm, fun hg => ?_⟩
  have hlow := cofactor_ge (hp p hpm) hb.1 (hc p hpm) hg
  have hstrict : (p-1)^2 < p*(p-1) := by
    rw [pow_two]
    have hpp := (hp p hpm).two_le
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact (not_lt_of_ge hb.2) (lt_of_lt_of_le hstrict (by omega))

#print axioms small_support

end A309132
