import Mathlib

namespace A085758

private theorem scale_totient_172 {z : ℕ} (h2 : 2 ∣ z) (h43 : 43 ∣ z) :
    (172 * z).totient = 172 * z.totient := by
  have p2 : Nat.Prime 2 := by norm_num
  have p43 : Nat.Prime 43 := by norm_num
  have eq : 172 * z = 2 * (2 * (43 * z)) := by ring
  rw [eq, Nat.totient_mul_of_prime_of_dvd p2 (dvd_mul_right 2 _),
    Nat.totient_mul_of_prime_of_dvd p2 (dvd_mul_of_dvd_right h2 _),
    Nat.totient_mul_of_prime_of_dvd p43 h43]
  ring

/-- If the extra powers at 2 and 43 are available, a unique totient
preimage must also be divisible by 173 squared. -/
theorem switch_173 {x : ℕ} (hx : 0 < x) (h8 : 8 ∣ x) (h43 : 43^2 ∣ x)
    (h173 : ¬ 173^2 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y.totient = x.totient ∧ y ≠ x := by
  have p173 : Nat.Prime 173 := by norm_num
  have hd : 172 ∣ x := dvd_trans (show 172 ∣ 14792 from ⟨86, rfl⟩)
    ((by decide : Nat.Coprime 8 (43^2)).mul_dvd_of_dvd_of_dvd h8 h43)
  obtain ⟨z, rfl⟩ := hd
  have hz : 0 < z := by omega
  have hz2 : 2 ∣ z := by omega
  have hz43 : 43 ∣ z := by omega
  clear h8 h43 hx
  by_cases h : 173 ∣ z
  · clear hz2 hz43
    obtain ⟨t, rfl⟩ := h
    have ht : 0 < t := Nat.pos_of_mul_pos_left hz
    have hnt : ¬ 173 ∣ t := by
      intro hd
      obtain ⟨u, rfl⟩ := hd
      apply h173
      exact ⟨172 * u, by ring⟩
    clear h173 hz
    have ht43 : 43 ∣ 172 * t := dvd_mul_of_dvd_left ⟨4, rfl⟩ t
    have hnt' : ¬ 173 ∣ 172 * t := by
      intro hd
      exact hnt ((p173.dvd_mul.mp hd).resolve_left (by norm_num))
    refine ⟨172 * (172 * t), by positivity, ?_, by omega⟩
    have heq : 172 * (173 * t) = 173 * (172 * t) := by ring
    rw [heq, Nat.totient_mul_of_prime_of_not_dvd p173 hnt']
    -- Scaling by 172 only needs one factor of 2 in the cofactor.
    rw [scale_totient_172 (show 2 ∣ 172 * t from dvd_mul_of_dvd_left ⟨86, rfl⟩ t) ht43]
  · clear h173
    refine ⟨173 * z, by positivity, ?_, by omega⟩
    rw [Nat.totient_mul_of_prime_of_not_dvd p173 h, scale_totient_172 hz2 hz43]

#print axioms switch_173

end A085758
