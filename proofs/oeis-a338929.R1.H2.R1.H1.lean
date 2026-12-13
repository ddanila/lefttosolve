import OMAReductions.R_oeis_a338929_R1_H2_R1

/-- Both prime quadruples are admissible. Two coprime evaluations
    suffice to rule out every fixed prime divisor. -/
theorem admissible {a : ℕ} (ha : a = 4 ∨ a = 8) {p : ℕ} (hp : Nat.Prime p) :
    ∃ n : ℕ, 0 < n ∧ ¬ p ∣ n * (12*n+1) * (6*n+1) * (a*n+1) := by
  let f := fun n : ℕ => n * (12*n+1) * (6*n+1) * (a*n+1)
  have ex : ∃ t : ℕ, 0 < t ∧ Nat.Coprime (f 1) (f t) := by
    unfold f
    rcases ha with rfl|rfl
    · exact ⟨23,by decide,by decide⟩
    · exact ⟨5,by decide,by decide⟩
  obtain ⟨t,ht,co⟩ := ex
  by_cases d : p ∣ f 1
  · exact ⟨t,ht,fun h => hp.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd d h)⟩
  exact ⟨1,by decide,d⟩

theorem OMA.solution : OMA.R_oeis_a338929_R1_H2_R1.H1 := by
  intro d a _ ha p hp
  let _ : Fact p.Prime := ⟨hp⟩
  have cast (n : ℕ) : ¬ p ∣ n ↔ (n:ZMod p) ≠ 0 :=
    not_congr (ZMod.natCast_eq_zero_iff n p).symm
  by_cases zero : (d:ZMod p) = 0
  · refine ⟨1,(cast _).mpr ?_⟩
    simp [zero]
  obtain ⟨t,_,ht⟩ := admissible ha hp
  have nt := (cast _).mp ht
  push_cast at nt
  let q := ((t:ZMod p)/d).val
  have eq : (d:ZMod p) * q = t := by
    unfold q
    rw [ZMod.natCast_zmod_val,mul_div_cancel₀ _ zero]
  refine ⟨q,(cast _).mpr ?_⟩
  push_cast
  rw [eq]
  intro bad
  apply nt
  conv_lhs => lhs; lhs; lhs; rw [← eq]
  simp only [mul_assoc] at bad ⊢
  rw [bad,mul_zero]
