import OMAReductions.R_oeis_a005479_R1_H2_R2

open OMA.S_oeis_a005479 OMA.R_oeis_a005479_R1_H2_R2

private def doubling : ℕ → ℤ
  | 0 => 3
  | j + 1 => doubling j ^ 2 - 2

private theorem doubling_spec (j : ℕ) : (lucas (2 ^ (j + 1)) : ℤ) = doubling j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have even : Even (2 ^ (j+1)) := ⟨2^j, by rw [pow_succ]; omega⟩
    simpa [pow_succ' 2 (j+1), doubling, ih, even.neg_one_pow, pow_two, lucas] using
      lucas_add_two_mul 0 (2^(j+1))


private theorem checked : ∀ j : Fin 10, 5 ≤ j.val →
    let factor : ℕ := [1087, 127, 119809, 34303, 21503].getD (j.val - 5) 1
    1 < factor ∧ (factor : ℤ) < doubling (j.val - 1) ∧
    (factor : ℤ) ∣ doubling (j.val - 1) := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a005479_R1_H2_R2.H1 := by
  intro j hj h9 hp
  have h := doubling_spec (j-1)
  rw [show j-1+1=j by omega] at h
  obtain ⟨hl,hu,hd⟩ := checked ⟨j,by omega⟩ hj
  rw [← h] at hu hd
  exact Nat.not_prime_of_dvd_of_lt (by exact_mod_cast hd) hl (by exact_mod_cast hu) hp
