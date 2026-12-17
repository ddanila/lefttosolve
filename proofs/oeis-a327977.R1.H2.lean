import OMAReductions.R_oeis_a327977_R1

-- The finite branching approach is due to @perturbedmuffin.
-- @para1lel formulated this fiber bound in PR #255439.
open OMA.S_oeis_a327977

theorem OMA.solution : OMA.R_oeis_a327977_R1.H2 := by
  intro n h
  have hn : n ≠ 0 := by
    rintro rfl
    simp [arithmeticDerivative] at h
  have h1 : n ≠ 1 := by
    rintro rfl
    simp [arithmeticDerivative] at h
  have hc : ¬ n.Prime := by
    intro hp
    simp [arithmeticDerivative, hp.primeFactors, hp.factorization_self,
      Nat.div_self hp.pos] at h
  have p := Nat.minFac_prime h1
  have he := p.factorization_pos_of_dvd hn n.minFac_dvd
  have hq : n / n.minFac ≤ arithmeticDerivative n := by
    calc
      _ ≤ n.factorization n.minFac * (n / n.minFac) := Nat.le_mul_of_pos_left _ he
      _ ≤ _ := Finset.single_le_sum (f := fun q => n.factorization q * (n / q))
        (fun _ _ => Nat.zero_le _) (Nat.mem_primeFactors.mpr ⟨p, n.minFac_dvd, hn⟩)
  rw [sq]
  calc
    n = n.minFac * (n / n.minFac) := (Nat.mul_div_cancel' n.minFac_dvd).symm
    _ ≤ _ := Nat.mul_le_mul ((Nat.minFac_le_div (Nat.pos_of_ne_zero hn) hc).trans hq) hq
