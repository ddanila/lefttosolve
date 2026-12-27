import OMAReductions.R_oeis_a272615_R1_H2_R1_H1_R1

/-!
The split at 300 retains the diagonal error pointed out by @Stewasev
on the parent (Left to Solve desk note 2806754).
We check both subranges and prove the exact corrected criterion.
-/

open OMA.S_oeis_a272615

theorem OMA.disproof : ¬ OMA.R_oeis_a272615_R1_H2_R1_H1_R1.H2 := by
  intro h
  have bad := (h 301 301 (by decide) le_rfl).mp (by rw [Nat.sub_self]; simp [DigitsDescending])
  simp only [Nat.even_iff] at bad
  omega

namespace BaseFour

theorem lower_false : ¬ OMA.R_oeis_a272615_R1_H2_R1_H1_R1.H1 := by
  intro h
  have bad := (h 1 1 (by decide) le_rfl).mp (by rw [Nat.sub_self]; simp [DigitsDescending])
  simp only [Nat.even_iff] at bad
  omega

private theorem ordered (n : ℕ) :
    DigitsDescending 4 n ↔ (Nat.digits 4 n).Pairwise (· ≤ ·) := by
  unfold DigitsDescending
  rw [List.pairwise_reverse]

/-- Every pair of low one bits gives a base-four digit 3. -/
private theorem block (k r : ℕ) :
    Nat.digits 4 (2 ^ (k * 2 + r) - 1) =
      List.replicate k 3 ++ Nat.digits 4 (2 ^ r - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 0 < 2 ^ (k * 2 + r) := by positivity
    have e : 2 ^ ((k + 1) * 2 + r) - 1 = 3 + 4 * (2 ^ (k * 2 + r) - 1) := by
      rw [show (k + 1) * 2 + r = k * 2 + r + 2 by omega, pow_add]
      norm_num
      omega
    rw [e, Nat.digits_add 4 (by decide) _ _ (by decide) (Or.inl (by decide)),
      ih, List.replicate_succ, List.cons_append]

/-- With b at most 1, the low digit is 3 or 2. A leading 1 above
it is the only possible obstruction. -/
private theorem short (a b : ℕ) (hb : b ≤ 1) :
    DigitsDescending 4 (2 ^ a - 2 ^ b) ↔ Even a ∨ b + 1 = a ∨ b = a := by
  by_cases ha : a ≤ 1
  · rw [ordered, Nat.even_iff]
    interval_cases a <;> interval_cases b <;> decide
  have hd : 1 ≤ 2 ^ b ∧ 2 ^ b ≤ 2 := by interval_cases b <;> decide
  have e : 2 ^ a - 2 ^ b = (4 - 2 ^ b) + 4 * (2 ^ (a - 2) - 1) := by
    have ep : 2 ^ a = 2 ^ (a - 2) * 4 := by
      conv_lhs => rw [show a = (a - 2) + 2 by omega, pow_add]
      rfl
    have hp : 0 < 2 ^ (a - 2) := by positivity
    omega
  rw [ordered, e, Nat.digits_add 4 (by decide) _ _ (by omega) (Or.inl (by omega)),
    List.pairwise_cons, Nat.even_iff]
  let k := (a - 2) / 2
  rcases (show a - 2 = k * 2 + 0 ∨ a - 2 = k * 2 + 1 by omega) with hk | hk
  · rw [hk, block]
    simp only [pow_zero, Nat.sub_self, Nat.digits_zero, List.append_nil]
    refine iff_of_true ⟨?_, List.pairwise_replicate_of_refl⟩ (Or.inl (by omega))
    intro d hd'
    rw [List.mem_replicate] at hd'
    omega
  · rw [hk, block]
    have h1 : Nat.digits 4 (2 ^ 1 - 1) = [1] := by decide
    rw [h1]
    refine iff_of_false (fun h => ?_) (by omega)
    have bad := h.1 1 (by simp)
    omega

private theorem scale (n k : ℕ) :
    DigitsDescending 4 (4 ^ k * n) ↔ DigitsDescending 4 n := by
  by_cases hn : n = 0
  · simp [hn]
  have pos : 0 < n := Nat.pos_of_ne_zero hn
  refine ⟨fun h => ?_, OMA.R_oeis_a272615_R1_H2_R1.DigitsDescending_four_pow_mul n k pos⟩
  rw [ordered, Nat.digits_base_pow_mul (by decide) pos, List.pairwise_append] at h
  exact (ordered _).mpr h.2.1

/-- All failures of the old criterion have a = b odd. -/
theorem corrected {a b : ℕ} (h : b ≤ a) :
    DigitsDescending 4 (2 ^ a - 2 ^ b) ↔ Even a ∨ b = a - 1 ∨ b = a := by
  let k := b / 2
  have e : 2 ^ a - 2 ^ b = 4 ^ k * (2 ^ (a - 2*k) - 2 ^ (b - 2*k)) := by
    rw [Nat.mul_sub, OMA.R_oeis_a272615_R1_H2_R1.four_pow, ← pow_add, ← pow_add,
        show 2*k + (a - 2*k) = a by omega, show 2*k + (b - 2*k) = b by omega]
  rw [e, scale, short _ _ (by omega), Nat.even_iff, Nat.even_iff]
  omega

/-- The diagonal disappears in the range of the original exclusion.
Its ternary branch alone is equivalent to that exclusion. -/
theorem salvage : OMA.R_oeis_a272615_R1_H2_R1.H2 ↔ OMA.R_oeis_a272615_R1.H2 := by
  constructor
  · intro h a b hb hba hge hd
    apply h a b hb hba hge _ hd.1
    rcases (corrected hba).mp hd.2 with he | hpred | rfl
    · exact Or.inl he
    · exact Or.inr hpred
    · rw [Nat.sub_self] at hge
      omega
  · intro h a b hb hba hge he ht
    apply h a b hb hba hge
    refine ⟨ht, (corrected hba).mpr ?_⟩
    exact he.imp_right Or.inl

end BaseFour
