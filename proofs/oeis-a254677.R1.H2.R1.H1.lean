import OMAReductions.R_oeis_a254677_R1_H2_R1

/-!
Use our A254639 R1.H1 triangular inversion with the quadratic summands
of A254677. The case split is from @thread3d (#294248). The witness
agrees with https://oeis.org/A254677/b254677.txt.
-/
namespace OMA.S_oeis_a254677

private theorem indices_le_sqrt (m x y z : ℕ)
    (h : x * (x + 1) / 2 + (2 * y) ^ 2 + z * (3 * z - 1) / 2 = m) :
    x ≤ Nat.sqrt (2 * m) ∧ y ≤ Nat.sqrt m ∧ z ≤ Nat.sqrt m := by
  have hx : x * (x + 1) / 2 ≤ m := by omega
  have hy : (2 * y) ^ 2 ≤ m := by omega
  have hz : z * (3 * z - 1) / 2 ≤ m := by omega
  constructor
  · apply Nat.le_sqrt.mpr
    have hdiv : 2 * (x * (x + 1) / 2) + x * (x + 1) % 2 = x * (x + 1) :=
      Nat.div_add_mod _ _
    by_cases h0 : x = 0
    · simp [h0]
    · have hpos : 1 ≤ x := by omega
      have hrem : x * (x + 1) % 2 < 2 := Nat.mod_lt _ (by decide)
      nlinarith
  constructor
  · apply Nat.le_sqrt.mpr
    nlinarith
  · apply Nat.le_sqrt.mpr
    by_cases h0 : z = 0
    · simp [h0]
    · have hv : z * 2 ≤ 3 * z - 1 := by omega
      apply le_trans _ hz
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left z hv

/-- Truncate the exact statement's ranges using the quadratic summands. -/
theorem r_eq_bounded (m : ℕ) :
    r m =
      ((Finset.range (min m (Nat.sqrt (2 * m)) + 1) ×ˢ
        Finset.range (min m (Nat.sqrt m) + 1) ×ˢ
        Finset.range (min m (Nat.sqrt m) + 1)).filter
        (fun p => p.1 * (p.1 + 1) / 2 +
          (2 * p.2.1) ^ 2 + p.2.2 * (3 * p.2.2 - 1) / 2 = m)).card := by
  unfold r
  congr 1
  ext ⟨x, y, z⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨hx, hy, hz⟩, h⟩
    obtain ⟨hx', hy', hz'⟩ := indices_le_sqrt m x y z h
    exact ⟨⟨by omega, by omega, by omega⟩, h⟩
  · rintro ⟨⟨hx, hy, hz⟩, h⟩
    exact ⟨⟨by omega, by omega, by omega⟩, h⟩

private def triangle (x : ℕ) : ℕ := x * (x + 1) / 2

private def offset (p : ℕ × ℕ) : ℕ :=
  (2 * p.1) ^ 2 + p.2 * (3 * p.2 - 1) / 2

private def candidate (m : ℕ) (p : ℕ × ℕ) : ℕ :=
  Nat.sqrt (2 * (m - offset p))

private theorem candidate_eq {m x : ℕ} {p : ℕ × ℕ}
    (h : triangle x + offset p = m) : candidate m p = x := by
  have ht : m - offset p = triangle x := by omega
  unfold candidate
  rw [ht]
  symm
  apply Nat.eq_sqrt.2
  unfold triangle
  have hd := Nat.div_add_mod (x * (x + 1)) 2
  have hr := Nat.mod_lt (x * (x + 1)) (by decide : 0 < 2)
  by_cases hx : x = 0
  · simp [hx]
  · have hp : 1 ≤ x := by omega
    constructor
    · nlinarith
    · have hle : 2 * (x * (x + 1) / 2) ≤ x * (x + 1) := by omega
      exact hle.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))

/-- Count by two indices, recovering the unique triangular index from the remainder. -/
def boundedPairCount (m : ℕ) : ℕ :=
  let s := Finset.range (min m (Nat.sqrt m) + 1)
  ((s ×ˢ s).filter fun p =>
    candidate m p ≤ min m (Nat.sqrt (2 * m)) ∧ triangle (candidate m p) + offset p = m).card

theorem r_eq_pairCount (m : ℕ) : r m = boundedPairCount m := by
  rw [r_eq_bounded]
  unfold boundedPairCount
  apply Finset.card_bij (fun a _ => a.2)
  · rintro ⟨x, y, z⟩ ha
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha ⊢
    obtain ⟨⟨hx, hy, hz⟩, h⟩ := ha
    have ht : triangle x + offset (y, z) = m := by
      simpa [triangle, offset, Nat.add_assoc] using h
    change (y < _ ∧ z < _) ∧ (candidate m (y, z) ≤ _ ∧ _)
    rw [candidate_eq ht]
    exact ⟨⟨hy, hz⟩, by omega, ht⟩
  · rintro ⟨x, p⟩ ha ⟨x', p'⟩ ha' he
    change p = p' at he
    subst p'
    simp only [Finset.mem_filter] at ha ha'
    have h : triangle x + offset p = m := by
      simpa [triangle, offset, Nat.add_assoc] using ha.2
    have h' : triangle x' + offset p = m := by
      simpa [triangle, offset, Nat.add_assoc] using ha'.2
    rw [← candidate_eq h, ← candidate_eq h']
  · rintro ⟨y, z⟩ hb
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hb ⊢
    obtain ⟨⟨hy, hz⟩, hx, h⟩ := hb
    refine ⟨(candidate m (y, z), y, z), ⟨⟨by omega, hy, hz⟩, ?_⟩, rfl⟩
    simpa [triangle, offset, Nat.add_assoc] using h

private def sumBelow (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumBelow f n + f n

private theorem sumBelow_eq (f : ℕ → ℕ) (n : ℕ) :
    sumBelow f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih => rw [sumBelow, ih, Finset.sum_range_succ]

def fastCount (m : ℕ) : ℕ :=
  let b := min m (Nat.sqrt m) + 1
  sumBelow (fun y => sumBelow (fun z =>
    let p := (y, z)
    let x := candidate m p
    if x ≤ min m (Nat.sqrt (2 * m)) ∧ triangle x + offset p = m then 1 else 0) b) b

theorem r_eq_fastCount (m : ℕ) : r m = fastCount m := by
  rw [r_eq_pairCount]
  unfold boundedPairCount fastCount
  simp only [sumBelow_eq]
  rw [← Finset.sum_product', Finset.sum_boole]
  rfl

end OMA.S_oeis_a254677

open OMA.S_oeis_a254677 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a254677_R1_H2_R1.H1 := by
  intro n _ _ hn
  subst n
  exact ⟨13662, by decide, (r_eq_fastCount 13662).trans (by decide +kernel)⟩
