import OMAReductions.R_oeis_a254639_R1_H2_R1

/-!
Adapt the counting identity from our R1.H1 proof to the count 101
isolated by @thread3d in PR #294248. The witness agrees with Zhi-Wei
Sun’s table at https://oeis.org/A254639/b254639.txt.
-/

namespace OMA.S_oeis_a254639

private theorem indices_le_sqrt (m x y z : ℕ)
    (h : x * (x + 1) / 2 + y * (3 * y + 2) + z * (3 * z - 2) = m) :
    x ≤ Nat.sqrt (2 * m) ∧ y ≤ Nat.sqrt m ∧ z ≤ Nat.sqrt m := by
  have hx : x * (x + 1) / 2 ≤ m := by omega
  have hy : y * (3 * y + 2) ≤ m := by omega
  have hz : z * (3 * z - 2) ≤ m := by omega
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
    · have hv : z ≤ 3 * z - 2 := by omega
      exact (Nat.mul_le_mul_left z hv).trans hz

/-- Truncate the exact statement's ranges using the quadratic summands. -/
theorem r_eq_bounded (m : ℕ) :
    r m =
      ((Finset.range (min m (Nat.sqrt (2 * m)) + 1) ×ˢ
        Finset.range (min m (Nat.sqrt m) + 1) ×ˢ
        Finset.range (min m (Nat.sqrt m) + 1)).filter
        (fun p => p.1 * (p.1 + 1) / 2 +
          p.2.1 * (3 * p.2.1 + 2) + p.2.2 * (3 * p.2.2 - 2) = m)).card := by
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
  p.1 * (3 * p.1 + 2) + p.2 * (3 * p.2 - 2)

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

private def admissible (m : ℕ) (p : ℕ × ℕ) : Prop :=
  candidate m p ≤ min m (Nat.sqrt (2 * m)) ∧ triangle (candidate m p) + offset p = m

private instance (m : ℕ) (p : ℕ × ℕ) : Decidable (admissible m p) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem tighter_range {m y z : ℕ} (h : admissible m (y,z)) :
    y ≤ Nat.sqrt (m / 3) ∧ z ≤ Nat.sqrt (m / 3) + 1 := by
  have he := h.2
  simp only [offset] at he
  have hy : 3 * (y * y) ≤ y * (3 * y + 2) := by nlinarith
  have hm : 3 * (y * y) ≤ m := by omega
  constructor
  · exact Nat.le_sqrt.mpr (by omega)
  · by_cases hz : z = 0
    · simp [hz]
    · have hzs : z - 1 + 1 = z := by omega
      generalize hq : z - 1 = q at hzs
      have hsub : 3*z-2 = 3*q+1 := by omega
      have hle : 3*(q*q) ≤ z*(3*z-2) := by rw [hsub, ← hzs]; nlinarith
      have hmq : 3*(q*q) ≤ m := by omega
      have hqs : q ≤ Nat.sqrt (m/3) := Nat.le_sqrt.mpr (by omega)
      omega

def tighterCount (m : ℕ) : ℕ :=
  let b := min (min m (Nat.sqrt m)) (Nat.sqrt (m / 3))
  let c := min (min m (Nat.sqrt m)) (Nat.sqrt (m / 3) + 1)
  sumBelow (fun y => sumBelow (fun z => if admissible m (y,z) then 1 else 0) (c+1)) (b+1)

theorem r_eq_tighterCount (m : ℕ) : r m = tighterCount m := by
  rw [r_eq_pairCount]
  unfold tighterCount boundedPairCount
  simp only [sumBelow_eq]
  rw [← Finset.sum_product', Finset.sum_boole]
  congr 1
  ext ⟨y,z⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  change (_ ∧ _) ∧ admissible m (y,z) ↔ (_ ∧ _) ∧ admissible m (y,z)
  constructor
  · rintro ⟨⟨hy,hz⟩, h⟩
    obtain ⟨hy',hz'⟩ := tighter_range h
    exact ⟨⟨by omega, by omega⟩, h⟩
  · rintro ⟨⟨hy,hz⟩, h⟩
    exact ⟨⟨by omega, by omega⟩, h⟩

end OMA.S_oeis_a254639

open OMA.S_oeis_a254639 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a254639_R1_H2_R1.H1 := by
  intro n _ _ hn
  subst n
  exact ⟨17572, by decide, (r_eq_tighterCount 17572).trans (by decide +kernel)⟩
