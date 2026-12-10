import OMAReductions.R_oeis_a254639_R1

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
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a254639_R1.H1 := by
  intro n hn hp
  interval_cases n
  · exact ⟨2, by decide, (r_eq_tighterCount 2).trans (by decide +kernel)⟩
  · exact ⟨1, by decide, (r_eq_tighterCount 1).trans (by decide +kernel)⟩
  · exact ⟨6, by decide, (r_eq_tighterCount 6).trans (by decide +kernel)⟩
  · exact ⟨16, by decide, (r_eq_tighterCount 16).trans (by decide +kernel)⟩
  · exact ⟨27, by decide, (r_eq_tighterCount 27).trans (by decide +kernel)⟩
  · exact ⟨62, by decide, (r_eq_tighterCount 62).trans (by decide +kernel)⟩
  · exact ⟨71, by decide, (r_eq_tighterCount 71).trans (by decide +kernel)⟩
  · exact ⟨92, by decide, (r_eq_tighterCount 92).trans (by decide +kernel)⟩
  · exact ⟨122, by decide, (r_eq_tighterCount 122).trans (by decide +kernel)⟩
  · exact ⟨161, by decide, (r_eq_tighterCount 161).trans (by decide +kernel)⟩
  · exact ⟨176, by decide, (r_eq_tighterCount 176).trans (by decide +kernel)⟩
  · exact ⟨216, by decide, (r_eq_tighterCount 216).trans (by decide +kernel)⟩
  · exact ⟨286, by decide, (r_eq_tighterCount 286).trans (by decide +kernel)⟩
  · exact ⟨386, by decide, (r_eq_tighterCount 386).trans (by decide +kernel)⟩
  · exact ⟨351, by decide, (r_eq_tighterCount 351).trans (by decide +kernel)⟩
  · exact ⟨491, by decide, (r_eq_tighterCount 491).trans (by decide +kernel)⟩
  · exact ⟨577, by decide, (r_eq_tighterCount 577).trans (by decide +kernel)⟩
  · exact ⟨492, by decide, (r_eq_tighterCount 492).trans (by decide +kernel)⟩
  · exact ⟨781, by decide, (r_eq_tighterCount 781).trans (by decide +kernel)⟩
  · exact ⟨866, by decide, (r_eq_tighterCount 866).trans (by decide +kernel)⟩
  · exact ⟨1023, by decide, (r_eq_tighterCount 1023).trans (by decide +kernel)⟩
  · exact ⟨617, by decide, (r_eq_tighterCount 617).trans (by decide +kernel)⟩
  · exact ⟨736, by decide, (r_eq_tighterCount 736).trans (by decide +kernel)⟩
  · exact ⟨1002, by decide, (r_eq_tighterCount 1002).trans (by decide +kernel)⟩
  · exact ⟨1504, by decide, (r_eq_tighterCount 1504).trans (by decide +kernel)⟩
  · exact ⟨1441, by decide, (r_eq_tighterCount 1441).trans (by decide +kernel)⟩
  · exact ⟨1402, by decide, (r_eq_tighterCount 1402).trans (by decide +kernel)⟩
  · exact ⟨1297, by decide, (r_eq_tighterCount 1297).trans (by decide +kernel)⟩
  · exact ⟨1451, by decide, (r_eq_tighterCount 1451).trans (by decide +kernel)⟩
  · exact ⟨1562, by decide, (r_eq_tighterCount 1562).trans (by decide +kernel)⟩
  · exact ⟨1842, by decide, (r_eq_tighterCount 1842).trans (by decide +kernel)⟩
  · exact ⟨2166, by decide, (r_eq_tighterCount 2166).trans (by decide +kernel)⟩
  · exact ⟨1682, by decide, (r_eq_tighterCount 1682).trans (by decide +kernel)⟩
  · exact ⟨1331, by decide, (r_eq_tighterCount 1331).trans (by decide +kernel)⟩
  · exact ⟨2626, by decide, (r_eq_tighterCount 2626).trans (by decide +kernel)⟩
  · exact ⟨2311, by decide, (r_eq_tighterCount 2311).trans (by decide +kernel)⟩
  · exact ⟨2332, by decide, (r_eq_tighterCount 2332).trans (by decide +kernel)⟩
  · exact ⟨2969, by decide, (r_eq_tighterCount 2969).trans (by decide +kernel)⟩
  · exact ⟨3177, by decide, (r_eq_tighterCount 3177).trans (by decide +kernel)⟩
  · exact ⟨2761, by decide, (r_eq_tighterCount 2761).trans (by decide +kernel)⟩
  · exact ⟨2876, by decide, (r_eq_tighterCount 2876).trans (by decide +kernel)⟩
  · exact ⟨3641, by decide, (r_eq_tighterCount 3641).trans (by decide +kernel)⟩
  · exact ⟨3261, by decide, (r_eq_tighterCount 3261).trans (by decide +kernel)⟩
  · exact ⟨3697, by decide, (r_eq_tighterCount 3697).trans (by decide +kernel)⟩
  · exact ⟨3586, by decide, (r_eq_tighterCount 3586).trans (by decide +kernel)⟩
  · exact ⟨4894, by decide, (r_eq_tighterCount 4894).trans (by decide +kernel)⟩
  · exact ⟨3576, by decide, (r_eq_tighterCount 3576).trans (by decide +kernel)⟩
  · exact ⟨3921, by decide, (r_eq_tighterCount 3921).trans (by decide +kernel)⟩
  · exact ⟨4482, by decide, (r_eq_tighterCount 4482).trans (by decide +kernel)⟩
  · exact ⟨4542, by decide, (r_eq_tighterCount 4542).trans (by decide +kernel)⟩
  · exact ⟨5742, by decide, (r_eq_tighterCount 5742).trans (by decide +kernel)⟩
  · exact ⟨6212, by decide, (r_eq_tighterCount 6212).trans (by decide +kernel)⟩
  · exact ⟨5497, by decide, (r_eq_tighterCount 5497).trans (by decide +kernel)⟩
  · exact ⟨5081, by decide, (r_eq_tighterCount 5081).trans (by decide +kernel)⟩
  · exact ⟨5552, by decide, (r_eq_tighterCount 5552).trans (by decide +kernel)⟩
  · exact ⟨5686, by decide, (r_eq_tighterCount 5686).trans (by decide +kernel)⟩
  · exact ⟨5307, by decide, (r_eq_tighterCount 5307).trans (by decide +kernel)⟩
  · exact ⟨5286, by decide, (r_eq_tighterCount 5286).trans (by decide +kernel)⟩
  · exact ⟨4936, by decide, (r_eq_tighterCount 4936).trans (by decide +kernel)⟩
  · exact ⟨7421, by decide, (r_eq_tighterCount 7421).trans (by decide +kernel)⟩
  · exact ⟨7246, by decide, (r_eq_tighterCount 7246).trans (by decide +kernel)⟩
  · exact ⟨6336, by decide, (r_eq_tighterCount 6336).trans (by decide +kernel)⟩
  · exact ⟨7512, by decide, (r_eq_tighterCount 7512).trans (by decide +kernel)⟩
  · exact ⟨9087, by decide, (r_eq_tighterCount 9087).trans (by decide +kernel)⟩
  · exact ⟨8091, by decide, (r_eq_tighterCount 8091).trans (by decide +kernel)⟩
  · exact ⟨7316, by decide, (r_eq_tighterCount 7316).trans (by decide +kernel)⟩
  · exact ⟨6446, by decide, (r_eq_tighterCount 6446).trans (by decide +kernel)⟩
  · exact ⟨7666, by decide, (r_eq_tighterCount 7666).trans (by decide +kernel)⟩
  · exact ⟨9036, by decide, (r_eq_tighterCount 9036).trans (by decide +kernel)⟩
  · exact ⟨9501, by decide, (r_eq_tighterCount 9501).trans (by decide +kernel)⟩
  · exact ⟨8282, by decide, (r_eq_tighterCount 8282).trans (by decide +kernel)⟩
  · exact ⟨8744, by decide, (r_eq_tighterCount 8744).trans (by decide +kernel)⟩
  · exact ⟨10957, by decide, (r_eq_tighterCount 10957).trans (by decide +kernel)⟩
  · exact ⟨9732, by decide, (r_eq_tighterCount 9732).trans (by decide +kernel)⟩
  · exact ⟨11461, by decide, (r_eq_tighterCount 11461).trans (by decide +kernel)⟩
  · exact ⟨9591, by decide, (r_eq_tighterCount 9591).trans (by decide +kernel)⟩
  · exact ⟨9927, by decide, (r_eq_tighterCount 9927).trans (by decide +kernel)⟩
  · exact ⟨11822, by decide, (r_eq_tighterCount 11822).trans (by decide +kernel)⟩
  · exact ⟨10681, by decide, (r_eq_tighterCount 10681).trans (by decide +kernel)⟩
  · exact ⟨11272, by decide, (r_eq_tighterCount 11272).trans (by decide +kernel)⟩
  · exact ⟨11671, by decide, (r_eq_tighterCount 11671).trans (by decide +kernel)⟩
  · exact ⟨10942, by decide, (r_eq_tighterCount 10942).trans (by decide +kernel)⟩
  · exact ⟨13931, by decide, (r_eq_tighterCount 13931).trans (by decide +kernel)⟩
  · exact ⟨13089, by decide, (r_eq_tighterCount 13089).trans (by decide +kernel)⟩
  · exact ⟨12671, by decide, (r_eq_tighterCount 12671).trans (by decide +kernel)⟩
  · exact ⟨13021, by decide, (r_eq_tighterCount 13021).trans (by decide +kernel)⟩
  · exact ⟨13607, by decide, (r_eq_tighterCount 13607).trans (by decide +kernel)⟩
  · exact ⟨14421, by decide, (r_eq_tighterCount 14421).trans (by decide +kernel)⟩
  · exact ⟨14981, by decide, (r_eq_tighterCount 14981).trans (by decide +kernel)⟩
  · exact ⟨16771, by decide, (r_eq_tighterCount 16771).trans (by decide +kernel)⟩
  · exact ⟨13491, by decide, (r_eq_tighterCount 13491).trans (by decide +kernel)⟩
  · exact ⟨13497, by decide, (r_eq_tighterCount 13497).trans (by decide +kernel)⟩
  · exact ⟨19137, by decide, (r_eq_tighterCount 19137).trans (by decide +kernel)⟩
  · exact ⟨15247, by decide, (r_eq_tighterCount 15247).trans (by decide +kernel)⟩
  · exact ⟨17821, by decide, (r_eq_tighterCount 17821).trans (by decide +kernel)⟩
  · exact ⟨16816, by decide, (r_eq_tighterCount 16816).trans (by decide +kernel)⟩
  · exact ⟨15401, by decide, (r_eq_tighterCount 15401).trans (by decide +kernel)⟩
  · exact ⟨16351, by decide, (r_eq_tighterCount 16351).trans (by decide +kernel)⟩
  · exact ⟨15962, by decide, (r_eq_tighterCount 15962).trans (by decide +kernel)⟩
  · exact ⟨20476, by decide, (r_eq_tighterCount 20476).trans (by decide +kernel)⟩

