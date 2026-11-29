import CircuitAngles

namespace A398490

open scoped Real

/-- Primitive rotations in a common squarefree class with fixed prime
orientations and denominator factorizations. -/
structure ChordFamily (ι : Type*) (d : ℕ) where
  a : ι → ℕ
  b : ι → ℕ
  M : ι → ℕ
  angle : ι → ℝ
  e : ι → Fin 4 → ℕ
  root : Fin 4 → ℤ
  positiveM : ∀ j, 0 < M j
  coprime : ∀ j, (a j).Coprime (b j)
  norm : ∀ j, (a j)^2 + d*(b j)^2 = (M j)^2
  factor : ∀ j, (M j : ℤ) = ∏ i, cancellationPrime i ^ e j i
  evenExponent : ∀ j, e j 0 ≤ 1
  root_spec : ∀ i ≠ 0, (∃ j, 0 < e j i) →
    cancellationPrime i ∣ (root i)^2 + d ∧ ¬ cancellationPrime i ∣ 2*root i
  positiveAngle : ∀ j, 0 < angle j
  angle_le : ∀ j, angle j ≤ π
  sine : ∀ j, Real.sin (angle j) = (a j : ℝ) / (M j : ℝ)

namespace ChordFamily

def reindex {ι κ : Type*} {d : ℕ} (P : ChordFamily ι d) (f : κ → ι) :
    ChordFamily κ d where
  a := P.a ∘ f
  b := P.b ∘ f
  M := P.M ∘ f
  angle := P.angle ∘ f
  e := P.e ∘ f
  root := P.root
  positiveM j := P.positiveM (f j)
  coprime j := P.coprime (f j)
  norm j := P.norm (f j)
  factor j := P.factor (f j)
  evenExponent j := P.evenExponent (f j)
  root_spec i hi h := P.root_spec i hi (by
    obtain ⟨j, hj⟩ := h
    exact ⟨f j, hj⟩)
  positiveAngle j := P.positiveAngle (f j)
  angle_le j := P.angle_le (f j)
  sine j := P.sine (f j)

noncomputable def charge {ι : Type*} {d : ℕ} (P : ChordFamily ι d) (j : ι) (i : Fin 4) : ℤ :=
  if i = 0 then 0 else orientedChordCharge (denominatorPrime i) (P.root i)
    (P.a j) (P.b j) (P.M j) (chordConjugate (P.angle j))

theorem abs_charge {ι : Type*} {d : ℕ} (P : ChordFamily ι d) (j : ι) (i : Fin 4) (hi : i ≠ 0) :
    |P.charge j i| = (P.e j i : ℤ) := by
  have h := valuation_denominator i (P.e j)
  rw [← P.factor j] at h
  rw [charge, if_neg hi, orientedChordCharge, valuationCharge, h]
  split <;> split <;> simp

/-- A quadrant sum balances every coordinate of the block's charge vector. -/
theorem charge_balance {d n : ℕ} (P : ChordFamily (Fin n) d) (hd : 0 < d) (q : ℤ)
    (hsum : (∑ j, P.angle j) = (q : ℝ)*π/2) (i : Fin 4) :
    ∑ j, P.charge j i = 0 := by
  by_cases hi : i = 0
  · simp [hi, charge]
  by_cases h : ∃ j, 0 < P.e j i
  · obtain ⟨hr, hs⟩ := P.root_spec i hi h
    have hsin (j : Fin n) : (P.M j : ℝ)*Real.sin (P.angle j) = P.a j := by
      rw [mul_comm]
      exact (eq_div_iff (by exact_mod_cast (P.positiveM j).ne')).mp (P.sine j)
    have hcos (j : Fin n) : (P.M j : ℝ)*Real.cos (P.angle j) =
        (if P.angle j ≤ π/2 then (P.b j : ℝ) else -(P.b j : ℝ))*Real.sqrt (d : ℝ) :=
      primitive_chord_cos (P.positiveM j) (P.positiveAngle j).le (P.angle_le j) (P.norm j) (P.sine j)
    have hb := quadrant_block_balance hd (denominator_prime i) (P.root i)
      (by simpa only [prime_cast] using hr) (by simpa only [prime_cast] using hs)
      P.a P.b P.M P.angle q (fun j => (P.positiveM j).ne') P.coprime P.norm hsum hsin hcos
    have he (j : Fin n) : P.charge j i =
        if P.angle j ≤ π/2 then valuationCharge (denominatorPrime i) (P.root i) (P.a j) (P.b j) (P.M j)
        else -valuationCharge (denominatorPrime i) (P.root i) (P.a j) (P.b j) (P.M j) := by
      by_cases hj : P.angle j ≤ π/2
      · simp [charge, hi, orientedChordCharge, chordConjugate, hj, not_lt_of_ge hj]
      · simp [charge, hi, orientedChordCharge, chordConjugate, hj, lt_of_not_ge hj]
    simpa only [he] using hb
  · apply Finset.sum_eq_zero
    intro j _
    have he : P.e j i = 0 := Nat.eq_zero_of_not_pos (fun hj => h ⟨j, hj⟩)
    have hz := P.abs_charge j i hi
    rw [he, Nat.cast_zero, abs_eq_zero] at hz
    exact hz

/-- Repeated chord indices realize an integer circuit's weighted sum and mass. -/
theorem weighted_angles {ι : Type*} {d : ℕ} [Fintype ι]
    (P : ChordFamily ι d) (hd : Squarefree d) (hd1 : d ≠ 1) (m : ι → ℕ)
    (hzero : ∀ i, ∑ j, (m j : ℤ) * P.charge j i = 0) :
    (∃ q : ℤ, (∑ j, (m j : ℝ) * P.angle j) = (q : ℝ)*π/2 ∧
      q % 2 = (↑(∑ j, m j) : ℤ) % 2) ∨
      (d = 3 ∧ ∃ q : ℤ, (∑ j, (m j : ℝ) * P.angle j) = (q : ℝ)*π/6) := by
  classical
  let J := Σ j : ι, Fin (m j)
  let Q := P.reindex (fun j : J => j.1)
  have hs : (∑ j : J, Q.angle j) = ∑ j, (m j : ℝ) * P.angle j := by
    rw [Fintype.sum_sigma]
    simp [Q, reindex, nsmul_eq_mul]
  have hc (i : Fin 4) (hi : i ≠ 0) : ∑ j : J, orientedChordCharge (denominatorPrime i) (Q.root i)
      (Q.a j) (Q.b j) (Q.M j) (chordConjugate (Q.angle j)) = 0 := by
    rw [Fintype.sum_sigma]
    simpa [Q, reindex, nsmul_eq_mul, charge, hi] using hzero i
  have h := balanced_chord_sum_angles hd hd1 (Finset.univ : Finset J)
    Q.a Q.b Q.M Q.angle Q.e Q.root
    (fun i hi h => Q.root_spec i hi (by obtain ⟨j, _, hj⟩ := h; exact ⟨j, hj⟩))
    (fun j _ => Q.positiveM j) (fun j _ => Q.coprime j) (fun j _ => Q.norm j)
    (fun j _ => Q.evenExponent j) (fun j _ => Q.factor j) (fun j _ => (Q.positiveAngle j).le)
    (fun j _ => Q.angle_le j) (fun j _ => Q.sine j) hc
  have hcard : Fintype.card J = ∑ j, m j := by
    dsimp [J]
    simp
  simpa only [hs, Finset.card_univ, hcard] using h

/-- An integer combination of chord charges is realized by repeating
each rotation or its conjugate. A nonzero combination gives a short norm. -/
theorem norm_of_integer_combination {ι : Type*} {d : ℕ} [Fintype ι]
    (P : ChordFamily ι d) (hd : Squarefree d) (c : ι → ℤ) (C : Fin 4 → ℤ)
    (hC : ∀ i, ∑ j, c j * P.charge j i = C i) (hnz : ∃ i, C i ≠ 0) :
    ∃ x y : ℕ, 0 < y ∧ x^2 + d*y^2 = (2 * ∏ i, denominatorPrime i ^ (C i).natAbs)^2 := by
  classical
  let J := Σ j : ι, Fin (c j).natAbs
  let Q := P.reindex (fun j : J => j.1)
  let orient (j : ι) : Bool := if c j < 0 then !(chordConjugate (P.angle j))
    else chordConjugate (P.angle j)
  have hc0 : C 0 = 0 := by simpa [charge] using (hC 0).symm
  have hc (i : Fin 4) (hi : i ≠ 0) :
      C i = ∑ j : J, orientedChordCharge (denominatorPrime i) (Q.root i)
        (Q.a j) (Q.b j) (Q.M j) (orient j.1) := by
    rw [Fintype.sum_sigma]
    rw [← hC i]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Q,
      reindex, Function.comp_apply, charge, if_neg hi]
    by_cases hneg : c j < 0
    · have hcast : ((c j).natAbs : ℤ) = -(c j) := by rw [Int.natCast_natAbs, abs_of_neg hneg]
      rw [hcast]
      simp only [orient, if_pos hneg, orientedChordCharge]
      cases chordConjugate (P.angle j) <;> simp
    · have hcast : ((c j).natAbs : ℤ) = c j := by
        rw [Int.natCast_natAbs, abs_of_nonneg (le_of_not_gt hneg)]
      rw [hcast]
      simp only [orient, if_neg hneg]
  obtain ⟨x, y, _, hy, hnorm, _, _⟩ := norm_of_oriented_charges hd (Finset.univ : Finset J)
    Q.a Q.b Q.M (fun j => orient j.1) Q.e Q.root
    (fun i hi h => Q.root_spec i hi (by obtain ⟨j, _, hj⟩ := h; exact ⟨j, hj⟩))
    (fun j _ => (Q.positiveM j).ne') (fun j _ => Q.coprime j)
    (fun j _ => Q.norm j) (fun j _ => Q.evenExponent j) (fun j _ => Q.factor j) C hc hc0
  refine ⟨x.natAbs, y.natAbs, Int.natAbs_pos.mpr (hy hnz), ?_⟩
  simpa only [Int.natAbs_add_of_nonneg (sq_nonneg x)
      (mul_nonneg (Int.natCast_nonneg d) (sq_nonneg y)), Int.natAbs_pow, Int.natAbs_mul,
      Int.natAbs_natCast, show (2 : ℤ).natAbs = 2 by decide]
    using congrArg Int.natAbs hnorm

end ChordFamily

end A398490
