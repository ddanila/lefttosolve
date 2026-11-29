import CircuitMinors

namespace A398490

private def IntDenseRelation {n : ℕ} (v : Fin n → Fin 3 → ℤ) (gain w : Fin n → ℝ) : Prop :=
  DenseRelation (fun j c => (v j c : ℝ)) gain Finset.univ w

private def MinimalSupport {n : ℕ} (v : Fin n → Fin 3 → ℤ) (gain : Fin n → ℝ) : Prop :=
  ∀ s ⊂ (Finset.univ : Finset (Fin n)), ¬
    ∃ w : Fin n → ℝ, DenseRelation (fun j c => (v j c : ℝ)) gain s w

private theorem abs_coefficients {n : ℕ} (v : Fin n → Fin 3 → ℤ) (gain w : Fin n → ℝ)
    (hw : IntDenseRelation v gain w) (hm : MinimalSupport v gain)
    (z : Fin n → ℤ) (hz : ∀ c, ∑ j, z j * v j c = 0) (hne : ∃ j, z j ≠ 0) :
    IntDenseRelation v gain (fun j => ((z j).natAbs : ℝ)) := by
  obtain ⟨q, hq⟩ := minimal_dense_relation_proportional (fun j c => (v j c : ℝ))
    gain Finset.univ w hw hm (fun j => (z j : ℝ)) (fun c => by exact_mod_cast hz c)
  have hq0 : q ≠ 0 := by
    obtain ⟨j, hj⟩ := hne
    intro h
    have he := hq j (Finset.mem_univ j)
    rw [h, zero_mul] at he
    exact hj (by exact_mod_cast he)
  have hweight (j : Fin n) : ((z j).natAbs : ℝ) = |q| * w j := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, hq j (Finset.mem_univ j),
      abs_mul, abs_of_pos (hw.1 j (Finset.mem_univ j))]
  have hqpos := abs_pos.mpr hq0
  refine ⟨fun j hj => ?_, ?_, ?_⟩
  · dsimp only
    rw [hweight]
    exact mul_pos hqpos (hw.1 j hj)
  · intro c
    simp only [hweight, mul_assoc, ← Finset.mul_sum, hw.2.1 c, mul_zero]
  · simp only [hweight, mul_assoc, ← Finset.mul_sum]
    exact mul_pos hqpos hw.2.2

private theorem first_two_differ {n : ℕ} (v : Fin (n+2) → Fin 3 → ℤ)
    (gain w : Fin (n+2) → ℝ) (hw : IntDenseRelation v gain w) (hm : MinimalSupport v gain) :
    ∃ c, v 0 c ≠ v 1 c := by
  classical
  by_contra! h
  let z : Fin (n+2) → ℝ := fun j => if j = 0 then 1 else if j = 1 then -1 else 0
  have hbal (c : Fin 3) : ∑ j, z j * (v j c : ℝ) = 0 := by
    have hterm (j : Fin (n+2)) : z j * (v j c : ℝ) =
        (if j = 0 then (v 0 c : ℝ) else 0) + (if j = 1 then -(v 1 c : ℝ) else 0) := by
      by_cases h0 : j = 0
      · subst j
        simp [z]
      · by_cases h1 : j = 1
        · subst j
          simp [z]
        · simp [z, h0, h1]
    simp [hterm, Finset.sum_add_distrib, h c]
  have hmass : ∑ j, z j = 0 := by
    have hterm (j : Fin (n+2)) : z j =
        (if j = 0 then (1 : ℝ) else 0) + (if j = 1 then -1 else 0) := by
      by_cases h0 : j = 0
      · subst j
        simp [z]
      · simp [z, h0]
    simp [hterm, Finset.sum_add_distrib]
  have he := minimal_dense_relation_mass_unique (fun j c => (v j c : ℝ)) gain
    Finset.univ w hw hm z hbal hmass 0 (Finset.mem_univ 0)
  simp [z] at he

private theorem singleton_weights (v : Fin 1 → Fin 3 → ℤ) (gain w : Fin 1 → ℝ)
    (hw : IntDenseRelation v gain w) :
    IntDenseRelation v gain (fun _ => 1) := by
  have hp := hw.1 0 (Finset.mem_univ 0)
  refine ⟨fun _ _ => zero_lt_one, ?_, ?_⟩
  · intro c
    have hc := hw.2.1 c
    simp only [Fin.sum_univ_one] at hc ⊢
    exact (mul_eq_zero.mp hc).resolve_left hp.ne' |> fun h => by simp [h]
  · have hc := hw.2.2
    simp only [Fin.sum_univ_one] at hc ⊢
    simpa using pos_of_mul_pos_right hc hp.le

private theorem pair_weights (v : Fin 2 → Fin 3 → ℤ) (gain w : Fin 2 → ℝ)
    (hw : IntDenseRelation v gain w) (hm : MinimalSupport v gain) (hv : ∀ j c, |v j c| ≤ 3) :
    ∃ m : Fin 2 → ℕ, IntDenseRelation v gain (fun j => (m j : ℝ)) ∧ ∀ j, m j ≤ 3 := by
  obtain ⟨r, hr⟩ := first_two_differ v gain w hw hm
  let z : Fin 2 → ℤ := ![v 1 r, -v 0 r]
  have hbalance (c : Fin 3) : ∑ j, z j * v j c = 0 := by
    have h₀ := hw.2.1 r
    have h₁ := hw.2.1 c
    simp only [Fin.sum_univ_two] at h₀ h₁
    have h : (w 0 : ℝ) * ((v 1 r : ℝ) * v 0 c - (v 0 r : ℝ) * v 1 c) = 0 := by
      linear_combination (v 1 r : ℝ)*h₁ - (v 1 c : ℝ)*h₀
    have h' := (mul_eq_zero.mp h).resolve_left (hw.1 0 (Finset.mem_univ 0)).ne'
    simp [Fin.sum_univ_two, z]
    exact_mod_cast h'
  have hnz : ∃ j, z j ≠ 0 := by
    by_contra! h
    have h₀ := h 0
    have h₁ := h 1
    simp [z] at h₀ h₁
    exact hr (h₁.trans h₀.symm)
  refine ⟨fun j => (z j).natAbs, abs_coefficients v gain w hw hm z hbalance hnz, ?_⟩
  intro j
  have h (i : Fin 2) : (v i r).natAbs ≤ 3 := by
    have hi := hv i r
    rw [← Int.natCast_natAbs] at hi
    exact_mod_cast hi
  fin_cases j <;> simp [z, h]

private def cross (x y : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![x 1*y 2-x 2*y 1, x 2*y 0-x 0*y 2, x 0*y 1-x 1*y 0]

private theorem triple_cross_ne_zero (v : Fin 3 → Fin 3 → ℤ) (gain w : Fin 3 → ℝ)
    (hw : IntDenseRelation v gain w) (hm : MinimalSupport v gain) :
    ∃ r c j : Fin 3, cross (fun i => v i r) (fun i => v i c) j ≠ 0 := by
  obtain ⟨r, hr⟩ := first_two_differ v gain w hw hm
  by_contra! h
  let z : Fin 3 → ℝ := fun j => (cross (fun i => v i r) (fun _ => 1) j : ℝ)
  have hmass : ∑ j, z j = 0 := by
    simp [Fin.sum_univ_three, z, cross]
  have hbal (c : Fin 3) : ∑ j, z j * (v j c : ℝ) = 0 := by
    have h0 : (cross (fun i => v i r) (fun i => v i c) 0 : ℝ) = 0 := by exact_mod_cast h r c 0
    have h1 : (cross (fun i => v i r) (fun i => v i c) 1 : ℝ) = 0 := by exact_mod_cast h r c 1
    have h2 : (cross (fun i => v i r) (fun i => v i c) 2 : ℝ) = 0 := by exact_mod_cast h r c 2
    simp [z, cross, Fin.sum_univ_three] at h0 h1 h2 ⊢
    linear_combination -h0-h1-h2
  have he := minimal_dense_relation_mass_unique (fun j c => (v j c : ℝ)) gain Finset.univ w
    hw hm z hbal hmass 2 (Finset.mem_univ 2)
  apply hr
  have he' : (v 0 r : ℝ) - (v 1 r : ℝ) = 0 := by simpa [z, cross] using he
  exact_mod_cast sub_eq_zero.mp he'

private theorem triple_weights (v : Fin 3 → Fin 3 → ℤ) (gain w : Fin 3 → ℝ)
    (hw : IntDenseRelation v gain w) (hm : MinimalSupport v gain) (hv : ∀ j c, |v j c| ≤ 3) :
    ∃ m : Fin 3 → ℕ, IntDenseRelation v gain (fun j => (m j : ℝ)) ∧ ∀ j, m j ≤ 18 := by
  obtain ⟨r, s, i, hi⟩ := triple_cross_ne_zero v gain w hw hm
  let z := cross (fun j => v j r) (fun j => v j s)
  have hbal (c : Fin 3) : ∑ j, z j * v j c = 0 := by
    let x : Fin 3 → ℝ := fun j => v j r
    let y : Fin 3 → ℝ := fun j => v j s
    let t : Fin 3 → ℝ := fun j => v j c
    have hrow (i : Fin 3) :
        w 0 * (v 0 i : ℝ) + w 1 * (v 1 i : ℝ) + w 2 * (v 2 i : ℝ) = 0 := by
      simpa only [Fin.sum_univ_three] using hw.2.1 i
    have hx : w 0*x 0 + w 1*x 1 + w 2*x 2 = 0 := hrow r
    have hy : w 0*y 0 + w 1*y 1 + w 2*y 2 = 0 := hrow s
    have ht : w 0*t 0 + w 1*t 1 + w 2*t 2 = 0 := hrow c
    have h : w 2 * ((x 1*y 2-x 2*y 1)*t 0 + (x 2*y 0-x 0*y 2)*t 1 +
        (x 0*y 1-x 1*y 0)*t 2) = 0 := by
      linear_combination (y 0*t 1-y 1*t 0)*hx + (t 0*x 1-t 1*x 0)*hy +
        (x 0*y 1-x 1*y 0)*ht
    have hd := (mul_eq_zero.mp h).resolve_left (hw.1 2 (Finset.mem_univ 2)).ne'
    have he : ((∑ j, z j * v j c : ℤ) : ℝ) = 0 := by
      push_cast
      simpa [Fin.sum_univ_three, z, cross, x, y, t] using hd
    exact_mod_cast he
  refine ⟨fun j => (z j).natAbs, abs_coefficients v gain w hw hm z hbal ⟨i, hi⟩, ?_⟩
  have hterm (a b c d : Fin 3) :
      |v a r * v b s - v c r * v d s| ≤ 18 := by
    have hp (i j : Fin 3) : |v i r * v j s| ≤ 9 := by
      rw [abs_mul]
      exact mul_le_mul (hv i r) (hv j s) (abs_nonneg _) (by decide)
    have h := abs_add_le (v a r * v b s) (-(v c r * v d s))
    rw [← sub_eq_add_neg, abs_neg] at h
    exact h.trans (add_le_add (hp _ _) (hp _ _))
  intro j
  have h : |z j| ≤ 18 := by
    fin_cases j
    · exact hterm 1 2 2 1
    · exact hterm 2 0 0 2
    · exact hterm 0 1 1 0
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

/-- A minimal dense support of at most three chords has positive integer
weights with total at most 54, or at most six for a pair. -/
theorem small_circuit_weights {n : ℕ} (v : Fin n → Fin 3 → ℤ) (gain w : Fin n → ℝ)
    (hw : DenseRelation (fun j c => (v j c : ℝ)) gain Finset.univ w)
    (hm : ∀ s ⊂ (Finset.univ : Finset (Fin n)), ¬
      ∃ w' : Fin n → ℝ, DenseRelation (fun j c => (v j c : ℝ)) gain s w')
    (hv : ∀ j c, |v j c| ≤ 3) (hn : n ≤ 3) :
    ∃ m : Fin n → ℕ, DenseRelation (fun j c => (v j c : ℝ)) gain Finset.univ
      (fun j => (m j : ℝ)) ∧ ∑ j, m j ≤ if n ≤ 2 then 6 else 54 := by
  interval_cases n
  · simpa using hw.2.2
  · exact ⟨fun _ => 1, by simpa only [IntDenseRelation, Nat.cast_one] using singleton_weights v gain w hw, by decide⟩
  · obtain ⟨m, hm', hb⟩ := pair_weights v gain w hw hm hv
    refine ⟨m, hm', (Finset.sum_le_sum (fun j _ => hb j)).trans ?_⟩
    norm_num
  · obtain ⟨m, hm', hb⟩ := triple_weights v gain w hw hm hv
    refine ⟨m, hm', (Finset.sum_le_sum (fun j _ => hb j)).trans ?_⟩
    norm_num

end A398490
