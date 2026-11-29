import BlockAngles

namespace A398490

open scoped Real
open OMA.S_oeis_a398490

/-- Group the primitive chords by squarefree class and apply the phase
relation to the resulting block half-angle sums. -/
theorem chord_partition_quadrants {k : ℕ} (d a b M : Fin k → ℕ) (θ : Fin k → ℝ)
    (hd : ∀ j, Squarefree (d j)) (hM : ∀ j, 0 < M j)
    (hnorm : ∀ j, (a j)^2 + d j * (b j)^2 = (M j)^2)
    (hθ : ∀ j, 0 ≤ θ j) (hsum : ∑ j, θ j = π)
    (hsin : ∀ j, Real.sin (θ j) = (a j : ℝ) / (M j : ℝ)) :
    ∀ t : Fin k, ∃ m : ℤ, (∑ j with d j = d t, θ j) = (m : ℝ) * π / 2 := by
  classical
  let cls : Fin k → {n : ℕ // Squarefree n} := fun j => ⟨d j, hd j⟩
  let s := Finset.univ.image cls
  let A : {n : ℕ // Squarefree n} → ℝ := fun n => ∑ j with cls j = n, θ j
  have hbound j : θ j ≤ π := by
    rw [← hsum]
    exact Finset.single_le_sum (fun l _ => hθ l) (Finset.mem_univ j)
  have hp (n : {n : ℕ // Squarefree n}) : ∃ x y : ℚ,
      Complex.exp (2 * (A n : ℂ) * Complex.I) =
        (x : ℂ) + (y : ℂ) * chordRadical (n : ℕ) ∧
      Complex.exp (-(2 * (A n : ℂ) * Complex.I)) =
        (x : ℂ) - (y : ℂ) * chordRadical (n : ℕ) := by
    apply block_phase_pair
    intro j hj
    have he : d j = (n : ℕ) := congrArg Subtype.val (Finset.mem_filter.mp hj).2
    rw [← he]
    exact chord_phase_pair (hM j) (hθ j) (hbound j) (hnorm j) (hsin j)
  choose x y hpos hneg using hp
  have htotal : ∑ n ∈ s, A n = π := by
    rw [← hsum]
    exact Finset.sum_fiberwise_of_maps_to
      (fun j hj => Finset.mem_image_of_mem cls hj) θ
  intro t
  obtain ⟨m, hm⟩ := all_block_angles Subtype.val A Subtype.property Subtype.val_injective
    x y hpos hneg s htotal (cls t) (Finset.mem_image_of_mem cls (Finset.mem_univ t))
  refine ⟨m, ?_⟩
  simpa only [A, Subtype.ext_iff] using hm

/-- Every inscribed polygon admits primitive chord coordinates and its
squarefree classes have half-angle sums in multiples of π/2. A diameter
is represented by the rational phase in the Gaussian class. -/
theorem inscribable_quadrant_partition {r k : ℕ} (hr : 0 < r) (h : Inscribable r k) :
    ∃ (d a b M : Fin k → ℕ) (θ : Fin k → ℝ),
      (∀ j, Squarefree (d j) ∧ 0 < a j ∧ 0 < M j ∧ M j ∣ 2 * r ∧
        (a j).Coprime (b j) ∧ (a j)^2 + d j * (b j)^2 = (M j)^2 ∧
        Real.sin (θ j) = (a j : ℝ) / (M j : ℝ) ∧
        (b j = 0 → d j = 1 ∧ a j = 1 ∧ M j = 1)) ∧
      (∀ j, 0 < θ j) ∧ (∑ j, θ j) = π ∧
      ∀ t, ∃ m : ℤ, (∑ j with d j = d t, θ j) = (m : ℝ) * π / 2 := by
  obtain ⟨side, θ, hside, hθ, hsum, hchord⟩ := half_angles_of_inscribable h
  have hcoords (j : Fin k) : ∃ d a b M : ℕ,
      Squarefree d ∧ 0 < a ∧ 0 < M ∧ M ∣ 2 * r ∧ a.Coprime b ∧
        a^2 + d * b^2 = M^2 ∧ Real.sin (θ j) = (a : ℝ) / (M : ℝ) ∧
          (b = 0 → d = 1 ∧ a = 1 ∧ M = 1) := by
    by_cases he : side j = 2 * r
    · have hreal : (side j : ℝ) = 2 * (r : ℝ) := by exact_mod_cast he
      have hr' : 2 * (r : ℝ) ≠ 0 := by positivity
      have hs : Real.sin (θ j) = 1 :=
        mul_left_cancel₀ hr' ((hchord j).symm.trans (by simpa using hreal))
      exact ⟨1, 1, 0, 1, by simp [hs]⟩
    · obtain ⟨d, a, b, M, hd, ha, hb, hM, hdiv, hc, hn, hs⟩ :=
        primitive_data_of_chord (hside j).1 (lt_of_le_of_ne (hside j).2 he) (hchord j)
      exact ⟨d, a, b, M, hd, ha, hM, hdiv, hc, hn, hs, fun hz => (hb.ne' hz).elim⟩
  choose d a b M hdata using hcoords
  refine ⟨d, a, b, M, θ, hdata, hθ, hsum, ?_⟩
  simp only [forall_and] at hdata
  obtain ⟨hd, _, hM, _, _, hnorm, hsin, _⟩ := hdata
  exact chord_partition_quadrants d a b M θ hd hM hnorm (fun j => (hθ j).le) hsum hsin

/-- A nonempty block takes either half or all of the polygon's half-angle sum. -/
theorem block_angle_half_or_full {k : ℕ} (d : Fin k → ℕ) (θ : Fin k → ℝ)
    (hp : ∀ j, 0 < θ j) (htotal : ∑ j, θ j = π) (t : Fin k)
    (hquad : ∃ m : ℤ, (∑ j with d j = d t, θ j) = (m : ℝ) * π / 2) :
    (∑ j with d j = d t, θ j) = π / 2 ∨ (∑ j with d j = d t, θ j) = π := by
  let s := Finset.univ.filter fun j => d j = d t
  have ht : t ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩
  have hpos : 0 < ∑ j ∈ s, θ j :=
    (hp t).trans_le (Finset.single_le_sum (fun j _ => (hp j).le) ht)
  have hle : ∑ j ∈ s, θ j ≤ π := by
    rw [← htotal]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => (hp j).le)
  obtain ⟨m, hm⟩ := hquad
  change (∑ j ∈ s, θ j) = _ at hm
  rw [hm] at hpos hle
  have hm0 : 0 < m := by
    exact_mod_cast (pos_of_mul_pos_left (by linarith : 0 < (m : ℝ) * π) Real.pi_pos.le)
  have hm2 : m ≤ 2 := by
    exact_mod_cast (le_of_mul_le_mul_right (by linarith : (m : ℝ) * π ≤ 2 * π) Real.pi_pos)
  obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
  · left
    simpa using hm
  · right
    norm_num at hm
    linarith

/-- Apply the field certificate to an actual block of chord indices. -/
theorem certified_block_density {ι : Type*} (s : Finset ι) (i : Fin 8)
    (a b M : ι → ℕ) (θ : ι → ℝ) (q : ℤ)
    (hM : ∀ j ∈ s, 0 < M j) (hdiv : ∀ j ∈ s, M j ∣ 2 * 20119349125)
    (ha : ∀ j ∈ s, 0 < a j) (hcop : ∀ j ∈ s, (a j).Coprime (b j))
    (hnorm : ∀ j ∈ s, (a j)^2 + scoreField i * (b j)^2 = (M j)^2)
    (hθ : ∀ j ∈ s, 0 < θ j) (hle : ∑ j ∈ s, θ j ≤ π)
    (hquad : ∑ j ∈ s, θ j = (q : ℝ) * π / 2)
    (hsin : ∀ j ∈ s, Real.sin (θ j) = (a j : ℝ) / (M j : ℝ)) :
    (s.card : ℝ) ≤ 49 * ∑ j ∈ s, θ j := by
  classical
  let e := (Fintype.equivFin (↥s)).symm
  have he : (∑ j, θ (e j)) = ∑ j ∈ s, θ j :=
    (e.sum_comp (fun j => θ j)).trans (Finset.sum_coe_sort s θ)
  have h := certified_field_bound i (fun j => a (e j)) (fun j => b (e j)) (fun j => M (e j))
    (fun j => θ (e j)) q (fun j => hM _ (e j).property) (fun j => hdiv _ (e j).property)
    (fun j => ha _ (e j).property) (fun j => hcop _ (e j).property)
    (fun j => hnorm _ (e j).property) (fun j => hθ _ (e j).property)
    (he.trans_le hle) (he.trans hquad) (fun j => hsin _ (e j).property)
  simpa only [he, Fintype.card_coe] using h

/-- A common side-count bound per unit of half-angle adds over the partition. -/
theorem polygon_bound_of_block_density {k : ℕ} (d : Fin k → ℕ) (θ : Fin k → ℝ)
    (hangle : ∑ j, θ j = π)
    (hdensity : ∀ t : Fin k, ((Finset.univ.filter fun j => d j = d t).card : ℝ) ≤
      49 * ∑ j with d j = d t, θ j) :
    k < 154 := by
  classical
  let s := Finset.univ.image d
  let block (n : ℕ) := Finset.univ.filter fun j => d j = n
  have hmaps (j : Fin k) (hj : j ∈ Finset.univ) : d j ∈ s :=
    Finset.mem_image_of_mem d hj
  have hsum : (∑ n ∈ s, ∑ j ∈ block n, θ j) = π :=
    (Finset.sum_fiberwise_of_maps_to hmaps θ).trans hangle
  have hcard : (∑ n ∈ s, ((block n).card : ℝ)) = (k : ℝ) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
      using Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℝ))
  have hbound (n : ℕ) (hn : n ∈ s) :
      ((block n).card : ℝ) ≤ 49 * ∑ j ∈ block n, θ j := by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hn
    exact hdensity t
  have h := Finset.sum_le_sum hbound
  rw [hcard, ← Finset.mul_sum, hsum] at h
  have hπ : π < (22 / 7 : ℝ) := by linarith [Real.pi_lt_d20]
  have hk : (k : ℝ) < 154 := by linarith
  exact_mod_cast hk

end A398490
