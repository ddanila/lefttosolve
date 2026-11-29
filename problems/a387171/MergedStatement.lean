namespace A387171

open A387171Model

private theorem merged_shapes_eq (n : ℕ) :
    (letI := Classical.decPred (OMA.S_oeis_a387171.CanFillSquare n)
     ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).powersetCard 4).filter
       (fun S => (∀ r ∈ S, r.1 ≤ r.2) ∧ OMA.S_oeis_a387171.CanFillSquare n S)) =
      tilingShapeSets n := by
  classical
  ext s
  simp only [Finset.mem_filter, Finset.mem_powersetCard, tilingShapeSets,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨_, hcard⟩, _, p, hf, hs, hc⟩
    let q (i : Fin 4) : Placement n :=
      ((⟨(p i).x, by have := hf i; omega⟩, ⟨(p i).y, by have := hf i; omega⟩),
       (⟨(p i).w - 1, by have := hf i; omega⟩, ⟨(p i).h - 1, by have := hf i; omega⟩))
    have hsize (i : Fin 4) :
        (q i).2.1.val + 1 = (p i).w ∧ (q i).2.2.val + 1 = (p i).h := by
      have := hf i
      dsimp [q]
      omega
    have hshape : shapeSet q = s := by
      simpa only [shapeSet, shape, OMA.S_oeis_a387171.normRect, hsize] using hs
    refine ⟨q, ⟨fun i => ?_, hshape ▸ hcard, (exactCover_iff_card q).mp ?_⟩, hshape⟩
    · simpa only [fits, hsize] using ⟨(hf i).2.2.1, (hf i).2.2.2⟩
    · intro c
      simpa only [covers, hsize, Fin.le_def] using hc c.1 c.1.isLt c.2 c.2.isLt
  · rintro ⟨p, ⟨hf, hcard, hc⟩, rfl⟩
    let q (i : Fin 4) : OMA.S_oeis_a387171.PlacedRect :=
      ⟨(p i).1.1.val, (p i).1.2.val, (p i).2.1.val + 1, (p i).2.2.val + 1⟩
    refine ⟨⟨?_, hcard⟩, ?_, q, ?_, rfl, ?_⟩
    · intro r hr
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      simp only [Finset.mem_product, Finset.mem_Icc, shape]
      have := hf i
      unfold fits at this
      omega
    · intro r hr
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      exact min_le_max
    · intro i
      exact ⟨by simp [q], by simp [q], (hf i).1, (hf i).2⟩
    · intro u hu v hv
      exact (exactCover_iff_card p).mpr hc (⟨u, hu⟩, ⟨v, hv⟩)

theorem merged_count (n : ℕ) : OMA.S_oeis_a387171.a387171 n = a n := by
  unfold OMA.S_oeis_a387171.a387171
  rw [a_eq_card, merged_shapes_eq]

end A387171

theorem OMA.solution : type_of% @OMA.S_oeis_a387171.main := by
  simp only [A387171.merged_count]
  refine ⟨?_, A387171.ordinary_recurrence, ?_, A387171.sparse_recurrence, ?_⟩
  · intro n hn
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_pow,
      Int.cast_ofNat, Int.cast_natCast]
    rw [A387171.floor_formula n hn]
    unfold A387171Model.closedForm
    ring
  · apply PowerSeries.map_injective (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
    have hmap : PowerSeries.map (Int.castRingHom ℚ)
        (PowerSeries.mk fun n => (A387171Model.a n : ℤ)) = A387171Model.generatingFunction := by
      ext n
      simp [A387171Model.generatingFunction]
    simpa only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, PowerSeries.map_X,
      hmap, A387171Model.denominator, A387171Model.numerator] using A387171.generating_function
  · have hzero : ∀ᶠ n : ℕ in Filter.atTop, (85 / 144 : ℝ) * (n : ℝ) ^ 3 ≠ 0 := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
      have h : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity
    have h := (Asymptotics.isEquivalent_iff_tendsto_one hzero).mp
      (A387171.leading_asymptotic_of_floor A387171.floor_formula)
    change Filter.Tendsto
      (fun n : ℕ => (A387171Model.a n : ℝ) / ((85 / 144 : ℝ) * (n : ℝ) ^ 3))
      Filter.atTop (nhds 1) at h
    simpa only [div_mul_eq_mul_div] using h
