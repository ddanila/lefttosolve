namespace MO492230

open MeasureTheory ProbabilityTheory Set

private theorem measurable_polarRow {d : ℕ} :
    Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => polarRow p.1 p.2) := by
  apply (MeasurableEquiv.toLp 2 _).measurable.comp
  apply measurable_pi_lambda
  intro i
  have ha : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hθ : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => ray (p.2 i)) := by
    unfold ray
    fun_prop
  exact (Complex.measurable_ofReal.comp ha.sqrt).mul hθ

private noncomputable def polarTurns {d : ℕ} (p : (Fin d → ℝ) × (Fin d → ℝ)) : ComplexRow d :=
  polarRow p.1 (fun i => 2 * Real.pi * p.2 i)

private theorem measurable_polarTurns {d : ℕ} : Measurable (@polarTurns d) := by
  let f : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) :=
    fun p => (p.1, fun i => 2 * Real.pi * p.2 i)
  have hf : Measurable f := measurable_fst.prodMk (measurable_pi_lambda _ fun i =>
    measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
  exact measurable_polarRow.comp hf

private theorem idealRow_eq_polarTurns {m : ℕ} (x : Fin m → ℝ) (θ : Fin (m+1) → ℝ) :
    idealRow x θ = polarTurns (spacingsOfCuts (sortedCuts x), θ) := by
  unfold idealRow polarTurns spacingsOfCuts
  rw [ofFn_sortedCuts]

theorem measurable_idealRow {m : ℕ} :
    Measurable (fun p : (Fin m → ℝ) × (Fin (m+1) → ℝ) => idealRow p.1 p.2) := by
  simp_rw [idealRow_eq_polarTurns]
  exact measurable_polarTurns.comp
    ((measurable_spacingsOfCuts.comp (measurable_sortedCuts.comp measurable_fst)).prodMk measurable_snd)

private noncomputable def rowEnergyAngle {d : ℕ} (z : Fin d → ℝ × ℝ) :
    (Fin d → ℝ) × (Fin d → ℝ) :=
  (fun i => (gaussianEnergyAngle (z i)).1, fun i => (gaussianEnergyAngle (z i)).2)

private theorem measurable_rowEnergyAngle {d : ℕ} : Measurable (@rowEnergyAngle d) := by
  exact (measurable_pi_lambda _ fun i => measurable_gaussianEnergyAngle.fst.comp (measurable_pi_apply i)).prodMk
    (measurable_pi_lambda _ fun i => measurable_gaussianEnergyAngle.snd.comp (measurable_pi_apply i))

private theorem ae_gaussianRow_source (d : ℕ) :
    ∀ᵐ z ∂(Measure.pi fun _ : Fin d => gaussianCoordinate), ∀ i, z i ∈ polarCoord.source := by
  have : IsProbabilityMeasure gaussianCoordinate := by unfold gaussianCoordinate; infer_instance
  rw [ae_all_iff]
  intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin d => gaussianCoordinate) i).ae
    gaussianCoordinate_ae_source

private theorem neg_normalize_packRow_eq_polarTurns {m : ℕ} (z : Fin (m+1) → ℝ × ℝ)
    (hz : ∀ i, z i ∈ polarCoord.source) :
    -normalizeRow (packRow z) =
      polarTurns (normalizedEnergies (rowEnergyAngle z).1, (rowEnergyAngle z).2) := by
  have hen : (rowEnergyAngle z).1 = energies (packRow z) :=
    funext fun i => energyAngle_fst_eq (z i)
  have hsum : (∑ j, (rowEnergyAngle z).1 j) = ‖packRow z‖ ^ 2 := by
    rw [hen]
    exact (EuclideanSpace.norm_sq_eq _).symm
  apply PiLp.ext
  intro i
  change -(‖packRow z‖⁻¹ • Complex.equivRealProd.symm (z i)) =
    (Real.sqrt ((rowEnergyAngle z).1 i / ∑ j, (rowEnergyAngle z).1 j) : ℂ) *
      ray (2 * Real.pi * (rowEnergyAngle z).2 i)
  rw [hsum, Real.sqrt_div (by rw [hen]; exact sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), gaussianEnergyAngle_reconstruct (hz i)]
  unfold ray rowEnergyAngle
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_div, div_eq_mul_inv,
    mul_comm Complex.I]
  ring

/-- An ideal row built from uniform cuts has the same law as the negative
of a normalized Gaussian row. The common sign disappears in inner products. -/
theorem idealRow_law (m : ℕ) :
    ((Measure.pi fun _ : Fin m => unitLaw).prod
      (Measure.pi fun _ : Fin (m+1) => unitLaw)).map (fun p => idealRow p.1 p.2) =
      (gaussianRowLaw (m+1)).map (fun x => -normalizeRow x) := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let L : Measure (Fin (m+1) → ℝ × ℝ) := Measure.pi fun _ => gaussianCoordinate
  let f : (Fin m → ℝ) × (Fin (m+1) → ℝ) → (Fin (m+1) → ℝ) × (Fin (m+1) → ℝ) :=
    Prod.map (spacingsOfCuts ∘ sortedCuts) id
  let g : (Fin (m+1) → ℝ) × (Fin (m+1) → ℝ) → (Fin (m+1) → ℝ) × (Fin (m+1) → ℝ) :=
    Prod.map normalizedEnergies id
  have hf : Measurable f := (measurable_spacingsOfCuts.comp measurable_sortedCuts).prodMap measurable_id
  have hg : Measurable g := measurable_normalizedEnergies.prodMap measurable_id
  have hleft : (fun p : (Fin m → ℝ) × (Fin (m+1) → ℝ) => idealRow p.1 p.2) =
      polarTurns ∘ f := funext fun p => idealRow_eq_polarTurns p.1 p.2
  rw [hleft, ← Measure.map_map measurable_polarTurns hf]
  have hmap : ((Measure.pi fun _ : Fin m => unitLaw).prod
      (Measure.pi fun _ : Fin (m+1) => unitLaw)).map f = (L.map rowEnergyAngle).map g := by
    unfold f g
    rw [← Measure.map_prod_map _ _ (measurable_spacingsOfCuts.comp measurable_sortedCuts) measurable_id,
      uniformSpacings_law]
    have h := gaussianRow_map_energyAngle (m+1)
    change L.map rowEnergyAngle = _ at h
    rw [h]
    change _ = ((Measure.pi fun _ : Fin (m+1) => expMeasure 1).prod
      (Measure.pi fun _ : Fin (m+1) => unitLaw)).map (Prod.map normalizedEnergies id)
    rw [← Measure.map_prod_map _ _ measurable_normalizedEnergies measurable_id]
  rw [hmap, Measure.map_map measurable_polarTurns hg,
    Measure.map_map (measurable_polarTurns.comp hg) measurable_rowEnergyAngle]
  have hm : Measurable (fun x : ComplexRow (m+1) => -normalizeRow x) :=
    measurable_normalizeRow.neg
  rw [gaussianRowLaw, Measure.map_map hm measurable_packRow]
  apply Measure.map_congr
  filter_upwards [ae_gaussianRow_source (m+1)] with z hz
  exact (neg_normalize_packRow_eq_polarTurns z hz).symm

noncomputable def idealRows {n m : ℕ} (u : UniformCoordinates n m) : Fin n → ComplexRow (m+1) :=
  fun i => idealRow (u.1 i) (u.2 i)

theorem measurable_idealRows {n m : ℕ} : Measurable (@idealRows n m) := by
  unfold idealRows
  refine measurable_pi_lambda _ fun i => ?_
  let p : UniformCoordinates n m → (Fin m → ℝ) × (Fin (m+1) → ℝ) :=
    fun u => (u.1 i, u.2 i)
  have hp : Measurable p :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have h : Measurable ((fun x : (Fin m → ℝ) × (Fin (m+1) → ℝ) => idealRow x.1 x.2) ∘ p) :=
    measurable_idealRow.comp hp
  exact h

private theorem idealRows_law (n m : ℕ) :
    (uniformCoordinatesLaw n m).map idealRows =
      Measure.pi fun _ : Fin n => (gaussianRowLaw (m+1)).map (fun x => -normalizeRow x) := by
  let e := (MeasurableEquiv.arrowProdEquivProdArrow (Fin m → ℝ) (Fin (m+1) → ℝ) (Fin n)).symm
  let μ : Measure (Fin m → ℝ) := Measure.pi fun _ => unitLaw
  let ν : Measure (Fin (m+1) → ℝ) := Measure.pi fun _ => unitLaw
  have he : (uniformCoordinatesLaw n m).map e =
      Measure.pi fun _ : Fin n => μ.prod ν :=
    ((measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _ => μ) (fun _ => ν)).symm _).map_eq
  let f : (Fin n → (Fin m → ℝ) × (Fin (m+1) → ℝ)) → (Fin n → ComplexRow (m+1)) :=
    fun p i => idealRow (p i).1 (p i).2
  have hf : Measurable f :=
    measurable_pi_lambda _ fun i => measurable_idealRow.comp (measurable_pi_apply i)
  change (uniformCoordinatesLaw n m).map (f ∘ e) = _
  rw [← Measure.map_map hf e.measurable, he]
  have hm : (Measure.pi fun _ : Fin n => μ.prod ν).map f =
      Measure.pi fun _ : Fin n => (μ.prod ν).map (fun p => idealRow p.1 p.2) :=
    Measure.pi_map_pi (μ := fun _ : Fin n => μ.prod ν)
      (f := fun _ => fun p => idealRow p.1 p.2) (fun _ => measurable_idealRow.aemeasurable)
  rw [hm]
  apply congrArg Measure.pi
  funext _
  exact idealRow_law m

private theorem coordinatePair_law {d : ℕ} {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ] {i j : Fin d} (h : j ≠ i) :
    (Measure.pi fun _ : Fin d => μ).map (fun x => (x i, x j)) = μ.prod μ := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => T) i
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (d+1) => μ) i).map_eq
    let f : T × (Fin d → T) → T × T := Prod.map id (Function.eval k)
    have hf : Measurable f := measurable_id.prodMap (measurable_pi_apply k)
    change (Measure.pi fun _ : Fin (d+1) => μ).map (f ∘ e) = _
    rw [← Measure.map_map hf e.measurable, he]
    change (μ.prod (Measure.pi fun _ : Fin d => μ)).map
      (Prod.map id (Function.eval k)) = _
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply k),
      Measure.map_id, Measure.pi_map_eval]
    simp

open OMA.S_mo_492230

theorem idealGramMagnitude_law {n m : ℕ} (e : Edge n) :
    (uniformCoordinatesLaw n m).map (fun u => ‖idealGram u e‖) =
      ((gaussianRowLaw (m+1)).prod (gaussianRowLaw (m+1))).map gaussianGramMagnitude := by
  let G := gaussianRowLaw (m+1)
  let a : ComplexRow (m+1) → ComplexRow (m+1) := fun x => -normalizeRow x
  let ν := G.map a
  let p : (Fin n → ComplexRow (m+1)) → ComplexRow (m+1) × ComplexRow (m+1) :=
    fun x => (x e.val.2, x e.val.1)
  let q : ComplexRow (m+1) × ComplexRow (m+1) → ℝ := fun xy => ‖inner ℂ xy.1 xy.2‖
  have ha : Measurable a := measurable_normalizeRow.neg
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map ha.aemeasurable
  have hp : Measurable p := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hq : Measurable q := (measurable_fst.inner (𝕜 := ℂ) measurable_snd).norm
  change (uniformCoordinatesLaw n m).map ((q ∘ p) ∘ idealRows) = _
  rw [← Measure.map_map (hq.comp hp) measurable_idealRows, idealRows_law,
    ← Measure.map_map hq hp]
  change ((Measure.pi fun _ : Fin n => ν).map p).map q = _
  rw [show (Measure.pi fun _ : Fin n => ν).map p = ν.prod ν from
    coordinatePair_law ν (ne_of_lt e.prop)]
  change ((G.map a).prod (G.map a)).map q = _
  rw [Measure.map_prod_map _ _ ha ha, Measure.map_map hq (ha.prodMap ha)]
  congr 1
  funext xy
  change ‖inner ℂ (-normalizeRow xy.1) (-normalizeRow xy.2)‖ = _
  rw [inner_neg_left, inner_neg_right, neg_neg]
  rfl

theorem idealGram_inverse_moment {n m : ℕ} (e : Edge n) :
    (∀ᵐ u ∂uniformCoordinatesLaw n m, idealGram u e ≠ 0) ∧
      Integrable (idealGramInv (m := m) e) (uniformCoordinatesLaw n m) ∧
      (∫ u, idealGramInv e u ∂uniformCoordinatesLaw n m) ≤
        2 * Real.sqrt (m+1 : ℕ) := by
  let μ := uniformCoordinatesLaw n m
  let ν := (gaussianRowLaw (m+1)).prod (gaussianRowLaw (m+1))
  let f : UniformCoordinates n m → ℝ := fun u => ‖idealGram u e‖
  have hrows : Measurable (@idealRows n m) := measurable_idealRows
  have hleft := (measurable_pi_apply e.val.2).comp hrows
  have hright := (measurable_pi_apply e.val.1).comp hrows
  have hf : Measurable f := (hleft.inner (𝕜 := ℂ) hright).norm
  have hg : Measurable (@gaussianGramMagnitude (m+1)) := measurable_gaussianGramMagnitude
  have hmap : μ.map f = ν.map gaussianGramMagnitude := idealGramMagnitude_law e
  have hi : Measurable (fun x : ℝ => x⁻¹) := measurable_id.inv
  have hset : MeasurableSet {x : ℝ | 0 < x} := measurableSet_lt measurable_const measurable_id
  obtain ⟨hp, hint, hmean⟩ := gaussianGram_inverse_moment m
  have hpos : ∀ᵐ x ∂ν.map gaussianGramMagnitude, 0 < x :=
    (ae_map_iff hg.aemeasurable hset).mpr hp
  have hint' : Integrable (fun x : ℝ => x⁻¹) (ν.map gaussianGramMagnitude) :=
    (integrable_map_measure hi.aestronglyMeasurable hg.aemeasurable).mpr hint
  refine ⟨?_, ?_, ?_⟩
  · have hh : ∀ᵐ u ∂μ, 0 < f u := (ae_map_iff hf.aemeasurable hset).mp (hmap ▸ hpos)
    filter_upwards [hh] with u hu
    exact norm_pos_iff.mp hu
  · exact (integrable_map_measure hi.aestronglyMeasurable hf.aemeasurable).mp (hmap ▸ hint')
  · change (∫ u, (f u)⁻¹ ∂μ) ≤ _
    rw [← integral_map hf.aemeasurable hi.aestronglyMeasurable, hmap,
      integral_map hg.aemeasurable hi.aestronglyMeasurable]
    exact hmean

end MO492230
