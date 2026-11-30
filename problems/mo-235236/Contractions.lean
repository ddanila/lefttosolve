import Mathlib

open Set Function Filter Topology
open scoped ENNReal

namespace LeftToSolve.MO235236

private noncomputable abbrev Coordinates (ι : Type*) := lp (fun _ : ι => ℂ) 2

/-- Move a subset of the input coordinates to distinct output coordinates, setting the rest to zero. -/
noncomputable def coordinateTransfer {ι : Type*} (S : Set ι) (j : S ↪ ι) :
    Coordinates ι →L[ℂ] Coordinates ι := by
  classical
  let output (f : Coordinates ι) : ι → ℂ :=
    Function.extend j (fun i : S => f i) (fun _ => 0)
  have he (f : Coordinates ι) (i : S) : output f (j i) = f i :=
    j.injective.extend_apply _ _ i
  have hz (f : Coordinates ι) {i : ι} (hi : i ∉ Set.range j) : output f i = 0 :=
    Function.extend_apply' _ _ _ hi
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum (f : Coordinates ι) : Summable (fun i => ‖f i‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.memℓp f).summable hp
  have outSummable (f : Coordinates ι) :
      Summable (fun i => ‖output f i‖ ^ (2 : ℝ≥0∞).toReal) := by
    refine (j.injective.summable_iff (fun i hi => ?_)).mp ?_
    · simp [hz f hi]
    · simpa only [Function.comp_def, he] using (hsum f).comp_injective
        (i := (Subtype.val : S → ι)) Subtype.val_injective
  let L : Coordinates ι →ₗ[ℂ] Coordinates ι :=
    { toFun := fun f => ⟨output f, memℓp_gen (outSummable f)⟩
      map_add' := by
        intro f g
        ext i
        change output (f + g) i = output f i + output g i
        by_cases hi : i ∈ Set.range j
        · obtain ⟨a, rfl⟩ := hi
          simp [he]
        · simp [hz _ hi]
      map_smul' := by
        intro c f
        ext i
        change output (c • f) i = c • output f i
        by_cases hi : i ∈ Set.range j
        · obtain ⟨a, rfl⟩ := hi
          simp [he]
        · simp [hz _ hi] }
  refine L.mkContinuous 1 fun f => ?_
  rw [one_mul]
  apply lp.norm_le_of_tsum_le hp (norm_nonneg f)
  change (∑' i, ‖output f i‖ ^ (2 : ℝ≥0∞).toReal) ≤ ‖f‖ ^ (2 : ℝ≥0∞).toReal
  rw [← j.injective.tsum_eq (fun i hi => by
    by_contra hn
    simp [hz f hn] at hi)]
  simp only [he]
  rw [lp.norm_rpow_eq_tsum hp]
  exact Summable.tsum_le_tsum_of_inj (Subtype.val : S → ι) Subtype.val_injective
    (fun _ _ => by positivity) (fun _ => le_rfl) ((hsum f).comp_injective Subtype.val_injective)
    (hsum f)

theorem coordinateTransfer_norm_le {ι : Type*} (S : Set ι) (j : S ↪ ι) :
    ‖coordinateTransfer S j‖ ≤ 1 := by
  unfold coordinateTransfer
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem coordinateTransfer_apply {ι : Type*} (S : Set ι) (j : S ↪ ι)
    (f : Coordinates ι) (i : ι) :
    coordinateTransfer S j f i = Function.extend j (fun a : S => f a) (fun _ => 0) i :=
  rfl

theorem coordinateTransfer_single {ι : Type*} [DecidableEq ι] (S : Set ι) (j : S ↪ ι)
    (i : ι) (a : ℂ) (hi : i ∈ S) :
    coordinateTransfer S j (lp.single 2 i a) = lp.single 2 (j ⟨i, hi⟩) a := by
  classical
  ext k
  rw [coordinateTransfer_apply, lp.single_apply]
  by_cases hk : k ∈ Set.range j
  · obtain ⟨b, rfl⟩ := hk
    rw [j.injective.extend_apply, lp.single_apply]
    by_cases h : (b : ι) = i
    · have he : b = ⟨i, hi⟩ := Subtype.ext h
      subst b
      simp
    · have he : j b ≠ j ⟨i, hi⟩ := fun eq => h (congrArg Subtype.val (j.injective eq))
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne he]
  · have he : k ≠ j ⟨i, hi⟩ := fun eq => hk ⟨⟨i, hi⟩, eq.symm⟩
    rw [Function.extend_apply' _ _ _ hk, Pi.single_eq_of_ne he]

theorem coordinateTransfer_single_of_notMem {ι : Type*} [DecidableEq ι] (S : Set ι)
    (j : S ↪ ι) (i : ι) (a : ℂ) (hi : i ∉ S) :
    coordinateTransfer S j (lp.single 2 i a) = 0 := by
  classical
  ext k
  rw [coordinateTransfer_apply]
  by_cases hk : k ∈ Set.range j
  · obtain ⟨b, rfl⟩ := hk
    rw [j.injective.extend_apply, lp.single_apply]
    have he : (b : ι) ≠ i := fun eq => hi (eq ▸ b.property)
    simp [Pi.single_eq_of_ne he]
  · rw [Function.extend_apply' _ _ _ hk]
    rfl

theorem exists_column_embedding {ι : Type} [Infinite ι] (J : Set ι) :
    Nonempty ((J × ℕ) ↪ ι) := by
  apply (Cardinal.le_def _ _).mp
  rw [Cardinal.mk_prod]
  simp only [Cardinal.lift_id, Cardinal.mk_nat]
  calc
    Cardinal.mk J * Cardinal.aleph0 ≤ Cardinal.mk ι * Cardinal.aleph0 :=
      by gcongr; exact Cardinal.mk_subtype_le _
    _ = Cardinal.mk ι :=
      Cardinal.mul_eq_left (Cardinal.aleph0_le_mk _) (Cardinal.aleph0_le_mk _) Cardinal.aleph0_ne_zero

private abbrev ColumnChoice {ι : Type} {J : Set ι} (x : J → OnePoint ℕ) :=
  {p : J × ℕ // x p.1 = (p.2 : OnePoint ℕ)}

private def sourceIndex {ι : Type} {J : Set ι} {x : J → OnePoint ℕ}
    (p : ColumnChoice x) : ι := p.val.1.val

private theorem sourceIndex_injective {ι : Type} {J : Set ι} (x : J → OnePoint ℕ) :
    Function.Injective (sourceIndex (x := x)) := by
  intro p q hpq
  have hj : p.val.1 = q.val.1 := Subtype.ext hpq
  have hn : p.val.2 = q.val.2 :=
    OnePoint.coe_injective (p.property.symm.trans ((congrArg x hj).trans q.property))
  exact Subtype.ext (Prod.ext hj hn)

private noncomputable def targetIndex {ι : Type} {J : Set ι} (k : J × ℕ ↪ ι)
    (x : J → OnePoint ℕ) : Set.range (sourceIndex (x := x)) ↪ ι :=
  ((Equiv.ofInjective _ (sourceIndex_injective x)).symm.toEmbedding.trans
    (Function.Embedding.subtype _)).trans k

noncomputable def columnFamily {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Set ι} (e : HilbertBasis ι ℂ H) (k : J × ℕ ↪ ι) (x : J → OnePoint ℕ) :
    H →L[ℂ] H :=
  e.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((coordinateTransfer _ (targetIndex k x)).comp
      e.repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem columnFamily_norm_le {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Set ι} (e : HilbertBasis ι ℂ H) (k : J × ℕ ↪ ι) (x : J → OnePoint ℕ) :
    ‖columnFamily e k x‖ ≤ 1 := by
  refine (columnFamily e k x).opNorm_le_bound zero_le_one ?_
  intro v
  change ‖e.repr.symm (coordinateTransfer _ (targetIndex k x) (e.repr v))‖ ≤ 1 * ‖v‖
  rw [e.repr.symm.norm_map, ← e.repr.norm_map v]
  exact ((coordinateTransfer _ (targetIndex k x)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (coordinateTransfer_norm_le _ _) (norm_nonneg _))

theorem columnFamily_apply_coe {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Set ι} (e : HilbertBasis ι ℂ H) (k : J × ℕ ↪ ι) (x : J → OnePoint ℕ)
    (j : J) (n : ℕ) (hx : x j = (n : OnePoint ℕ)) :
    columnFamily e k x (e j) = e (k (j,n)) := by
  classical
  let p : ColumnChoice x := ⟨(j,n), hx⟩
  have hp : (j : ι) ∈ Set.range (sourceIndex (x := x)) := ⟨p, rfl⟩
  have htarget : targetIndex k x ⟨j, hp⟩ = k (j,n) := by
    change k (((Equiv.ofInjective _ (sourceIndex_injective x)).symm
      ((Equiv.ofInjective _ (sourceIndex_injective x)) p)).val) = k (j,n)
    rw [Equiv.symm_apply_apply]
  change e.repr.symm (coordinateTransfer _ _ (e.repr (e j))) = _
  rw [e.repr_self, coordinateTransfer_single _ _ _ _ hp, htarget, e.repr_symm_single]

theorem columnFamily_apply_zero {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Set ι} (e : HilbertBasis ι ℂ H) (k : J × ℕ ↪ ι) (x : J → OnePoint ℕ)
    (i : ι) (hi : ∀ j : J, (j : ι) = i → x j = OnePoint.infty) :
    columnFamily e k x (e i) = 0 := by
  classical
  have hp : i ∉ Set.range (sourceIndex (x := x)) := by
    rintro ⟨p, rfl⟩
    exact OnePoint.coe_ne_infty p.val.2 (p.property.symm.trans (hi p.val.1 rfl))
  change e.repr.symm (coordinateTransfer _ _ (e.repr (e i))) = _
  rw [e.repr_self, coordinateTransfer_single_of_notMem _ _ _ _ hp, map_zero]

theorem continuous_columnCoefficient {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Set ι} (e : HilbertBasis ι ℂ H) (k : J × ℕ ↪ ι) (i : ι) (v : H) :
    Continuous (fun x : J → OnePoint ℕ => inner ℂ (columnFamily e k x (e i)) v) := by
  classical
  by_cases hi : i ∈ J
  · let j : J := ⟨i, hi⟩
    let g : OnePoint ℕ → ℂ := fun z => z.elim 0 (fun n => inner ℂ (e (k (j,n))) v)
    have hg : Continuous g := by
      apply (OnePoint.continuous_iff_from_nat g).mpr
      change Tendsto (fun n : ℕ => inner ℂ (e (k (j,n))) v) atTop (𝓝 0)
      have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      have hsum : Summable (fun n : ℕ => ‖inner ℂ (e (k (j,n))) v‖ ^ 2) := by
        have h := (lp.memℓp (e.repr v)).summable hp
        have hinj : Function.Injective (fun n : ℕ => k (j,n)) :=
          fun _ _ he => congrArg Prod.snd (k.injective he)
        simpa [Function.comp_def, e.repr_apply_apply, Real.rpow_natCast] using
          h.comp_injective hinj
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hlim := hsum.tendsto_cofinite_zero
      rw [Nat.cofinite_eq_atTop] at hlim
      filter_upwards [hlim.eventually_lt_const (sq_pos_of_pos hε)] with n hn
      rw [dist_zero_right]
      nlinarith [norm_nonneg (inner ℂ (e (k (j,n))) v)]
    have heq : (fun x : J → OnePoint ℕ => inner ℂ (columnFamily e k x (e i)) v) =
        fun x => g (x j) := by
      funext x
      by_cases hx : x j = OnePoint.infty
      · have hz : columnFamily e k x (e i) = 0 :=
          columnFamily_apply_zero e k x i fun j' hj' => by
            have heq' : j' = j := Subtype.ext hj'
            simpa [heq'] using hx
        rw [hz, hx]
        simp [g]
      · obtain ⟨n, hn⟩ := OnePoint.ne_infty_iff_exists.mp hx
        rw [show e i = e j by rfl, columnFamily_apply_coe e k x j n hn.symm, ← hn]
        rfl
    rw [heq]
    exact hg.comp (continuous_apply j)
  · have heq : (fun x : J → OnePoint ℕ => inner ℂ (columnFamily e k x (e i)) v) =
        fun _ => 0 := by
      funext x
      rw [columnFamily_apply_zero e k x i (fun j hj => False.elim (hi (hj ▸ j.property)))]
      exact inner_zero_left _
    rw [heq]
    exact continuous_const

theorem continuous_matrixCoefficient {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Set ι} (e : HilbertBasis ι ℂ H) (k : J × ℕ ↪ ι) (u v : H) :
    Continuous (fun x : J → OnePoint ℕ => inner ℂ (columnFamily e k x u) v) := by
  classical
  let approximation (s : Finset ι) : H := ∑ i ∈ s, (e.repr u i) • e i
  have converge : Tendsto approximation atTop (𝓝 u) := e.hasSum_repr u
  let F (s : Finset ι) (x : J → OnePoint ℕ) :=
    inner ℂ (columnFamily e k x (approximation s)) v
  have hF (s : Finset ι) : Continuous (F s) := by
    have heq : F s = fun x =>
        ∑ i ∈ s, inner ℂ (columnFamily e k x (e i)) v * star (e.repr u i) := by
      funext x
      simp [F, approximation, map_sum]
    rw [heq]
    exact continuous_finsetSum _ fun i _ =>
      (continuous_columnCoefficient e k i v).mul continuous_const
  have hunif : TendstoUniformly F
      (fun x : J → OnePoint ℕ => inner ℂ (columnFamily e k x u) v) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hv : 0 < ‖v‖ + 1 := by positivity
    have hsmall := (Metric.tendsto_nhds.mp converge) (ε / (‖v‖ + 1)) (div_pos hε hv)
    filter_upwards [hsmall] with s hs
    intro x
    let A := columnFamily e k x
    have hA (w : H) : ‖A w‖ ≤ ‖w‖ :=
      (A.le_opNorm w).trans (by simpa using
        mul_le_mul_of_nonneg_right (columnFamily_norm_le e k x) (norm_nonneg w))
    change dist (inner ℂ (A u) v) (inner ℂ (A (approximation s)) v) < ε
    rw [dist_eq_norm, ← inner_sub_left, ← map_sub]
    rw [dist_comm, dist_eq_norm] at hs
    calc
      ‖inner ℂ (A (u - approximation s)) v‖ ≤ ‖A (u - approximation s)‖ * ‖v‖ :=
        norm_inner_le_norm _ _
      _ ≤ ‖u - approximation s‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _)
      _ ≤ ‖u - approximation s‖ * (‖v‖ + 1) := by gcongr; linarith
      _ < ε := (lt_div_iff₀ hv).mp hs
  exact hunif.continuous (Eventually.of_forall hF).frequently

end LeftToSolve.MO235236
