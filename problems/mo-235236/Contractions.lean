import Mathlib

open Set Function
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

end LeftToSolve.MO235236
