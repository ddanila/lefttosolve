import OMAStatements.S_mo_61091

open OMA.S_mo_61091
open scoped NNReal

namespace MO61091

/-- A fixed positive level set of a function of finite T₁ norm has an
indicator of finite T₁ norm. -/
theorem threshold_indicator {G : Type} [Group G] (f : G → ℂ)
    (hf : t1Norm G f < ⊤) (δ : ℝ≥0) (hδ : 0 < δ) :
    t1Norm G (({x | δ ≤ ‖f x‖₊} : Set G).indicator (fun _ => (1 : ℂ))) < ⊤ := by
  classical
  unfold t1Norm at hf ⊢
  obtain ⟨_, ⟨a, b, hab, rfl⟩, hfinite⟩ := sInf_lt_iff.mp hf
  let c (s t : G) : ℂ :=
    if δ ≤ ‖f (s⁻¹ * t)‖₊ then (f (s⁻¹ * t))⁻¹ else 0
  have hc (s t : G) : (‖c s t‖₊ : ENNReal) ≤ (↑δ : ENNReal)⁻¹ := by
    dsimp [c]
    split
    · rename_i h
      rw [nnnorm_inv, ENNReal.coe_inv ((hδ.trans_le h).ne')]
      exact ENNReal.inv_le_inv.mpr (ENNReal.coe_le_coe.mpr h)
    · simp
  have hdecomp (s t : G) :
      ({x | δ ≤ ‖f x‖₊} : Set G).indicator (fun _ => (1 : ℂ)) (s⁻¹ * t) =
        c s t * a s t + c s t * b s t := by
    rw [← mul_add, ← hab]
    by_cases h : δ ≤ ‖f (s⁻¹ * t)‖₊
    · have hne : f (s⁻¹ * t) ≠ 0 := by
        intro hz
        exact hδ.not_ge (by simpa [hz] using h)
      simp [c, h, hne]
    · simp [c, h]
  let R : ENNReal := ⨆ s : G, ∑' t : G, (‖a s t‖₊ : ENNReal)
  let C : ENNReal := ⨆ t : G, ∑' s : G, (‖b s t‖₊ : ENNReal)
  have hrow :
      (⨆ s : G, ∑' t : G, (‖c s t * a s t‖₊ : ENNReal)) ≤ (↑δ : ENNReal)⁻¹ * R := by
    apply iSup_le
    intro s
    calc
      _ ≤ ∑' t : G, (↑δ : ENNReal)⁻¹ * (‖a s t‖₊ : ENNReal) :=
        ENNReal.tsum_le_tsum fun t => by
          rw [nnnorm_mul, ENNReal.coe_mul]
          gcongr
          exact hc s t
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact le_iSup (fun s : G => ∑' t : G, (‖a s t‖₊ : ENNReal)) s
  have hcol :
      (⨆ t : G, ∑' s : G, (‖c s t * b s t‖₊ : ENNReal)) ≤ (↑δ : ENNReal)⁻¹ * C := by
    apply iSup_le
    intro t
    calc
      _ ≤ ∑' s : G, (↑δ : ENNReal)⁻¹ * (‖b s t‖₊ : ENNReal) :=
        ENNReal.tsum_le_tsum fun s => by
          rw [nnnorm_mul, ENNReal.coe_mul]
          gcongr
          exact hc s t
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact le_iSup (fun t : G => ∑' s : G, (‖b s t‖₊ : ENNReal)) t
  refine sInf_lt_iff.mpr ⟨_, ⟨fun s t => c s t * a s t,
    fun s t => c s t * b s t, hdecomp, rfl⟩, ?_⟩
  apply (add_le_add hrow hcol).trans_lt
  rw [← mul_add]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by exact_mod_cast hδ)) hfinite

/-- An infinite positive level set supplies the required infinite subset. -/
theorem infinite_indicator_of_threshold {G : Type} [Group G] (f : G → ℂ)
    (hf : t1Norm G f < ⊤)
    (h : ∃ δ : ℝ≥0, 0 < δ ∧ ({x | δ ≤ ‖f x‖₊} : Set G).Infinite) :
    ∃ S : Set G, S.Infinite ∧ t1Norm G (S.indicator (fun _ => (1 : ℂ))) < ⊤ := by
  obtain ⟨δ, hδ, hS⟩ := h
  exact ⟨_, hS, threshold_indicator f hf δ hδ⟩

/-- To prove the original assertion, it suffices to handle witnesses whose
positive level sets are all finite. -/
theorem problem_of_finite_thresholds
    (remaining : ∀ (G : Type) [Group G] (f : G → ℂ),
      t1Norm G f < ⊤ → (∑' g : G, (‖f g‖₊ : ENNReal) ^ 2) = ⊤ →
      (∀ δ : ℝ≥0, 0 < δ → ({x | δ ≤ ‖f x‖₊} : Set G).Finite) →
      ∃ S : Set G, S.Infinite ∧ t1Norm G (S.indicator (fun _ => (1 : ℂ))) < ⊤) :
    type_of% @OMA.S_mo_61091.main := by
  classical
  intro G _ ⟨f, hf, hsquare⟩
  by_cases h : ∀ δ : ℝ≥0, 0 < δ → ({x | δ ≤ ‖f x‖₊} : Set G).Finite
  · exact remaining G f hf hsquare h
  · push Not at h
    exact infinite_indicator_of_threshold f hf h

end MO61091
