import Mathlib

namespace Erdos99Local

open Set Filter
open scoped Topology

private theorem exp_signed_turn (α δ σ : ℝ) (sign : σ = 1 ∨ σ = -1) :
    Complex.exp ((↑(α + σ * δ) : ℂ) * Complex.I) =
      Complex.exp (α * Complex.I) *
        (↑(Real.cos δ) + ↑(σ * Real.sin δ) * Complex.I) := by
  have cosEq : Real.cos (σ * δ) = Real.cos δ := by
    rcases sign with rfl | rfl <;> simp
  have sinEq : Real.sin (σ * δ) = σ * Real.sin δ := by
    rcases sign with rfl | rfl <;> simp
  have turn : Complex.exp ((↑(σ * δ) : ℂ) * Complex.I) =
      (↑(Real.cos δ) : ℂ) + ↑(σ * Real.sin δ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cosEq, sinEq]
  rw [show ((α + σ * δ : ℝ) : ℂ) * Complex.I =
    (α : ℂ) * Complex.I + ((σ * δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, turn]

/-- A polar sector overlaps an arbitrarily thin inward-facing strip
along either bounding ray, provided the radial intervals overlap
in their interiors. -/
theorem sector_meets_edge_strip (p : ℂ) {ρ ε l r lo hi α s σ : ℝ}
    (hε : 0 < ε) (hangle : lo < hi) (side : (α = lo ∧ σ = 1) ∨ (α = hi ∧ σ = -1))
    (hs : s ∈ Ioo 0 ρ) (hs' : s ∈ Ioo l r) :
    let sector := (fun z : ℝ × ℝ => p + z.1 • Complex.exp (z.2 * Complex.I)) ''
      (Ioo 0 ρ ×ˢ Ioo lo hi)
    let strip := (fun z : ℝ × ℝ => p + z.1 • Complex.exp (α * Complex.I) +
      z.2 • ((σ : ℂ) * Complex.I * Complex.exp (α * Complex.I))) '' (Icc l r ×ˢ Ioo 0 ε)
    (sector ∩ strip).Nonempty := by
  let δmax := min Real.pi (hi - lo)
  have hmax : 0 < δmax := lt_min Real.pi_pos (sub_pos.mpr hangle)
  let A (δ : ℝ) := s * Real.cos δ
  let B (δ : ℝ) := s * Real.sin δ
  have ha : Continuous A := by dsimp [A]; fun_prop
  have hb : Continuous B := by dsimp [B]; fun_prop
  have hA : {δ | A δ ∈ Ioo l r} ∈ 𝓝 (0 : ℝ) :=
    ha.continuousAt.preimage_mem_nhds (Ioo_mem_nhds
      (by simpa [A] using hs'.1) (by simpa [A] using hs'.2))
  have hB : {δ | B δ ∈ Iio ε} ∈ 𝓝 (0 : ℝ) :=
    hb.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa [B] using hε))
  have hzero : (0 : ℝ) ∈ closure (Ioo 0 δmax) := by
    rw [closure_Ioo hmax.ne]
    exact ⟨le_rfl, hmax.le⟩
  obtain ⟨δ, ⟨hδA, hδB⟩, hδ⟩ :=
    mem_closure_iff_nhds.mp hzero _ (inter_mem hA hB)
  have lengths : A δ ∈ Icc l r ∧ B δ ∈ Ioo 0 ε :=
    ⟨⟨hδA.1.le, hδA.2.le⟩,
      ⟨mul_pos hs.1 (Real.sin_pos_of_pos_of_lt_pi hδ.1
        (hδ.2.trans_le (min_le_left _ _))), hδB⟩⟩
  have δgap : δ < hi - lo := hδ.2.trans_le (min_le_right _ _)
  have angle : α + σ * δ ∈ Ioo lo hi := by
    rcases side with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      constructor <;> linarith [hδ.1]
  refine ⟨p + s • Complex.exp ((↑(α + σ * δ) : ℂ) * Complex.I),
    ⟨(s, α + σ * δ), ⟨hs, angle⟩, rfl⟩, ⟨(A δ, B δ), lengths, ?_⟩⟩
  dsimp only
  rw [exp_signed_turn α δ σ (side.imp And.right And.right)]
  simp only [A, B, Complex.real_smul]
  push_cast
  ring

/-- A fixed interior point of a bounding ray has arbitrarily
small positive inward normal offsets lying in the sector. -/
theorem sector_meets_normal_offsets (p : ℂ) {ρ ε lo hi α s σ : ℝ}
    (hε : 0 < ε) (hangle : lo < hi)
    (side : (α = lo ∧ σ = 1) ∨ (α = hi ∧ σ = -1)) (hs : s ∈ Ioo 0 ρ) :
    ∃ t ∈ Ioo (0 : ℝ) ε,
      p + s • Complex.exp (α * Complex.I) +
        t • ((σ : ℂ) * Complex.I * Complex.exp (α * Complex.I)) ∈
        (fun z : ℝ × ℝ => p + z.1 • Complex.exp (z.2 * Complex.I)) ''
          (Ioo 0 ρ ×ˢ Ioo lo hi) := by
  let R (δ : ℝ) := s / Real.cos δ
  let B (δ : ℝ) := R δ * Real.sin δ
  have hr : ContinuousAt R 0 := continuousAt_const.div Real.continuous_cos.continuousAt (by simp)
  have hb : ContinuousAt B 0 := hr.mul Real.continuous_sin.continuousAt
  have hR : {δ | R δ ∈ Ioo 0 ρ} ∈ 𝓝 (0 : ℝ) :=
    hr.preimage_mem_nhds (Ioo_mem_nhds (by simpa [R] using hs.1) (by simpa [R] using hs.2))
  have hB : {δ | B δ ∈ Iio ε} ∈ 𝓝 (0 : ℝ) :=
    hb.preimage_mem_nhds (Iio_mem_nhds (by simpa [B] using hε))
  let δmax := min (Real.pi / 2) (hi - lo)
  have hmax : 0 < δmax := lt_min (half_pos Real.pi_pos) (sub_pos.mpr hangle)
  have hzero : (0 : ℝ) ∈ closure (Ioo 0 δmax) := by
    rw [closure_Ioo hmax.ne]
    exact ⟨le_rfl, hmax.le⟩
  obtain ⟨δ, ⟨hδR, hδB⟩, hδ⟩ :=
    mem_closure_iff_nhds.mp hzero _ (inter_mem hR hB)
  have hδπ := hδ.2.trans_le (min_le_left (Real.pi / 2) (hi - lo))
  have hsin := Real.sin_pos_of_pos_of_lt_pi hδ.1 (by linarith [Real.pi_pos])
  have hcos := Real.cos_pos_of_mem_Ioo
    (show δ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [hδ.1, Real.pi_pos], hδπ⟩)
  have scale : R δ * Real.cos δ = s := div_mul_cancel₀ _ hcos.ne'
  have δgap := hδ.2.trans_le (min_le_right (Real.pi / 2) (hi - lo))
  have angle : α + σ * δ ∈ Ioo lo hi := by
    rcases side with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      constructor <;> linarith [hδ.1]
  refine ⟨B δ, ⟨mul_pos hδR.1 hsin, hδB⟩, ⟨(R δ, α + σ * δ), ⟨hδR, angle⟩, ?_⟩⟩
  dsimp only
  rw [exp_signed_turn α δ σ (side.imp And.right And.right)]
  simp only [B, Complex.real_smul]
  push_cast
  rw [← scale]
  push_cast
  ring

/-- Two inward edge sides belong to the same component whenever
they border one connected sector of the complement. -/
theorem corner_side_components_eq {drawing : Set ℂ} {p x y : ℂ}
    {ρ lo hi s₁ s₂ : ℝ} (hangle : lo < hi) (hr₁ : s₁ ∈ Ioo 0 ρ) (hr₂ : s₂ ∈ Ioo 0 ρ)
    (safe : (fun z : ℝ × ℝ => p + z.1 • Complex.exp (z.2 * Complex.I)) ''
      (Ioo 0 ρ ×ˢ Ioo lo hi) ⊆ drawingᶜ)
    (h₁ : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      p + s₁ • Complex.exp (lo * Complex.I) + t • (Complex.I * Complex.exp (lo * Complex.I))
        ∈ connectedComponentIn drawingᶜ x)
    (h₂ : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      p + s₂ • Complex.exp (hi * Complex.I) + t • (-(Complex.I * Complex.exp (hi * Complex.I)))
        ∈ connectedComponentIn drawingᶜ y) :
    connectedComponentIn drawingᶜ x = connectedComponentIn drawingᶜ y := by
  obtain ⟨ε₁, hε₁, near₁⟩ := h₁
  obtain ⟨ε₂, hε₂, near₂⟩ := h₂
  obtain ⟨t₁, ht₁, sect₁⟩ :=
    sector_meets_normal_offsets p hε₁ hangle (Or.inl ⟨rfl, rfl⟩) hr₁
  obtain ⟨t₂, ht₂, sect₂⟩ :=
    sector_meets_normal_offsets p hε₂ hangle (Or.inr ⟨rfl, rfl⟩) hr₂
  simp only [Complex.ofReal_one, one_mul] at sect₁
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] at sect₂
  have conn : IsConnected ((fun z : ℝ × ℝ => p + z.1 • Complex.exp (z.2 * Complex.I)) ''
      (Ioo 0 ρ ×ˢ Ioo lo hi)) :=
    ((isConnected_Ioo (hr₁.1.trans hr₁.2)).prod (isConnected_Ioo hangle)).image _
      (by fun_prop)
  have same := conn.isPreconnected.subset_connectedComponentIn sect₁ safe sect₂
  exact (connectedComponentIn_eq (near₁ t₁ ht₁)).trans
    ((connectedComponentIn_eq same).trans (connectedComponentIn_eq (near₂ t₂ ht₂)).symm)

#print axioms sector_meets_normal_offsets
#print axioms corner_side_components_eq
#print axioms sector_meets_edge_strip

end Erdos99Local
