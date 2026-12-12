import Mathlib

namespace Erdos99Local

open Set Filter
open scoped Topology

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
  have cosEq : Real.cos (σ * δ) = Real.cos δ := by
    rcases side with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  have sinEq : Real.sin (σ * δ) = σ * Real.sin δ := by
    rcases side with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  refine ⟨p + s • Complex.exp ((↑(α + σ * δ) : ℂ) * Complex.I),
    ⟨(s, α + σ * δ), ⟨hs, angle⟩, rfl⟩, ⟨(A δ, B δ), lengths, ?_⟩⟩
  dsimp only
  have turn : Complex.exp ((↑(σ * δ) : ℂ) * Complex.I) =
      (↑(Real.cos δ) : ℂ) + ↑(σ * Real.sin δ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cosEq, sinEq]
  rw [show ((α + σ * δ : ℝ) : ℂ) * Complex.I =
    (α : ℂ) * Complex.I + ((σ * δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, turn]
  simp only [A, B, Complex.real_smul]
  push_cast
  ring

#print axioms sector_meets_edge_strip

end Erdos99Local
