import Mathlib

namespace MO300462

section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

noncomputable def chainProjection (T : Module.End K V) (v : V)
    (last : ℕ) (topCoordinate : V →ₗ[K] K) : Module.End K V :=
  ∑ j ∈ Finset.range (last + 1),
    (topCoordinate.comp (T ^ (last - j))).smulRight ((T ^ j) v)

theorem chainProjection_apply (T : Module.End K V) (v : V)
    (last : ℕ) (topCoordinate : V →ₗ[K] K) (x : V) :
    chainProjection T v last topCoordinate x =
      ∑ j ∈ Finset.range (last + 1), topCoordinate ((T ^ (last - j)) x) • (T ^ j) v := by
  simp [chainProjection, LinearMap.sum_apply]

theorem chainProjection_commutes (T : Module.End K V) (v : V)
    (last : ℕ) (topCoordinate : V →ₗ[K] K) (hnil : T ^ (last + 1) = 0) (x : V) :
    chainProjection T v last topCoordinate (T x) = T (chainProjection T v last topCoordinate x) := by
  simp only [chainProjection_apply, map_sum, map_smul]
  rw [Finset.sum_range_succ' (n := last), Finset.sum_range_succ (n := last)]
  have first : topCoordinate ((T ^ (last - 0)) (T x)) • (T ^ 0) v = 0 := by
    rw [Nat.sub_zero, ← Module.End.mul_apply, ← pow_succ, hnil]
    simp
  have final : topCoordinate ((T ^ (last - last)) x) • T ((T ^ last) v) = 0 := by
    rw [← Module.End.mul_apply, ← pow_succ', hnil]
    simp
  rw [first, final]
  simp only [add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hidx : last - (j + 1) + 1 = last - j := by
    have := Finset.mem_range.mp hj
    omega
  rw [← Module.End.mul_apply, ← pow_succ, hidx,
    ← Module.End.mul_apply, ← pow_succ']

theorem chainProjection_fixes (T : Module.End K V) (v : V)
    (last : ℕ) (topCoordinate : V →ₗ[K] K) (hnil : T ^ (last + 1) = 0)
    (htop : topCoordinate ((T ^ last) v) = 1)
    (hlower : ∀ l < last, topCoordinate ((T ^ l) v) = 0)
    {i : ℕ} (hi : i ≤ last) :
    chainProjection T v last topCoordinate ((T ^ i) v) = (T ^ i) v := by
  rw [chainProjection_apply, Finset.sum_eq_single i]
  · have hidx : last - i + i = last := by omega
    rw [← Module.End.mul_apply, ← pow_add, hidx, htop, one_smul]
  · intro j hj hji
    have hj' := Finset.mem_range.mp hj
    rw [← Module.End.mul_apply, ← pow_add]
    rcases lt_or_gt_of_ne hji with hji | hij
    · have hidx : last + 1 ≤ last - j + i := by omega
      rw [pow_eq_zero_of_le hidx hnil]
      simp
    · rw [hlower _ (by omega), zero_smul]
  · intro hn
    exact (hn (Finset.mem_range.mpr (by omega))).elim

theorem chainProjection_idempotent (T : Module.End K V) (v : V)
    (last : ℕ) (topCoordinate : V →ₗ[K] K) (hnil : T ^ (last + 1) = 0)
    (htop : topCoordinate ((T ^ last) v) = 1)
    (hlower : ∀ l < last, topCoordinate ((T ^ l) v) = 0) :
    chainProjection T v last topCoordinate * chainProjection T v last topCoordinate =
      chainProjection T v last topCoordinate := by
  ext x
  rw [Module.End.mul_apply, chainProjection_apply T v last topCoordinate x, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul, chainProjection_fixes T v last topCoordinate hnil htop hlower]
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)

theorem chainProjection_range (T : Module.End K V) (v : V)
    (last : ℕ) (topCoordinate : V →ₗ[K] K) (hnil : T ^ (last + 1) = 0)
    (htop : topCoordinate ((T ^ last) v) = 1)
    (hlower : ∀ l < last, topCoordinate ((T ^ l) v) = 0) :
    LinearMap.range (chainProjection T v last topCoordinate) =
      Submodule.span K {x | ∃ i ≤ last, (T ^ i) v = x} := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [chainProjection_apply]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨j, Nat.le_of_lt_succ (Finset.mem_range.mp hj), rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨_, chainProjection_fixes T v last topCoordinate hnil htop hlower hi⟩

end

end MO300462
