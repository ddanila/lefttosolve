import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace A398490

/-- Pairwise sign separation forces each factor of a product relation to have
two-power order. Each step doubles the exponents and removes a factor. -/
theorem phase_two_power {ι G : Type*} [CommGroup G] (z : ι → G) (t : ι)
    (separate : ∀ j ≠ t, ∃ f : G →* G,
      f (z t) = z t ∧ f (z j) = (z j)⁻¹ ∧
        ∀ l, f (z l) = z l ∨ f (z l) = (z l)⁻¹)
    (s : Finset ι) (ht : t ∈ s) (n : ℕ)
    (hprod : ∏ l ∈ s, z l ^ (2 ^ n : ℕ) = 1) :
    ∃ m : ℕ, z t ^ (2 ^ m : ℕ) = 1 := by
  classical
  induction s using Finset.strongInduction generalizing n with
  | H s ih =>
    by_cases hs : s = {t}
    · subst s
      exact ⟨n, by simpa using hprod⟩
    obtain ⟨j, hj, hjt⟩ : ∃ j ∈ s, j ≠ t := by
      by_contra! h
      exact hs (Finset.eq_singleton_iff_unique_mem.mpr ⟨ht, h⟩)
    obtain ⟨f, hft, hfj, hf⟩ := separate j hjt
    let keep := s.filter (fun l => l ≠ j ∧ f (z l) = z l)
    have hkeep : ∀ l ∈ s,
        (z l ^ (2 ^ n : ℕ)) * f (z l ^ (2 ^ n : ℕ)) =
          if l ∈ keep then z l ^ (2 ^ (n + 1) : ℕ) else 1 := by
      intro l hl
      rw [map_pow]
      by_cases hk : l ∈ keep
      · have hfixed := (Finset.mem_filter.mp hk).2.2
        rw [if_pos hk, hfixed, ← pow_add, pow_succ, Nat.mul_two]
      · have hinv : f (z l) = (z l)⁻¹ := by
          by_cases hlj : l = j
          · simpa [hlj] using hfj
          · rcases hf l with hfixed | hinv
            · exact (hk (Finset.mem_filter.mpr ⟨hl, hlj, hfixed⟩)).elim
            · exact hinv
        rw [if_neg hk, hinv, inv_pow, mul_inv_cancel]
    have hprod' : (∏ l ∈ keep, z l ^ (2 ^ (n + 1) : ℕ)) = 1 := by
      calc
        _ = ∏ l ∈ s, if l ∈ keep then z l ^ (2 ^ (n + 1) : ℕ) else 1 := by
          rw [← Finset.prod_filter]
          have he : s.filter (fun l => l ∈ keep) = keep := by
            ext l
            simp only [Finset.mem_filter]
            exact and_iff_right_of_imp (fun hl => Finset.filter_subset _ _ hl)
          rw [he]
        _ = ∏ l ∈ s, (z l ^ (2 ^ n : ℕ)) * f (z l ^ (2 ^ n : ℕ)) :=
          Finset.prod_congr rfl (fun l hl => (hkeep l hl).symm)
        _ = 1 := by rw [Finset.prod_mul_distrib, ← map_prod, hprod, map_one, mul_one]
    have hstrict : keep ⊂ s := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.filter_subset _ _, fun he => ?_⟩
      have hj' : j ∈ keep := he.symm ▸ hj
      exact (Finset.mem_filter.mp hj').2.1 rfl
    exact ih keep hstrict (Finset.mem_filter.mpr ⟨ht, hjt.symm, hft⟩) _ hprod'

/-- Opposite signs suffice for separation, since inversion reverses every
sign and preserves products in a commutative group. -/
theorem phase_two_power_of_opposite_signs {ι G : Type*} [CommGroup G] (z : ι → G) (t : ι)
    (separate : ∀ j ≠ t, ∃ f : G →* G,
      ((f (z t) = z t ∧ f (z j) = (z j)⁻¹) ∨
        (f (z t) = (z t)⁻¹ ∧ f (z j) = z j)) ∧
      ∀ l, f (z l) = z l ∨ f (z l) = (z l)⁻¹)
    (s : Finset ι) (ht : t ∈ s) (hprod : ∏ l ∈ s, z l = 1) :
    ∃ m : ℕ, z t ^ (2 ^ m : ℕ) = 1 := by
  refine phase_two_power z t (fun j hj => ?_) s ht 0 (by simpa using hprod)
  obtain ⟨f, hpair, hall⟩ := separate j hj
  rcases hpair with ⟨ht', hj'⟩ | ⟨ht', hj'⟩
  · exact ⟨f, ht', hj', hall⟩
  let g : G →* G :=
    { toFun := fun x => (f x)⁻¹
      map_one' := by simp
      map_mul' := fun x y => by simp [mul_inv_rev, mul_comm] }
  refine ⟨g, ?_, ?_, fun l => ?_⟩
  · change (f (z t))⁻¹ = z t
    simp [ht']
  · change (f (z j))⁻¹ = (z j)⁻¹
    rw [hj']
  · rcases hall l with hl | hl
    · right
      change (f (z l))⁻¹ = (z l)⁻¹
      rw [hl]
    · left
      change (f (z l))⁻¹ = z l
      simp [hl]

end A398490
