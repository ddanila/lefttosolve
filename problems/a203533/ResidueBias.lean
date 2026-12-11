import Mathlib

open scoped BigOperators

namespace A203533

/-- The residue-pair sum counts ordered pairs, including the diagonal. -/
theorem ordered_pair_count {R V : Type} [Fintype R] [DecidableEq R]
    [DecidableEq V] (s : Finset V) (label : V → R) (flip : R → R) :
    ((s ×ˢ s).filter (fun xy => label xy.2 = flip (label xy.1))).card =
      ∑ r : R, (s.filter (fun x => label x = r)).card *
        (s.filter (fun y => label y = flip r)).card := by
  let box (r : R) := (s.filter (fun x => label x = r)) ×ˢ
    (s.filter (fun y => label y = flip r))
  have hdis : ((Finset.univ : Finset R) : Set R).PairwiseDisjoint box := by
    intro r _ t _ hne
    apply Finset.disjoint_left.mpr
    intro xy hr ht
    have hr' := (Finset.mem_filter.mp (Finset.mem_product.mp hr).1).2
    have ht' := (Finset.mem_filter.mp (Finset.mem_product.mp ht).1).2
    exact hne (hr'.symm.trans ht')
  have hunion : (s ×ˢ s).filter (fun xy => label xy.2 = flip (label xy.1)) =
      (Finset.univ : Finset R).biUnion box := by
    ext xy
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ,
      true_and, box]
    constructor
    · rintro ⟨⟨hx, hy⟩, h⟩
      exact ⟨label xy.1, ⟨hx, rfl⟩, hy, h⟩
    · rintro ⟨r, ⟨hx, hxr⟩, hy, hyr⟩
      exact ⟨⟨hx, hy⟩, hxr ▸ hyr⟩
  rw [hunion, Finset.card_biUnion hdis]
  simp only [box, Finset.card_product]

/-- Centering the counts leaves the excess over the uniform
opposite-pair count as a reflected covariance. -/
theorem center_opposite_pairs {R : Type} [Fintype R] (flip : Equiv.Perm R)
    (count : R → ℝ) (mean : ℝ)
    (hmean : ∑ r, (count r - mean) = 0) :
    (∑ r, count r * count (flip r)) =
      (Fintype.card R : ℝ) * mean^2 +
        ∑ r, (count r - mean) * (count (flip r) - mean) := by
  have hflip : (∑ r, (count (flip r) - mean)) = 0 := by
    exact (Equiv.sum_comp flip (fun r => count r - mean)).trans hmean
  calc
    (∑ r, count r * count (flip r)) =
      ∑ r, (mean^2 + mean * (count r - mean) +
        mean * (count (flip r) - mean) +
        (count r - mean) * (count (flip r) - mean)) := by
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, Finset.card_univ, hmean, hflip, mul_zero, add_zero]

/-- The expected prime-deletion bias has the stated squared mass,
where units are the reduced residue classes. -/
theorem deletion_bias_mass {R : Type} [Fintype R] [DecidableEq R]
    (units : Finset R) (hu : units.Nonempty) (scale : ℝ) :
    let q := (Fintype.card R : ℝ)
    let phi := (units.card : ℝ)
    (∑ r : R, (scale * (1/q - if r ∈ units then 1/phi else 0))^2) =
      scale^2 * (1/phi - 1/q) := by
  intro q phi
  have hphi : phi ≠ 0 := by
    dsimp [phi]
    exact_mod_cast (Finset.card_pos.mpr hu).ne'
  have hq : q ≠ 0 := by
    dsimp [q]
    have h := Finset.card_le_univ units
    exact_mod_cast (Nat.pos_of_ne_zero (show Fintype.card R ≠ 0 by
      have := Finset.card_pos.mpr hu
      omega)).ne'
  let a := (scale * (1/q - 1/phi))^2
  let b := (scale * (1/q))^2
  calc
    (∑ r : R, (scale * (1/q - if r ∈ units then 1/phi else 0))^2) =
      ∑ r : R, (if r ∈ units then a else b) := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : r ∈ units <;> simp [hr, a, b]
    _ = phi*a + (q-phi)*b := by
      rw [Finset.sum_ite]
      have hset : Finset.univ.filter (fun r => r ∈ units) = units := by ext; simp
      simp only [hset, Finset.sum_const, nsmul_eq_mul]
      have hcounts := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset R)) (fun r => r ∈ units)
      rw [hset, Finset.card_univ] at hcounts
      have he : (((Finset.univ : Finset R).filter (fun r => r ∉ units)).card : ℝ) = q-phi := by
        dsimp [q, phi]
        exact sub_eq_of_eq_add (by exact_mod_cast hcounts.symm.trans (Nat.add_comm _ _)) |>.symm
      rw [he]
    _ = _ := by
      dsimp [a, b]
      field_simp
      ring

#print axioms ordered_pair_count
#print axioms center_opposite_pairs
#print axioms deletion_bias_mass

end A203533
