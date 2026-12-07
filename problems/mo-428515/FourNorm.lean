import Mathlib

namespace LTS.MO428515

open scoped IsMulCommutative

def fourNorm {R : Type*} [Ring R] (a : R) : R := 1 + a + a^2 + a^3

/-- A commuting progression of four passing elements controls the square of its step. -/
theorem fourNorm_progression {R : Type*} [CommRing R] (t h : R)
    (hh : h^4 = 1)
    (p₀ : fourNorm t = 0) (p₁ : fourNorm (t*h) = 0)
    (p₂ : fourNorm (t*h^2) = 0) (p₃ : fourNorm (t*h^3) = 0) :
    2*(h^2-1) = 0 := by
  unfold fourNorm at p₀ p₁ p₂ p₃
  have two : 1 + t*h^2 + t^2 + t^3*h^2 = 0 := by
    linear_combination p₂ - (t^2+t^3*h^2)*hh
  have three : 1 + t*h^3 + t^2*h^2 + t^3*h = 0 := by
    linear_combination p₃ - (t^2*h^2+t^3*h*(h^4+1))*hh
  linear_combination h^2*(p₀+p₁) - two - three - (t^2+t^3*h)*hh

/-- The progression identity applies to commuting matrices in any ring. -/
theorem fourNorm_progression_of_commute {R : Type*} [Ring R] (t h : R)
    (comm : Commute t h) (hh : h^4 = 1)
    (p₀ : fourNorm t = 0) (p₁ : fourNorm (t*h) = 0)
    (p₂ : fourNorm (t*h^2) = 0) (p₃ : fourNorm (t*h^3) = 0) :
    2*(h^2-1) = 0 := by
  let S : Set R := {t, h}
  have pairwise : ∀ a ∈ S, ∀ b ∈ S, a*b = b*a := by
    intro a ha b hb
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact comm.eq
    · exact comm.eq.symm
    · rfl
  have := Algebra.isMulCommutative_adjoin ℤ pairwise
  let T : Algebra.adjoin ℤ S := ⟨t, Algebra.subset_adjoin (by simp [S])⟩
  let H : Algebra.adjoin ℤ S := ⟨h, Algebra.subset_adjoin (by simp [S])⟩
  have result := fourNorm_progression T H (Subtype.ext hh)
    (Subtype.ext p₀) (Subtype.ext p₁) (Subtype.ext p₂) (Subtype.ext p₃)
  have eq := congrArg (Algebra.adjoin ℤ S).val result
  simpa only [map_mul, map_sub, map_pow, map_one, map_zero, map_ofNat, show (Algebra.adjoin ℤ S).val H = h from rfl] using eq

theorem pow_four_of_fourNorm_zero {R : Type*} [Ring R] {a : R}
    (pass : fourNorm a = 0) : a^4 = 1 := by
  calc
    a^4 = (a-1)*fourNorm a + 1 := by unfold fourNorm; noncomm_ring
    _ = 1 := by rw [pass, mul_zero, zero_add]

open scoped BigOperators

/-- An abelian family that commutes with the shifts contains a nonempty subproduct
whose square displacement is annihilated by two. -/
theorem exists_subproduct_square_displacement (κ : Type) [Finite κ] :
    ∃ (ι : Type) (_ : Fintype ι), ∀ {G R : Type} [CommGroup G] [Ring R]
      (ρ : G →* Rˣ) (shift : κ → Rˣ),
      (∀ c g, Commute (shift c : R) (ρ g : R)) →
      (∀ x, ∃ c, fourNorm ((shift c : R) * (ρ x : R)) = 0) →
      ∀ f : ι → G, ∃ s : Finset ι, s.Nonempty ∧
        2 * ((ρ (∏ i ∈ s, f i) : R)^2 - 1) = 0 := by
  classical
  obtain ⟨ι, fin, hj⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin 4) κ
  refine ⟨ι, fin, ?_⟩
  intro G R _ _ ρ shift commute cover f
  let word (v : ι → Fin 4) := ∏ i, f i ^ (v i).val
  let C (v : ι → Fin 4) := (cover (word v)).choose
  obtain ⟨l, c, hc⟩ := hj C
  let s : Finset ι := Finset.univ.filter (fun i => l.idxFun i = none)
  obtain ⟨i, hi⟩ := l.proper
  refine ⟨s, ⟨i, by simp [s, hi]⟩, ?_⟩
  let g := ∏ i ∈ s, f i
  have line (a : Fin 4) : word (l a) = word (l 0) * g^a.val := by
    dsimp only [word, g]
    rw [← Finset.prod_pow, ← Finset.prod_compl_mul_prod s, ← Finset.prod_compl_mul_prod s]
    have fixed : ∏ i ∈ sᶜ, f i ^ (l a i).val = ∏ i ∈ sᶜ, f i ^ (l 0 i).val := by
      apply Finset.prod_congr rfl
      intro i hi
      have ne : l.idxFun i ≠ none := by simpa [s] using hi
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists.mp ne
      rw [Combinatorics.Line.apply_some hb.symm, Combinatorics.Line.apply_some hb.symm]
    have moving (a : Fin 4) : ∏ i ∈ s, f i ^ (l a i).val = ∏ i ∈ s, f i ^ a.val := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [l.apply_none _ _ (by simpa [s] using hi)]
    rw [fixed, moving a, moving 0]
    simp
  let t : R := (shift c : R) * (ρ (word (l 0)) : R)
  let h : R := (ρ g : R)
  have passes (a : Fin 4) : fourNorm (t*h^a.val) = 0 := by
    have help := (cover (word (l a))).choose_spec
    change fourNorm ((shift (C (l a)) : R) * (ρ (word (l a)) : R)) = 0 at help
    rw [hc a, line a, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, ← mul_assoc] at help
    exact help
  have related : Commute t h := by
    have mapsCommute : Commute (ρ (word (l 0)) : R) (ρ g : R) := by
      have eq := congrArg (fun x : G => (ρ x : R)) (mul_comm (word (l 0)) g)
      simpa only [map_mul, Units.val_mul, Commute, SemiconjBy] using eq
    exact (commute c g).mul_left mapsCommute
  have pass₀ : fourNorm t = 0 := by simpa using passes 0
  have pass₁ : fourNorm (t*h) = 0 := by simpa using passes 1
  have ht := pow_four_of_fourNorm_zero pass₀
  have hh : h^4 = 1 := by
    simpa [related.mul_pow, ht] using pow_four_of_fourNorm_zero pass₁
  exact fourNorm_progression_of_commute t h related hh pass₀ pass₁ (passes 2) (passes 3)

/-- The error when a passing action is multiplied by a commuting involution. -/
theorem fourNorm_involution_twist {R : Type*} [Ring R] {g c : R}
    (comm : Commute c g) (hc : c^2 = 1) :
    fourNorm (g*c) = fourNorm g + (c-1)*g*(1+g^2) := by
  have hc₃ : c^3 = c := by rw [show (3 : ℕ) = 2+1 by decide, pow_succ, hc, one_mul]
  unfold fourNorm
  rw [comm.symm.mul_pow, comm.symm.mul_pow, hc, hc₃, mul_one, comm.symm.eq,
    (comm.pow_right 3).symm.eq]
  noncomm_ring

#print axioms fourNorm_involution_twist
#print axioms exists_subproduct_square_displacement

end LTS.MO428515
