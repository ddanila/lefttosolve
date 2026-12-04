import Mathlib

namespace ArtinianHilbert

noncomputable def gradedPiece {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (q : ℕ) : Submodule K (MvPolynomial (Fin n) K ⧸ I) :=
  (MvPolynomial.homogeneousSubmodule (Fin n) K q).map (Ideal.Quotient.mkₐ K I).toLinearMap

lemma finrank_gradedPiece_zero {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (hI : I ≠ ⊤) :
    Module.finrank K (gradedPiece I 0) = 1 := by
  let : Nontrivial (MvPolynomial (Fin n) K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  let f := (Algebra.ofId K (MvPolynomial (Fin n) K ⧸ I)).toLinearMap
  have hf : Function.Injective f := (Algebra.ofId K (MvPolynomial (Fin n) K ⧸ I)).injective
  have hrange : gradedPiece I 0 = LinearMap.range f := by
    rw [gradedPiece, MvPolynomial.homogeneousSubmodule_zero]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hp
      exact ⟨c, (Ideal.Quotient.mkₐ K I).commutes c |>.symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨algebraMap K (MvPolynomial (Fin n) K) c, Submodule.mem_one.mpr ⟨c, rfl⟩,
        (Ideal.Quotient.mkₐ K I).commutes c⟩
  rw [hrange, LinearMap.finrank_range_of_inj hf, Module.finrank_self]

end ArtinianHilbert
