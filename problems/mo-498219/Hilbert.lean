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

noncomputable def gradedQuotientMap {K : Type*} [Field K] {n : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)} (hIJ : I ≤ J) (q : ℕ) :
    gradedPiece I q →ₗ[K] gradedPiece J q :=
  ((Ideal.Quotient.factorₐ K hIJ).toLinearMap.comp (gradedPiece I q).subtype).codRestrict
    (gradedPiece J q) (by
      intro x
      obtain ⟨p, hp, hpx⟩ := x.property
      refine ⟨p, hp, ?_⟩
      change (Ideal.Quotient.mkₐ K J) p = (Ideal.Quotient.factorₐ K hIJ) x.val
      rw [← hpx]
      rfl)

lemma gradedQuotientMap_surjective {K : Type*} [Field K] {n : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)} (hIJ : I ≤ J) (q : ℕ) :
    Function.Surjective (gradedQuotientMap hIJ q) := by
  intro x
  obtain ⟨p, hp, hpx⟩ := x.property
  refine ⟨⟨(Ideal.Quotient.mkₐ K I) p, ⟨p, hp, rfl⟩⟩, Subtype.ext ?_⟩
  exact hpx

open MvPolynomial Finset in
lemma component_mul_homogeneous {K σ : Type*} [Field K]
    {f a : MvPolynomial σ K} {e q : ℕ} (hf : f.IsHomogeneous e) :
    homogeneousComponent q (f * a) = if e ≤ q then f * homogeneousComponent (q - e) a else 0 := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent a]
  rw [mul_sum, map_sum]
  have component (i : ℕ) : homogeneousComponent q (f * homogeneousComponent i a) =
      if q = e + i then f * homogeneousComponent i a else 0 :=
    homogeneousComponent_of_mem (hf.mul (homogeneousComponent_isHomogeneous i a))
  simp_rw [component]
  by_cases he : e ≤ q
  · have eq (i : ℕ) : q = e + i ↔ i = q - e := by omega
    simp_rw [eq]
    rw [Finset.sum_ite_eq', if_pos he]
    split_ifs with h
    · rfl
    · have hlt : a.totalDegree < q - e := by simp only [Finset.mem_range] at h; omega
      rw [homogeneousComponent_eq_zero (q - e) a hlt, mul_zero]
  · rw [if_neg he]
    have hne (i : ℕ) : q ≠ e + i := by omega
    simp [hne]

open MvPolynomial in
lemma homogeneous_mem_adjoin {K σ : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)}
    (hI : ∀ a ∈ I, ∀ q : ℕ, homogeneousComponent q a ∈ I)
    {f p : MvPolynomial σ K} {e q : ℕ} (hf : f.IsHomogeneous e) (hp : p.IsHomogeneous q)
    (hmem : p ∈ I ⊔ Ideal.span {f}) :
    if e ≤ q then ∃ a : MvPolynomial σ K, a.IsHomogeneous (q - e) ∧ p - f * a ∈ I
    else p ∈ I := by
  obtain ⟨i, hi, b, hb, hsum⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hb
  have hproj := congrArg (homogeneousComponent q) hsum
  rw [map_add, homogeneousComponent_eq_self hp, component_mul_homogeneous hf] at hproj
  by_cases he : e ≤ q
  · rw [if_pos he] at hproj ⊢
    refine ⟨homogeneousComponent (q - e) a, homogeneousComponent_isHomogeneous _ _, ?_⟩
    rw [← hproj, add_sub_cancel_right]
    exact hI i hi q
  · rw [if_neg he, add_zero] at hproj
    rw [if_neg he, ← hproj]
    exact hI i hi q

end ArtinianHilbert
