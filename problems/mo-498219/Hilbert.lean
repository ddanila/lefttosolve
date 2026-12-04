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

open MvPolynomial in
noncomputable def gradedMul {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) {f : MvPolynomial (Fin n) K} {e q : ℕ}
    (hf : f.IsHomogeneous e) (he : e ≤ q) : gradedPiece I (q - e) →ₗ[K] gradedPiece I q :=
  ((LinearMap.mulLeft K ((Ideal.Quotient.mkₐ K I) f)).comp (gradedPiece I (q - e)).subtype).codRestrict
    (gradedPiece I q) (by
      intro x
      obtain ⟨p, hp, hpx⟩ := x.property
      refine ⟨f * p, ?_, ?_⟩
      · change (f * p).IsHomogeneous q
        simpa only [Nat.add_sub_of_le he] using (hf.mul hp)
      · change (Ideal.Quotient.mkₐ K I) (f * p) = (Ideal.Quotient.mkₐ K I) f * x.val
        exact (map_mul _ _ _).trans (congrArg (_ * ·) hpx))

open MvPolynomial in
lemma gradedMul_injective {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) {f : MvPolynomial (Fin n) K} {e q : ℕ}
    (hf : f.IsHomogeneous e) (he : e ≤ q) (hreg : ∀ a, f * a ∈ I → a ∈ I) :
    Function.Injective (gradedMul I hf he) := by
  apply (LinearMap.ker_eq_bot).mp
  apply bot_unique
  intro x hx
  obtain ⟨p, _, hpx⟩ := x.property
  have hz : (Ideal.Quotient.mk I) (f * p) = 0 := by
    have h := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    change (Ideal.Quotient.mk I) f * x.val = 0 at h
    change (Ideal.Quotient.mk I) p = x.val at hpx
    rw [map_mul, hpx]
    exact h
  have hm := hreg p (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  exact (Submodule.mem_bot _).mpr (Subtype.ext (hpx.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hm)))

open MvPolynomial in
lemma finrank_adjoin {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K))
    (hI : ∀ a ∈ I, ∀ q : ℕ, homogeneousComponent q a ∈ I)
    {f : MvPolynomial (Fin n) K} {e q : ℕ} (hf : f.IsHomogeneous e)
    (hreg : ∀ a, f * a ∈ I → a ∈ I) :
    Module.finrank K (gradedPiece (I ⊔ Ideal.span {f}) q) +
      (if e ≤ q then Module.finrank K (gradedPiece I (q - e)) else 0) =
        Module.finrank K (gradedPiece I q) := by
  classical
  let J := I ⊔ Ideal.span {f}
  let π := gradedQuotientMap (show I ≤ J from le_sup_left) q
  have hπ : Function.Surjective π := gradedQuotientMap_surjective le_sup_left q
  let : Module.Finite K (gradedPiece I q) :=
    Module.Finite.iff_fg.mpr ((homogeneousSubmodule_fg (Fin n) K q).map (Ideal.Quotient.mkₐ K I).toLinearMap)
  have dim := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hπ, finrank_top] at dim
  have kernel_rep {x : gradedPiece I q} (hx : x ∈ LinearMap.ker π) :
      ∃ p : MvPolynomial (Fin n) K, p.IsHomogeneous q ∧
        (Ideal.Quotient.mkₐ K I) p = x.val ∧ p ∈ J := by
    obtain ⟨p, hp, hpx⟩ := x.property
    refine ⟨p, hp, hpx, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    have h := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    change (Ideal.Quotient.factorₐ K (show I ≤ J from le_sup_left)) x.val = 0 at h
    rw [← hpx] at h
    exact h
  by_cases he : e ≤ q
  · let m := gradedMul I hf he
    have hrange : LinearMap.range m = LinearMap.ker π := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        obtain ⟨p, _, hpy⟩ := y.property
        apply LinearMap.mem_ker.mpr
        apply Subtype.ext
        change (Ideal.Quotient.factorₐ K (show I ≤ J from le_sup_left))
          ((Ideal.Quotient.mkₐ K I) f * y.val) = 0
        change (Ideal.Quotient.mkₐ K I) p = y.val at hpy
        rw [← hpy, ← map_mul]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          ((show Ideal.span {f} ≤ J from le_sup_right) (Ideal.mem_span_singleton.mpr ⟨p, rfl⟩))
      · intro hx
        obtain ⟨p, hp, hpx, hmem⟩ := kernel_rep hx
        obtain ⟨a, ha, hdiff⟩ := by
          simpa only [if_pos he] using homogeneous_mem_adjoin hI hf hp hmem
        refine ⟨⟨(Ideal.Quotient.mkₐ K I) a, ⟨a, ha, rfl⟩⟩, Subtype.ext ?_⟩
        change (Ideal.Quotient.mkₐ K I) f * (Ideal.Quotient.mkₐ K I) a = x.val
        rw [← map_mul, ← hpx]
        exact (Ideal.Quotient.eq.2 hdiff).symm
    rw [← hrange, LinearMap.finrank_range_of_inj (gradedMul_injective I hf he hreg)] at dim
    simpa only [if_pos he] using dim
  · have hker : LinearMap.ker π = ⊥ := by
      apply bot_unique
      intro x hx
      obtain ⟨p, hp, hpx, hmem⟩ := kernel_rep hx
      have hpI : p ∈ I := by simpa only [if_neg he] using homogeneous_mem_adjoin hI hf hp hmem
      exact (Submodule.mem_bot _).mpr (Subtype.ext (hpx.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hpI)))
    rw [hker, finrank_bot] at dim
    simpa only [if_neg he] using dim

open MvPolynomial in
lemma homogeneous_adjoin {K σ : Type*} [Field K] {I : Ideal (MvPolynomial σ K)}
    (hI : ∀ a ∈ I, ∀ q : ℕ, homogeneousComponent q a ∈ I)
    {f : MvPolynomial σ K} {e : ℕ} (hf : f.IsHomogeneous e) :
    ∀ a ∈ I ⊔ Ideal.span {f}, ∀ q : ℕ, homogeneousComponent q a ∈ I ⊔ Ideal.span {f} := by
  intro a ha q
  obtain ⟨i, hi, b, hb, rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
  rw [map_add, component_mul_homogeneous hf]
  apply Ideal.add_mem _
  · exact (show I ≤ I ⊔ Ideal.span {f} from le_sup_left) (hI i hi q)
  · split_ifs
    · exact (show Ideal.span {f} ≤ I ⊔ Ideal.span {f} from le_sup_right)
        (Ideal.mem_span_singleton.mpr ⟨_, rfl⟩)
    · exact Ideal.zero_mem _

open scoped PowerSeries in
noncomputable def hilbertSeries {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) : ℤ⟦X⟧ :=
  PowerSeries.mk fun q => (Module.finrank K (gradedPiece I q) : ℤ)

open MvPolynomial PowerSeries
open scoped PowerSeries

lemma hilbertSeries_adjoin {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K))
    (hI : ∀ a ∈ I, ∀ q : ℕ, homogeneousComponent q a ∈ I)
    {f : MvPolynomial (Fin n) K} {e : ℕ} (hf : f.IsHomogeneous e)
    (hreg : ∀ a, f * a ∈ I → a ∈ I) :
    hilbertSeries (I ⊔ Ideal.span {f}) = (1 - PowerSeries.X ^ e) * hilbertSeries I := by
  ext q
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul']
  simp only [hilbertSeries, coeff_mk]
  have dim := finrank_adjoin I hI (q := q) hf hreg
  split_ifs at dim ⊢ <;> omega

noncomputable def prefixIdeal {K : Type*} [Field K] {n d : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (f : Fin d → MvPolynomial (Fin n) K)
    (j : ℕ) : Ideal (MvPolynomial (Fin n) K) :=
  I ⊔ Ideal.span {a | ∃ i : Fin d, i.val < j ∧ a = f i}

@[simp] lemma prefixIdeal_zero {K : Type*} [Field K] {n d : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (f : Fin d → MvPolynomial (Fin n) K) :
    prefixIdeal I f 0 = I := by simp [prefixIdeal]

lemma prefixIdeal_succ {K : Type*} [Field K] {n d : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (f : Fin d → MvPolynomial (Fin n) K)
    (j : ℕ) (hj : j < d) :
    prefixIdeal I f (j + 1) = prefixIdeal I f j ⊔ Ideal.span {f ⟨j, hj⟩} := by
  have split : {a | ∃ i : Fin d, i.val < j + 1 ∧ a = f i} =
      {a | ∃ i : Fin d, i.val < j ∧ a = f i} ∪ {f ⟨j, hj⟩} := by
    ext a
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
      · exact Or.inl ⟨i, h, rfl⟩
      · exact Or.inr (congrArg f (Fin.ext h))
    · rintro (⟨i, hi, rfl⟩ | ha)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨⟨j, hj⟩, Nat.lt_succ_self j, ha⟩
  rw [prefixIdeal, prefixIdeal, split, Ideal.span_union, sup_assoc]

open scoped BigOperators in
lemma hilbertSeries_prefix {K : Type*} [Field K] {n d : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (f : Fin d → MvPolynomial (Fin n) K)
    (degree : ℕ → ℕ)
    (hI : ∀ a ∈ I, ∀ q : ℕ, homogeneousComponent q a ∈ I)
    (hf : ∀ i : Fin d, (f i).IsHomogeneous (degree i.val))
    (hreg : ∀ i (a : MvPolynomial (Fin n) K),
      f i * a ∈ prefixIdeal I f i.val → a ∈ prefixIdeal I f i.val)
    (j : ℕ) (hj : j ≤ d) :
    (∀ a ∈ prefixIdeal I f j, ∀ q : ℕ, homogeneousComponent q a ∈ prefixIdeal I f j) ∧
      hilbertSeries (prefixIdeal I f j) =
        (∏ i ∈ Finset.range j, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ degree i)) * hilbertSeries I := by
  induction j with
  | zero => simpa using hI
  | succ j ih =>
    have hjd : j < d := Nat.lt_of_succ_le hj
    obtain ⟨hprev, hseries⟩ := ih (Nat.le_of_lt hjd)
    let i : Fin d := ⟨j, hjd⟩
    rw [prefixIdeal_succ I f j hjd]
    refine ⟨homogeneous_adjoin hprev (hf i), ?_⟩
    rw [hilbertSeries_adjoin _ hprev (hf i) (hreg i), hseries, Finset.prod_range_succ]
    change (1 - (PowerSeries.X : ℤ⟦X⟧) ^ degree j) * _ = _
    ring

end ArtinianHilbert
