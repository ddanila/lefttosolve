import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2

namespace OMA.MO141190

open Matrix
open Matrix.SpecialLinearGroup

/-- Integer multiples of a parameter give the corresponding powers of a
transvection. -/
def transvectionFromInt {R : Type*} [CommRing R] {i j : Fin 2}
    (hij : i ≠ j) (c : R) : Multiplicative ℤ →* Matrix.SpecialLinearGroup (Fin 2) R where
  toFun n := transvection hij ((Multiplicative.toAdd n : ℤ) * c)
  map_one' := by simp
  map_mul' m n := by
    change transvection hij (((Multiplicative.toAdd m + Multiplicative.toAdd n : ℤ) : R) * c) = _
    rw [Int.cast_add, add_mul, transvection_add]

theorem transvection_zpow {R : Type*} [CommRing R] {i j : Fin 2}
    (hij : i ≠ j) (c : R) (n : ℤ) :
    transvection hij c ^ n = transvection hij ((n : R) * c) := by
  let g := transvectionFromInt hij c
  have hg : g (Multiplicative.ofAdd 1) = transvection hij c := by
    simp [g, transvectionFromInt]
  rw [← hg, ← map_zpow]
  change transvection hij (((n • (1 : ℤ) : ℤ) : R) * c) = _
  simp

private theorem abs_lt_abs_add_twice_mul {x y n : ℤ} (hxy : |x| < |y|) (hn : n ≠ 0) :
    |y| < |x + (n * 2) * y| := by
  have hnabs := Int.one_le_abs hn
  have hscale : 2 * |y| ≤ |(n * 2) * y| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)]
    nlinarith [abs_nonneg y]
  have htriangle := abs_add_le (x + (n * 2) * y) (-x)
  have heq : x + (n * 2) * y + -x = (n * 2) * y := by ring
  rw [heq, abs_neg] at htriangle
  linarith

private theorem smul_transvection_coord {R : Type*} [CommRing R] {i j : Fin 2}
    (hij : i ≠ j) (c : R) (v : Fin 2 → R) :
    (transvection hij c • v) i = v i + c * v j ∧
      (transvection hij c • v) j = v j := by
  simp [Matrix.SpecialLinearGroup.smul_def, transvection_coe, add_mulVec, single_mulVec_eq, hij.symm]

/-- Every nonzero integer power sends vectors dominated by the source
coordinate into the cone dominated by the target coordinate. -/
theorem transvectionFromInt_cone {i j : Fin 2} (hij : i ≠ j)
    (n : Multiplicative ℤ) (hn : n ≠ 1) (v : Fin 2 → ℤ)
    (hv : |v i| < |v j|) :
    |(transvectionFromInt hij (2 : ℤ) n • v) j| < |(transvectionFromInt hij (2 : ℤ) n • v) i| := by
  change |(transvection hij (Multiplicative.toAdd n * 2) • v) j| <
    |(transvection hij (Multiplicative.toAdd n * 2) • v) i|
  obtain ⟨hi, hj⟩ := smul_transvection_coord hij (Multiplicative.toAdd n * 2) v
  rw [hi, hj]
  exact abs_lt_abs_add_twice_mul hv (show Multiplicative.toAdd n ≠ 0 from hn)

private def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

private theorem eq_other {i j : Fin 2} (h : i ≠ j) : j = other i := by
  fin_cases i <;> fin_cases j <;> simp_all [other]

private theorem ne_other (i : Fin 2) : i ≠ other i := by
  fin_cases i <;> decide

/-- The upper and lower integer transvections with parameter 2. -/
def integerTransvection (i : Fin 2) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  transvection (ne_other i) 2

open Cardinal
open scoped Function Pointwise

/-- The two integer transvections freely generate their subgroup. -/
theorem injective_integer_transvection_lift :
    Function.Injective (FreeGroup.lift integerTransvection) := by
  let f (i : Fin 2) : FreeGroup Unit →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    FreeGroup.lift fun _ => integerTransvection i
  have heq : FreeGroup.lift integerTransvection =
      (Monoid.CoprodI.lift f).comp freeGroupEquivCoprodI.toMonoidHom := by
    ext i
    simp [f]
  rw [heq, MonoidHom.coe_comp]
  apply Function.Injective.comp _ freeGroupEquivCoprodI.injective
  let cone (i : Fin 2) : Set (Fin 2 → ℤ) := {v | |v (other i)| < |v i|}
  apply Monoid.CoprodI.lift_injective_of_ping_pong f _ cone
  · intro i
    refine ⟨Pi.single i 1, ?_⟩
    change |(Pi.single i 1 : Fin 2 → ℤ) (other i)| < |(Pi.single i 1 : Fin 2 → ℤ) i|
    simp [Pi.single_eq_of_ne (ne_other i).symm]
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro v hi hj
    change |v (other i)| < |v i| at hi
    change |v (other j)| < |v j| at hj
    rw [← eq_other hij] at hi
    rw [← eq_other hij.symm] at hj
    exact (lt_asymm hi) hj
  · intro i j hij
    refine FreeGroup.freeGroupUnitEquivInt.forall_congr_left.mpr ?_
    intro n hn
    change FreeGroup.lift (fun _ : Unit => integerTransvection i) (FreeGroup.of () ^ n) •
      cone j ⊆ cone i
    simp only [map_zpow, FreeGroup.lift_apply_of]
    have hn0 : n ≠ 0 := by
      rintro rfl
      apply hn
      simp [FreeGroup.freeGroupUnitEquivInt]
    rw [integerTransvection, transvection_zpow]
    rintro _ ⟨v, hv, rfl⟩
    change |v (other j)| < |v j| at hv
    have hv' : |v i| < |v (other i)| := by
      rw [← eq_other hij]
      rw [← eq_other hij.symm] at hv
      exact hv
    exact transvectionFromInt_cone (ne_other i) (Multiplicative.ofAdd n) hn0 v hv'
  · right
    refine ⟨0, ?_⟩
    rw [FreeGroup.freeGroupUnitEquivInt.cardinal_eq, Cardinal.mk_denumerable]
    exact natCast_le_aleph0

/-- A nonidentity word in the free pair gives a nonscalar matrix. -/
theorem integer_transvection_lift_not_mem_center {w : FreeGroup (Fin 2)} (hw : w ≠ 1) :
    FreeGroup.lift integerTransvection w ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ) := by
  intro hc
  obtain ⟨r, hr, hscalar⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  have hr₂ : r ^ 2 = 1 := by simpa using hr
  have hsq : (FreeGroup.lift integerTransvection w) ^ 2 = 1 := by
    apply Subtype.ext
    change ((FreeGroup.lift integerTransvection w).1) ^ 2 = 1
    rw [← hscalar, ← map_pow, hr₂, map_one]
  have hw₂ : w ^ 2 = 1 := injective_integer_transvection_lift (by simpa only [map_pow, map_one])
  exact hw ((pow_eq_one_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hw₂)

private theorem mem_center_iff_entries {R : Type*} [CommRing R]
    (M : Matrix.SpecialLinearGroup (Fin 2) R) :
    M ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) R) ↔
      M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1 := by
  constructor
  · intro hm
    obtain ⟨r, _, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hm
    rw [← hr]
    simp [Matrix.scalar_apply]
  · rintro ⟨h01, h10, hdiag⟩
    have heq : Matrix.scalar (Fin 2) (M 0 0) = M.1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, h01, h10, hdiag]
    have hdet := M.2
    rw [← heq] at hdet
    exact Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨M 0 0, by simpa using hdet, heq⟩

private def nonscalarBound (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) : ℕ :=
  max (M 0 1).natAbs (max (M 1 0).natAbs (M 0 0 - M 1 1).natAbs)

private theorem eq_zero_of_zmod_cast_eq_zero {a : ℤ} {p : ℕ}
    (hbound : a.natAbs < p) (hcast : (a : ZMod p) = 0) : a = 0 := by
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hcast
  by_contra ha
  have hnat : p ∣ a.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hdvd
  exact (not_le_of_gt hbound) (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hnat)

/-- The same large prime preserves every nonscalar matrix in a finite set. -/
theorem exists_prime_preserving_noncentral
    (S : Finset (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (hS : ∀ M ∈ S, M ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ ∀ M ∈ S,
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) M ∉
        Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max N (S.sup nonscalarBound) + 1)
  have hmax : max N (S.sup nonscalarBound) < p := hp
  refine ⟨p, (le_max_left _ _).trans_lt hmax, hprime, ?_⟩
  intro M hM hcentral
  have hb : nonscalarBound M < p :=
    (Finset.le_sup hM).trans_lt ((le_max_right _ _).trans_lt hmax)
  obtain ⟨h01, h10, hd⟩ := (mem_center_iff_entries _).mp hcentral
  have h01' : (M 0 1 : ZMod p) = 0 := h01
  have h10' : (M 1 0 : ZMod p) = 0 := h10
  have hd' : ((M 0 0 - M 1 1 : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub, sub_eq_zero]
    exact hd
  apply hS M hM
  apply (mem_center_iff_entries _).mpr
  exact ⟨eq_zero_of_zmod_cast_eq_zero ((le_max_left _ _).trans_lt hb) h01',
    eq_zero_of_zmod_cast_eq_zero ((le_max_left _ _).trans (le_max_right _ _) |>.trans_lt hb) h10',
    sub_eq_zero.mp (eq_zero_of_zmod_cast_eq_zero
      ((le_max_right _ _).trans (le_max_right _ _) |>.trans_lt hb) hd')⟩

theorem map_transvection {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {i j : Fin 2} (hij : i ≠ j) (c : R) :
    Matrix.SpecialLinearGroup.map f (transvection hij c) = transvection hij (f c) := by
  apply Subtype.ext
  change f.mapMatrix (transvection hij c).1 = (transvection hij (f c)).1
  rw [transvection_coe, transvection_coe, map_add, map_one]
  exact congrArg (fun M => 1 + M) (Matrix.map_single i j c f)

/-- Over a prime field, two opposite transvections with nonzero
coefficients generate the whole special linear group. -/
theorem surjective_of_opposite_transvections {G : Type*} [Group G]
    {p : ℕ} [Fact p.Prime] (f : G →* Matrix.SpecialLinearGroup (Fin 2) (ZMod p))
    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hupper : transvection (by decide : (0 : Fin 2) ≠ 1) a ∈ f.range)
    (hlower : transvection (by decide : (1 : Fin 2) ≠ 0) b ∈ f.range) :
    Function.Surjective f := by
  have hall {i j : Fin 2} (hij : i ≠ j) (a c : ZMod p) (ha : a ≠ 0)
      (hm : transvection hij a ∈ f.range) : transvection hij c ∈ f.range := by
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (c / a)
    have hpow := f.range.zpow_mem hm n
    rw [transvection_zpow, hn, div_mul_cancel₀ _ ha] at hpow
    exact hpow
  intro M
  apply Matrix.SL2.transvection_induction (fun A => A ∈ f.range) _ (fun _ _ => f.range.mul_mem) M
  intro i j hij c
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hall hij a c ha hupper
  · exact hall hij b c hb hlower
  · exact (hij rfl).elim

/-- Finite words detected by an integer representation survive in a
finite centerless simple quotient if the image contains opposite
transvections of nonzero integer coefficients. -/
theorem exists_separating_projective_quotient {G : Type} [Group G]
    (g : G →* Matrix.SpecialLinearGroup (Fin 2) ℤ) (W : Finset G)
    (hW : ∀ w ∈ W, g w ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hupper : transvection (by decide : (0 : Fin 2) ≠ 1) a ∈ g.range)
    (hlower : transvection (by decide : (1 : Fin 2) ≠ 0) b ∈ g.range) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (_ : IsSimpleGroup Q)
      (f : G →* Q),
      Subgroup.center Q = ⊥ ∧ Function.Surjective f ∧ ∀ w ∈ W, f w ≠ 1 := by
  classical
  obtain ⟨p, hp, hprime, hpreserve⟩ :=
    exists_prime_preserving_noncentral (W.image g)
      (fun _ hm => by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hm
        exact hW w hw) (max 3 (max a.natAbs b.natAbs))
  have : Fact p.Prime := ⟨hprime⟩
  let SL := Matrix.SpecialLinearGroup (Fin 2) (ZMod p)
  let reduce : Matrix.SpecialLinearGroup (Fin 2) ℤ →* SL :=
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p))
  let centre := Subgroup.center SL
  let Q := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)
  let f := (QuotientGroup.mk' centre).comp (reduce.comp g)
  have ha' : (a : ZMod p) ≠ 0 := fun h =>
    ha (eq_zero_of_zmod_cast_eq_zero (by omega) h)
  have hb' : (b : ZMod p) ≠ 0 := fun h =>
    hb (eq_zero_of_zmod_cast_eq_zero (by omega) h)
  have h2 : (2 : ZMod p) ≠ 0 := fun h =>
    (by decide : (2 : ℤ) ≠ 0) (eq_zero_of_zmod_cast_eq_zero (a := 2) (p := p) (by change 2 < p; omega) (by exact_mod_cast h))
  have h3 : (3 : ZMod p) ≠ 0 := fun h =>
    (by decide : (3 : ℤ) ≠ 0) (eq_zero_of_zmod_cast_eq_zero (a := 3) (p := p) (by change 3 < p; omega) (by exact_mod_cast h))
  have h2sq : (2 : ZMod p) ^ 2 ≠ 1 := by
    intro heq
    apply h3
    linear_combination heq
  let : Group.IsPerfect SL := ⟨Matrix.SL2.commutator_eq_top h2 h2sq⟩
  let : IsSimpleGroup Q := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple' ⟨2, h2, h2sq⟩
  refine ⟨Q, inferInstance, inferInstance, inferInstance, f,
    Group.IsPerfect.center_quotient_center_eq_bot SL, ?_, ?_⟩
  · apply (QuotientGroup.mk'_surjective centre).comp
    apply surjective_of_opposite_transvections (reduce.comp g) ha' hb'
    · obtain ⟨u, hu⟩ := hupper
      refine ⟨u, ?_⟩
      change reduce (g u) = _
      rw [hu]
      exact map_transvection (Int.castRingHom (ZMod p)) _ _
    · obtain ⟨u, hu⟩ := hlower
      refine ⟨u, ?_⟩
      change reduce (g u) = _
      rw [hu]
      exact map_transvection (Int.castRingHom (ZMod p)) _ _
  · intro w hw heq
    have hc : reduce (g w) ∈ centre := (QuotientGroup.eq_one_iff (reduce (g w))).mp heq
    exact hpreserve (g w) (Finset.mem_image_of_mem g hw) hc

/-- Rank two has the required simultaneous separation by finite
centerless simple quotients. -/
theorem exists_rank_two_separating_quotient (W : Finset (FreeGroup (Fin 2)))
    (hW : ∀ w ∈ W, w ≠ 1) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (_ : IsSimpleGroup Q)
      (f : FreeGroup (Fin 2) →* Q),
      Subgroup.center Q = ⊥ ∧ Function.Surjective f ∧ ∀ w ∈ W, f w ≠ 1 := by
  apply exists_separating_projective_quotient (FreeGroup.lift integerTransvection) W
    (fun w hw => integer_transvection_lift_not_mem_center (hW w hw))
    (a := 2) (b := 2) (by decide) (by decide)
  · exact ⟨FreeGroup.of 0, by rw [FreeGroup.lift_apply_of]; rfl⟩
  · exact ⟨FreeGroup.of 1, by rw [FreeGroup.lift_apply_of]; rfl⟩

end OMA.MO141190
