import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Data.Fintype.Pigeonhole

open CategoryTheory

namespace MO370559

universe v u w z

variable {C : Type u} [Category.{v} C]

/-- Iteration of a natural endomorphism at a single object. -/
def iterate (t : 𝟭 C ⟶ 𝟭 C) (X : C) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n + 1 => iterate t X n ≫ t.app X

theorem iterate_natural (t : 𝟭 C ⟶ 𝟭 C) {X Y : C} (f : X ⟶ Y)
    (n : ℕ) : iterate t X n ≫ f = f ≫ iterate t Y n := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    simp only [iterate, Category.assoc]
    have ht : t.app X ≫ f = f ≫ t.app Y := (t.naturality f).symm
    rw [ht, ← Category.assoc, ih, Category.assoc]

/-- A natural operator with invertible differences of powers on the target
annihilates every map from an object with finitely many endomorphisms. -/
theorem eq_zero_of_finite_end [Preadditive C] (t : 𝟭 C ⟶ 𝟭 C)
    {X Y : C} [Finite (X ⟶ X)] (f : X ⟶ Y)
    (hY : ∀ m n : ℕ, m ≠ n → IsIso (iterate t Y m - iterate t Y n)) :
    f = 0 := by
  obtain ⟨m, n, hmn, hpow⟩ := Finite.exists_ne_map_eq_of_infinite (iterate t X)
  have := hY m n hmn
  have h : f ≫ (iterate t Y m - iterate t Y n) = 0 := by
    rw [Preadditive.comp_sub, ← iterate_natural t f, ← iterate_natural t f, hpow, sub_self]
  apply (cancel_mono (iterate t Y m - iterate t Y n)).mp
  simpa only [Limits.zero_comp] using h

/-- An equivalence transports detection by objects with finite endomorphism sets. -/
theorem finite_end_detects_of_equivalence {D : Type w} [Category.{z} D]
    [Limits.HasZeroObject C] [Limits.HasZeroMorphisms C]
    [Limits.HasZeroObject D] [Limits.HasZeroMorphisms D]
    (e : C ≌ D)
    (detect : ∀ Y : C, 𝟙 Y ≠ 0 → ∃ (X : C) (f : X ⟶ Y),
      Finite (X ⟶ X) ∧ f ≠ 0)
    (Y : D) (hY : 𝟙 Y ≠ 0) :
    ∃ (X : D) (f : X ⟶ Y), Finite (X ⟶ X) ∧ f ≠ 0 := by
  let i := e.counitIso.app Y
  have hn : 𝟙 (e.inverse.obj Y) ≠ 0 := by
    intro h
    apply hY
    have hm : 𝟙 ((e.inverse ⋙ e.functor).obj Y) = 0 := by
      change 𝟙 (e.functor.obj (e.inverse.obj Y)) = 0
      calc
        _ = e.functor.map (𝟙 (e.inverse.obj Y)) := (e.functor.map_id _).symm
        _ = 0 := by rw [h, Functor.map_zero]
    calc
      𝟙 Y = i.inv ≫ 𝟙 _ ≫ i.hom := by simp
      _ = 0 := by rw [hm, Limits.zero_comp, Limits.comp_zero]
  obtain ⟨X, f, hfin, hf⟩ := detect _ hn
  refine ⟨e.functor.obj X, e.functor.map f ≫ i.hom,
    Finite.of_equiv _ e.fullyFaithfulFunctor.homEquiv, ?_⟩
  intro h
  apply hf
  apply e.functor.map_injective
  rw [Functor.map_zero]
  apply (cancel_mono i.hom).mp
  simpa only [Limits.zero_comp] using h

/-- A derived stalk of the regular module over a finite ring has finitely many endomorphisms. -/
theorem finite_end_regular_stalk (R : Type u) [Ring R] [Finite R]
    [HasDerivedCategory (ModuleCat.{u} R)] (n : ℤ) :
    Finite (End ((DerivedCategory.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R))) := by
  let M := ModuleCat.of R R
  let F := DerivedCategory.singleFunctor (ModuleCat.{u} R) n
  have : Finite (M ⟶ M) := Finite.of_injective (fun f : End M => f.hom (1 : R)) (by
    intro f g h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    simpa only [smul_eq_mul, mul_one] using
      (f.hom.map_smul r (1 : R)).trans ((congrArg (r • ·) h).trans (g.hom.map_smul r 1).symm))
  exact Finite.of_equiv (M ⟶ M) ((Functor.FullyFaithful.ofFullyFaithful F).homEquiv)

end MO370559
