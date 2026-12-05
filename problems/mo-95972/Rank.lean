import Mathlib

namespace MO95972

abbrev K := ZMod 2

open LinearMap

private theorem double_zero {E : Type*} [AddCommGroup E] [Module K E] (x : E) :
    x + x = 0 := by
  rw [← two_smul K]
  have h : (2 : K) = 0 := by decide
  rw [h, zero_smul]

private theorem rank_comp_bound {E F G H : Type*}
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [AddCommGroup G] [Module K G] [AddCommGroup H] [Module K H]
    [FiniteDimensional K F] [FiniteDimensional K G] [FiniteDimensional K H]
    (l : G →ₗ[K] H) (m : F →ₗ[K] G) (r : E →ₗ[K] F) :
    Module.finrank K (l.comp (m.comp r)).range ≤ Module.finrank K m.range := by
  rw [LinearMap.range_comp]
  calc
    Module.finrank K ((m.comp r).range.map l)
        ≤ Module.finrank K (m.range.map l) :=
      Submodule.finrank_mono (Submodule.map_mono (LinearMap.range_comp_le_range _ _))
    _ ≤ _ := Submodule.finrank_map_le _ _

private theorem rank_double {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (f : V →ₗ[K] W) :
    Module.finrank K (f.prodMap f).range =
      Module.finrank K f.range + Module.finrank K f.range := by
  rw [range_prodMap]
  let e : ↥(f.range.prod f.range) ≃ₗ[K] f.range × f.range :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun x => ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq.trans Module.finrank_prod

theorem relation_rank {E F : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [FiniteDimensional K E] [FiniteDimensional K F] (a b c d : E →ₗ[K] F)
    (m : E × E × E →ₗ[K] F × F) (n : E × E →ₗ[K] F)
    (hm : ∀ x y z, m (x,y,z) = (a x + c y + (b+c) z, b x + d y))
    (hn : ∀ x y, n (x,y) = (b+c) x + (a+b+d) y) :
    Module.finrank K n.range ≤ Module.finrank K m.range := by
  let x := (fst K E E).comp (fst K (E × E) (E × E))
  let y := (snd K E E).comp (fst K (E × E) (E × E))
  let x' := (fst K E E).comp (snd K (E × E) (E × E))
  let y' := (snd K E E).comp (snd K (E × E) (E × E))
  let r := (y.prod ((y+y').prod (x+y+y'))).prod (y'.prod (y.prod (x'+y)))
  let u := (fst K F F).comp (fst K (F × F) (F × F))
  let v := (snd K F F).comp (fst K (F × F) (F × F))
  let u' := (fst K F F).comp (snd K (F × F) (F × F))
  let v' := (snd K F F).comp (snd K (F × F) (F × F))
  let l := (u+v').prod (u'+v+v')
  have hf : n.prodMap n = l.comp ((m.prodMap m).comp r) := by
    apply LinearMap.ext
    rintro ⟨⟨p,q⟩,⟨p',q'⟩⟩
    change (n (p,q), n (p',q')) =
      ((m (q,q+q',p+q+q')).1 + (m (q',q,p'+q)).2,
       (m (q',q,p'+q)).1 + (m (q,q+q',p+q+q')).2 + (m (q',q,p'+q)).2)
    simp only [hm, hn, Prod.mk.injEq, LinearMap.add_apply, map_add]
    constructor <;> abel_nf <;> simp only [two_zsmul, double_zero, add_zero, zero_add]
  have h := rank_comp_bound l (m.prodMap m) r
  rw [← hf, rank_double, rank_double] at h
  omega

end MO95972
