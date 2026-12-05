import OMAStatements.S_mo_157178

namespace MO157178

open scoped Manifold ContDiff
open OMA.S_mo_157178 (adjoint)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
variable [LieGroup 𝓘(ℝ, E) ∞ G]

private theorem conjugation_smooth (g : G) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun h : G => g * h * g⁻¹) :=
  (contMDiff_mul_right (I := 𝓘(ℝ, E)) (a := g⁻¹)).comp
    (contMDiff_mul_left (I := 𝓘(ℝ, E)) (a := g))

theorem adjoint_one :
    adjoint (E := E) (1 : G) = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (1 : G)) := by
  unfold adjoint
  have h : (fun x : G => 1 * x * (1 : G)⁻¹) = id := by
    funext x
    simp
  rw [h, mfderiv_id]

theorem adjoint_mul (g k : G) :
    adjoint (E := E) (g * k) = (adjoint (E := E) g).comp (adjoint (E := E) k) := by
  let c (a : G) (h : G) := a * h * a⁻¹
  have hc : c (g * k) = c g ∘ c k := by
    funext h
    simp [c, mul_assoc]
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c (g * k)) 1 = _
  rw [hc]
  have hk : c k 1 = (1 : G) := by simp [c]
  ext v
  exact mfderiv_comp_apply_of_eq (f := c k) (g := c g) (x := (1 : G)) (y := (1 : G))
    ((conjugation_smooth (E := E) g).mdifferentiable (by simp) 1)
    ((conjugation_smooth (E := E) k).mdifferentiable (by simp) 1) hk v

theorem adjoint_inverse_comp (g : G) :
    (adjoint (E := E) g⁻¹).comp (adjoint (E := E) g) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (1 : G)) := by
  rw [← adjoint_mul, inv_mul_cancel, adjoint_one]

noncomputable def adjointOperator (g : G) : E →L[ℝ] E :=
  adjoint (E := E) g

theorem adjoint_smooth :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞
      (adjointOperator (E := E) (G := G)) := by
  intro g
  let c (a b : G) := a * b * a⁻¹
  have hc : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (Function.uncurry c) := by
    have hi : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun p : G × G => p.1⁻¹) :=
      ContMDiff.comp (contMDiff_inv (I := 𝓘(ℝ, E)) ∞) contMDiff_fst
    exact (contMDiff_fst.mul contMDiff_snd).mul hi
  have h := hc.contMDiffAt.mfderiv c (fun _ : G => (1 : G))
    (contMDiffAt_const : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun _ : G => (1 : G)) g)
    (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  have heq : inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E)
      (fun _ : G => (1 : G)) (fun x => c x 1)
      (fun x => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c x) 1) g =
      adjointOperator (E := E) (G := G) := by
    funext x
    have hc1 : (fun x : G => c x 1) = fun _ => 1 := by
      funext a
      simp [c]
    rw [hc1]
    have hx : (1 : G) ∈ (chartAt E (1 : G)).source := mem_chart_source E 1
    erw [inTangentCoordinates_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
      (fun _ : G => (1 : G)) (fun _ : G => (1 : G))
      (fun a : G => adjointOperator (E := E) a) (x₀ := g) (x := x) hx hx]
    apply ContinuousLinearMap.ext
    intro v
    change (tangentBundleCore 𝓘(ℝ, E) G).coordChange (achart E (1 : G))
      (achart E (1 : G)) (1 : G)
      ((adjointOperator (E := E) x)
        ((tangentBundleCore 𝓘(ℝ, E) G).coordChange (achart E (1 : G))
          (achart E (1 : G)) (1 : G) v)) = _
    have hbase : (1 : G) ∈ (tangentBundleCore 𝓘(ℝ, E) G).baseSet (achart E (1 : G)) := hx
    have hself := (tangentBundleCore 𝓘(ℝ, E) G).coordChange_self (achart E (1 : G)) (1 : G) hbase
    simp only [hself]
  rw [← heq]
  exact h

noncomputable def infinitesimalAdjoint :
    TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] (E →L[ℝ] E) :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) (adjointOperator (E := E) (G := G)) 1

theorem infinitesimalAdjoint_conj (g : G) (X : TangentSpace 𝓘(ℝ, E) (1 : G)) :
    infinitesimalAdjoint (G := G) (adjointOperator (E := E) g X) =
      (adjointOperator (E := E) g).comp
        ((infinitesimalAdjoint (G := G) X).comp (adjointOperator (E := E) g⁻¹)) := by
  let ρ := adjointOperator (E := E) (G := G)
  let c (h : G) := g * h * g⁻¹
  let L : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E E E (ρ g)).comp
      ((ContinuousLinearMap.compL ℝ E E E).flip (ρ g⁻¹))
  have hc : c 1 = (1 : G) := by simp [c]
  have hfun : ρ ∘ c = L ∘ ρ := by
    funext h
    change adjoint (E := E) (g * h * g⁻¹) =
      (adjoint (E := E) g).comp ((adjoint (E := E) h).comp (adjoint (E := E) g⁻¹))
    rw [mul_assoc, adjoint_mul, adjoint_mul]
  have hρ := (adjoint_smooth (E := E) (G := G)).mdifferentiable (by simp)
  have hc' := (conjugation_smooth (E := E) g).mdifferentiable (by simp)
  change infinitesimalAdjoint (G := G) (ρ g X) = L (infinitesimalAdjoint (G := G) X)
  have hleft :
      infinitesimalAdjoint (G := G) (ρ g X) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) (ρ ∘ c) 1 X :=
    (mfderiv_comp_apply_of_eq (f := c) (g := ρ) (x := (1 : G)) (y := (1 : G))
      (hρ 1) (hc' 1) hc X).symm
  rw [hleft, hfun]
  have hL : HasFDerivAt L L (ρ 1) := L.hasFDerivAt
  have hr := mfderiv_comp_apply (f := ρ) (g := L) (x := (1 : G))
    hL.hasMFDerivAt.mdifferentiableAt (hρ 1) X
  erw [hr, hL.hasMFDerivAt.mfderiv]
  rfl

theorem adjoint_derivative_left_translate (g : G) (X : TangentSpace 𝓘(ℝ, E) (1 : G)) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E)
        (fun h => adjointOperator (E := E) (g * h)) 1 X =
      (adjointOperator (E := E) g).comp (infinitesimalAdjoint (G := G) X) := by
  let ρ := adjointOperator (E := E) (G := G)
  let L := ContinuousLinearMap.compL ℝ E E E (ρ g)
  have heq : (fun h : G => ρ (g * h)) = L ∘ ρ := by
    funext h
    exact adjoint_mul (E := E) g h
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) (fun h : G => ρ (g * h)) 1 X = _
  rw [heq]
  have hL : HasFDerivAt L L (ρ 1) := L.hasFDerivAt
  have hρ := (adjoint_smooth (E := E) (G := G)).mdifferentiable (by simp)
  have hr := mfderiv_comp_apply (f := ρ) (g := L) (x := (1 : G))
    hL.hasMFDerivAt.mdifferentiableAt (hρ 1) X
  erw [hr, hL.hasMFDerivAt.mfderiv]
  rfl

theorem derivative_mul_at_identity (X Y : E) :
    mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E)
      (fun p : G × G => p.1 * p.2) (1, 1) (X, Y) = X + Y := by
  have hm := (contMDiff_mul (I := 𝓘(ℝ, E)) (n := ∞) (G := G)).mdifferentiable
    (by simp) ((1 : G), (1 : G))
  have hl : (fun z : G => z * 1) = id := by funext z; simp
  have hr : (fun z : G => 1 * z) = id := by funext z; simp
  have h := mfderiv_prod_eq_add_apply (v := ((X, Y) : E × E)) hm
  erw [hl, hr, mfderiv_id] at h
  exact h

private theorem derivative_product_at_identity {f h : G → G}
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f 1)
    (hh : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) h 1)
    (hf1 : f 1 = 1) (hh1 : h 1 = 1) (X : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x => f x * h x) 1 X =
      @Add.add E _ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f 1 X)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h 1 X) := by
  let m (p : G × G) := p.1 * p.2
  let p (x : G) := (f x, h x)
  have hp : p 1 = ((1 : G), (1 : G)) := by simp [p, hf1, hh1]
  have hm := (contMDiff_mul (I := 𝓘(ℝ, E)) (n := ∞) (G := G)).mdifferentiable
    (by simp) ((1 : G), (1 : G))
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (m ∘ p) 1 X = _
  have hcomp := mfderiv_comp_apply_of_eq (f := p) (g := m) (x := (1 : G))
    hm (hf.prodMk hh) hp X
  erw [hcomp]
  erw [mfderiv_prodMk hf hh]
  exact derivative_mul_at_identity (G := G) _ _

theorem derivative_inv_at_identity (X : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => h⁻¹) 1 X = -X := by
  have hi := (contMDiff_inv (I := 𝓘(ℝ, E)) ∞ (G := G)).mdifferentiable (by simp) (1 : G)
  have h := derivative_product_at_identity (f := id) (h := fun h : G => h⁻¹)
    mdifferentiableAt_id hi rfl (by simp) X
  have hconst : (fun h : G => id h * h⁻¹) = fun _ => 1 := by funext h; simp
  erw [hconst, mfderiv_const, mfderiv_id] at h
  change (0 : E) = X + _ at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem derivative_commutator_second (g : G) (X : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => g * h * g⁻¹ * h⁻¹) 1 X =
      adjointOperator (E := E) g X - X := by
  have hc := (conjugation_smooth (E := E) g).mdifferentiable (by simp) 1
  have hi := (contMDiff_inv (I := 𝓘(ℝ, E)) ∞ (G := G)).mdifferentiable (by simp) (1 : G)
  have hp := derivative_product_at_identity hc hi (by simp) (by simp) X
  erw [hp, derivative_inv_at_identity]
  exact (sub_eq_add_neg _ _).symm

theorem derivative_commutator_first (g : G) (X : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => h * g * h⁻¹ * g⁻¹) 1 X =
      X - adjointOperator (E := E) g X := by
  let c (h : G) := g * h * g⁻¹ * h⁻¹
  have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c :=
    (conjugation_smooth (E := E) g).mul (contMDiff_inv (I := 𝓘(ℝ, E)) ∞)
  have hc1 : c 1 = (1 : G) := by simp [c]
  have hi := (contMDiff_inv (I := 𝓘(ℝ, E)) ∞ (G := G)).mdifferentiable (by simp) (1 : G)
  have heq : (fun h : G => h * g * h⁻¹ * g⁻¹) = Inv.inv ∘ c := by
    funext h
    simp [c, mul_assoc]
  have hd := mfderiv_comp_apply_of_eq (f := c) (g := Inv.inv) (x := (1 : G)) (y := (1 : G))
    hi (hc.mdifferentiable (by simp) 1) hc1 X
  erw [heq, hd, derivative_inv_at_identity]
  change -(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => g * h * g⁻¹ * h⁻¹) 1 X : E) = _
  erw [derivative_commutator_second]
  exact neg_sub _ _

end MO157178
