import OMAStatements.S_mo_323927

/-!
The bracket and derivation-based action are adapted from @Aryan-Poonacha, PR #175633.
The two extra multiplication variables distinguish ordered enveloping-algebra monomials.
-/

namespace MO323927.DirectModel
open Finset Function MvPolynomial
noncomputable section

private abbrev L := Fin 6 → ℂ
private def br (x y : L) : L :=
  let d (i j : Fin 6) := x i*y j-y i*x j
  ![0,d 0 1,20*d 0 2,21*d 0 3+d 1 2,22*d 0 4+d 1 3,23*d 0 5+d 1 4]

private instance lieL : LieRing L where
  __ := (inferInstance : AddCommGroup L)
  bracket := br
  add_lie x y z := by funext i; fin_cases i <;> simp [br] <;> ring
  lie_add x y z := by funext i; fin_cases i <;> simp [br] <;> ring
  lie_self x := by funext i; fin_cases i <;> simp [br]
  leibniz_lie x y z := by funext i; fin_cases i <;> simp [br] <;> ring

private instance lieAlg : LieAlgebra ℂ L where
  __ := (inferInstance : Module ℂ L)
  lie_smul c x y := by change br x (c • y) = c • br x y; funext i; fin_cases i <;> simp [br] <;> ring

private abbrev V := MvPolynomial (Fin 6) ℂ
private abbrev E := Module.End ℂ V
private abbrev U := UniversalEnvelopingAlgebra ℂ L
private instance : LieRing E := LieRing.ofAssociativeRing
private instance : LieRing U := LieRing.ofAssociativeRing

private def basisVec (i : Fin 6) : L := Pi.single i 1
private def gen (i : Fin 6) : U := UniversalEnvelopingAlgebra.ι ℂ (basisVec i)
private def vi (j : Fin 4) : Fin 6 := ⟨j.val+2,by omega⟩
private def us (j : Fin 4) := gen (vi j)
private def weight (j : Fin 6) : ℕ := if j.val < 4 then 20+j.val else if j.val = 4 then 1 else 0
private def nextV : Fin 6 → V := ![X 1,X 2,X 3,0,0,0]
private def shift : Derivation ℂ V V := mkDerivation ℂ nextV
private def ht : Derivation ℂ V V := mkDerivation ℂ (fun j => (weight j : ℂ) • X j)

private theorem ht_shift (p : V) : ht (shift p) - shift (ht p) = shift p := by
  have e : ⁅ht,shift⁆ = shift := by
    apply derivation_ext
    intro j
    change ht (shift (X j)) - shift (ht (X j)) = shift (X j)
    fin_cases j <;> simp [ht,shift,nextV,weight] <;> module
  exact congrArg (fun d : Derivation ℂ V V => d p) e

private def linpart (x : L) : V := C (x 0)*X 5 + C (x 1)*X 4 + C (x 2)*X 0 + C (x 3)*X 1 + C (x 4)*X 2 + C (x 5)*X 3
private def act (x : L) : E :=
  x 0 • ht.toLinearMap + x 1 • shift.toLinearMap + Algebra.lmul ℂ V (linpart x)

private theorem act_apply (x : L) (p : V) :
    act x p = C (x 0)*ht p + C (x 1)*shift p + linpart x*p := by
  change x 0 • ht p + x 1 • shift p + linpart x*p = _
  simp only [MvPolynomial.smul_eq_C_mul]

private def rep : L →ₗ⁅ℂ⁆ E where
  toFun := act
  map_add' x y := by apply LinearMap.ext; intro p; simp [act_apply,linpart,add_mul]; ring
  map_smul' c x := by
    apply LinearMap.ext
    intro p
    change act (c • x) p = c • act x p
    rw [MvPolynomial.smul_eq_C_mul]
    simp [act_apply,linpart]; ring
  map_lie' {x y} := by
    apply LinearMap.ext
    intro p
    change act (br x y) p = act x (act y p) - act y (act x p)
    have hh := ht_shift p
    simp only [act_apply,linpart, map_add, Derivation.leibniz,
      smul_eq_mul]
    simp [br,ht,shift,nextV,weight,Algebra.smul_def,map_add,map_sub,map_mul] at hh ⊢
    have cc (n : ℕ) : (C (n:ℂ) : V) = n := map_natCast _ _
    simp only [show (C 20 : V) = 20 from cc 20, show (C 21 : V) = 21 from cc 21,
      show (C 22 : V) = 22 from cc 22, show (C 23 : V) = 23 from cc 23,
      show (C 2 : V) = 2 from cc 2, show (C 3 : V) = 3 from cc 3] at hh ⊢
    linear_combination -(C (x 0)*C (y 1)-C (y 0)*C (x 1))*hh

private def rho : U →ₐ[ℂ] E := UniversalEnvelopingAlgebra.lift ℂ rep
private theorem rho_gen (i : Fin 6) : rho (gen i) = act (basisVec i) :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ rep _
private theorem rho_t : rho (gen 0) = ht.toLinearMap + Algebra.lmul ℂ V (X 5) := by
  rw [rho_gen]; apply LinearMap.ext; intro p; simp [act_apply,linpart,basisVec,Fin.ext_iff]
private theorem rho_n : rho (gen 1) = shift.toLinearMap + Algebra.lmul ℂ V (X 4) := by
  rw [rho_gen]; apply LinearMap.ext; intro p; simp [act_apply,linpart,basisVec]
private theorem rho_v (i : Fin 4) : rho (us i) = Algebra.lmul ℂ V (X (i.castLE (by decide))) := by
  rw [us,rho_gen]; apply LinearMap.ext; intro p; fin_cases i <;> simp [vi,act_apply,linpart,basisVec,Fin.ext_iff,Algebra.lmul]

private theorem h_eval (n : ℕ) : rho (gen 0 ^ n) 1 = X 5 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih, rho_t]
    have hz : ht ((X 5 : V)^n) = 0 := by
      simp [Derivation.leibniz_pow, ht, weight]
    simp [hz, pow_succ']

private theorem x_eval (n m : ℕ) : rho (gen 1 ^ n * gen 0 ^ m) 1 = X 4 ^ n * X 5 ^ m := by
  induction n with
  | zero => simpa using h_eval m
  | succ n ih =>
    rw [pow_succ', mul_assoc, map_mul, Module.End.mul_apply, ih, rho_n]
    have hz : shift ((X 4 : V)^n * (X 5 : V)^m) = 0 := by
      simp [Derivation.leibniz, Derivation.leibniz_pow, shift, nextV]
    simp [hz, pow_succ', mul_assoc]

private theorem mul_us_pow (i : Fin 4) (n : ℕ) (u : U) (v : V) :
    rho (us i ^ n * u) v = X (i.castLE (by decide)) ^ n * rho u v := by
  rw [map_mul, map_pow, rho_v, ← map_pow, Module.End.mul_apply]
  rfl

/-- Applying the ordered word to 1 returns the corresponding polynomial monomial. -/
theorem ordered_evaluation (i j k l n m : ℕ) :
    rho (us 0 ^ i * (us 1 ^ j * (us 2 ^ k * (us 3 ^ l * (gen 1 ^ n * gen 0 ^ m))))) 1 =
      X 0 ^ i * (X 1 ^ j * (X 2 ^ k * (X 3 ^ l * (X 4 ^ n * X 5 ^ m)))) := by
  simp only [mul_us_pow, x_eval]
  rfl

private def ordered (d : Fin 6 →₀ ℕ) : U :=
  us 0 ^ d 0 * (us 1 ^ d 1 * (us 2 ^ d 2 * (us 3 ^ d 3 * (gen 1 ^ d 4 * gen 0 ^ d 5))))

private theorem ordered_monomial (d : Fin 6 →₀ ℕ) : rho (ordered d) 1 = monomial d 1 := by
  rw [ordered, ordered_evaluation, monic_monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_succ]

private def evaluateAtOne : U →ₗ[ℂ] V :=
  (LinearMap.applyₗ (R := ℂ) (1 : V)).comp rho.toLinearMap

private theorem ordered_independent : LinearIndependent ℂ ordered := by
  apply LinearIndependent.of_comp evaluateAtOne
  have h : evaluateAtOne ∘ ordered = basisMonomials (Fin 6) ℂ := by
    funext d
    exact ordered_monomial d
  rw [h]
  exact (basisMonomials (Fin 6) ℂ).linearIndependent

/-- Testing against the last variable shifts the h-parameter by its weight. -/
theorem h_on_last (n : ℕ) : rho (gen 0 ^ n) (X 3) = X 3 * (X 5 + 23)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih, rho_t]
    have hC : (C (23 : ℂ) : V) = 23 := map_natCast _ 23
    have hz : ht (((X 5 : V)+23)^n) = 0 := by
      rw [← hC]
      simp [Derivation.leibniz_pow, ht, weight]
    have h3 : ht (X 3) = 23 * X 3 := by
      simp [ht, weight, MvPolynomial.smul_eq_C_mul, show (C (20 : ℂ) : V) = 20 from map_natCast _ 20]
      ring
    change ht (X 3 * (X 5 + 23)^n) + X 5 * (X 3 * (X 5 + 23)^n) = _
    rw [Derivation.leibniz, hz, h3, pow_succ]
    simp
    ring

/-- Testing against the preceding variable differentiates the x-parameter. -/
theorem x_on_preceding (n : ℕ) :
    rho (gen 1 ^ (n+1)) (X 2) = X 2 * X 4 ^ (n+1) + C (n+1:ℂ) * X 3 * X 4 ^ n := by
  induction n with
  | zero => simp [rho_n, shift, nextV, mul_comm, add_comm]
  | succ n ih =>
    rw [pow_succ' _ (n+1), map_mul, Module.End.mul_apply, ih, rho_n]
    simp [Derivation.leibniz, Derivation.leibniz_pow, shift, nextV, pow_succ', Nat.cast_succ]
    ring

private theorem gen_comm (i j : Fin 6) :
    gen i * gen j - gen j * gen i = UniversalEnvelopingAlgebra.ι ℂ (br (basisVec i) (basisVec j)) :=
  ((UniversalEnvelopingAlgebra.ι ℂ (L:=L)).map_lie (basisVec i) (basisVec j)).symm

private theorem vv (i j : Fin 4) : us i * us j = us j * us i := by
  apply sub_eq_zero.mp
  rw [us,us,gen_comm]
  have e : br (basisVec (vi i)) (basisVec (vi j)) = 0 := by
    funext k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [br,basisVec,vi,Pi.single_apply,Fin.ext_iff]
  rw [e,map_zero]

private theorem tv (i : Fin 4) : gen 0 * us i - us i * gen 0 = (weight (i.castLE (by decide)) : ℂ) • us i := by
  rw [us,gen_comm,gen,← map_smul]
  congr 1
  funext j
  fin_cases i <;> fin_cases j <;> norm_num [weight,vi,br,basisVec,Pi.single_apply,Fin.ext_iff]

private theorem nv (i : Fin 4) : gen 1 * us i - us i * gen 1 = (![us 1,us 2,us 3,0] : Fin 4 → U) i := by
  rw [us,gen_comm]
  have e : br (basisVec 1) (basisVec (vi i)) =
      (![basisVec (vi 1),basisVec (vi 2),basisVec (vi 3),0] : Fin 4 → L) i := by
    funext j
    fin_cases i <;> fin_cases j <;> norm_num [vi,br,basisVec,Pi.single_apply,Fin.ext_iff]
  rw [e]
  fin_cases i <;> simp [us,gen]

private theorem tn : gen 0 * gen 1 - gen 1 * gen 0 = gen 1 := by
  rw [gen_comm]
  congr 1
  funext j
  fin_cases j <;> norm_num [br,basisVec,Pi.single_apply,Fin.ext_iff]


section Tower
variable {A : Type*} [Ring A] [Algebra ℂ A]

private def termMap (S : Subalgebra ℂ A) (x : A) (n : ℕ) : S →ₗ[ℂ] A :=
  (LinearMap.mulRight ℂ (x ^ n)).comp S.val.toLinearMap
private def expand (S : Subalgebra ℂ A) (x : A) : (ℕ →₀ S) →ₗ[ℂ] A :=
  Finsupp.lsum ℂ (termMap S x)

private theorem term_in (S : Subalgebra ℂ A) (x : A) (a : S) (n : ℕ) :
    (a:A)*x ^ n ∈ LinearMap.range (expand S x) := by
  exact ⟨Finsupp.single n a, by simp [expand,termMap]⟩

private def stabilize (J : Submodule ℂ A) : Subalgebra ℂ A where
  carrier := {a | ∀ z ∈ J, a*z ∈ J}
  algebraMap_mem' c z hz := by simpa [Algebra.smul_def] using J.smul_mem c hz
  add_mem' {a b} ha hb z hz := by rw [add_mul]; exact J.add_mem (ha z hz) (hb z hz)
  mul_mem' {a b} ha hb z hz := by rw [mul_assoc]; exact ha _ (hb z hz)

private def tower (S : Subalgebra ℂ A) (x : A) := Algebra.adjoin ℂ ((S : Set A) ∪ {x})

private theorem normal (S : Subalgebra ℂ A) (x : A)
    (hx : ∀ a ∈ S, x*a-a*x ∈ S) {z : A} (hz : z ∈ tower S x) :
    ∃ (n : ℕ) (a : ℕ → S), z = ∑ k ∈ range n, (a k : A)*x ^ k := by
  classical
  let J := LinearMap.range (expand S x)
  have ind (b : A) (h : ∀ (a : S) (k : ℕ), b*((a:A)*x ^ k) ∈ J) : b ∈ stabilize J := by
    rintro _ ⟨f,rfl⟩
    induction f using Finsupp.induction_linear with
    | zero => simp [J]
    | add f g hf hg => rw [map_add,mul_add]; exact J.add_mem hf hg
    | single k a => simpa [expand,termMap] using h a k
  have hs : tower S x ≤ stabilize J := by
    apply Algebra.adjoin_le
    rintro b (hb | hb)
    · apply ind
      intro a k
      rw [← mul_assoc]
      exact term_in S x (⟨b,hb⟩*a) k
    · have hbx : b=x := hb
      subst b
      apply ind
      intro a k
      let d : S := ⟨x*a-a*x,hx a a.2⟩
      have he : x*((a:A)*x^k) = (d:A)*x^k + (a:A)*x^(k+1) := by
        simp only [d, pow_succ', sub_mul, mul_assoc]
        abel
      rw [he]
      exact J.add_mem (term_in _ _ _ _) (term_in _ _ _ _)
  have h1 : (1:A) ∈ J := by simpa only [J,pow_zero,Subalgebra.coe_one,mul_one] using term_in S x 1 0
  have hz' : z ∈ J := by simpa using (hs hz : ∀ a ∈ J, z*a ∈ J) 1 h1
  obtain ⟨f,hf⟩ := hz'
  obtain ⟨n,hn⟩ := Finset.exists_nat_subset_range f.support
  refine ⟨n,f,hf.symm.trans ?_⟩
  exact Finsupp.sum_of_support_subset f hn _ (fun _ _ => by simp [termMap])

end Tower

private def base : Subalgebra ℂ U := Algebra.adjoin ℂ (Set.range us)
private theorem vmem (i : Fin 4) : us i ∈ base := Algebra.subset_adjoin ⟨i,rfl⟩
open scoped IsMulCommutative
private instance : IsMulCommutative base := Algebra.isMulCommutative_adjoin ℂ
  (by rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩; exact vv i j)
private def poly : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] U := base.val.comp (MvPolynomial.aeval (fun i => (⟨us i,vmem i⟩ : base)))
private theorem poly_X (i : Fin 4) : poly (X i) = us i := by simp [poly]
private theorem base_poly {a : U} (ha : a ∈ base) : ∃ p : MvPolynomial (Fin 4) ℂ, poly p = a := by
  apply (show base ≤ poly.range from Algebra.adjoin_le (by rintro _ ⟨i,rfl⟩; exact ⟨X i,poly_X i⟩)) ha
private theorem baseChange {x : U} {s : Set U} {D : Subalgebra ℂ U}
    (hs : Algebra.adjoin ℂ s ≤ D)
    (hx : ∀ z ∈ s, x*z-z*x ∈ D) : ∀ z ∈ Algebra.adjoin ℂ s, x*z-z*x ∈ D := by
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem z h => exact hx z h
  | algebraMap r => rw [← Algebra.commutes,sub_self]; exact D.zero_mem
  | add a b _ _ ha hb =>
    convert D.add_mem ha hb using 1
    noncomm_ring
  | mul a b h₁ h₂ ha hb =>
    convert D.add_mem (D.mul_mem (hs h₁) hb) (D.mul_mem ha (hs h₂)) using 1
    noncomm_ring

private def low := tower base (gen 1)
private def allU := tower low (gen 0)
private theorem sub_tower (S : Subalgebra ℂ U) (x : U) : S ≤ tower S x :=
  fun _ ha => Algebra.subset_adjoin (Or.inl ha)
private theorem mem_tower (S : Subalgebra ℂ U) (x : U) : x ∈ tower S x :=
  Algebra.subset_adjoin (Or.inr rfl)

private theorem normal_n : ∀ a ∈ base, gen 1*a-a*gen 1 ∈ base := by
  apply baseChange le_rfl
  rintro _ ⟨i,rfl⟩
  rw [nv]
  fin_cases i <;> first | exact vmem _ | exact base.zero_mem
private theorem normal_t0 : ∀ a ∈ base, gen 0*a-a*gen 0 ∈ base := by
  apply baseChange le_rfl
  rintro _ ⟨i,rfl⟩
  rw [tv]
  exact base.smul_mem (vmem _) _
private theorem normal_t : ∀ a ∈ low, gen 0*a-a*gen 0 ∈ low := by
  apply baseChange le_rfl
  rintro a (ha|ha)
  · exact sub_tower _ _ (normal_t0 a ha)
  · rw [show a=gen 1 from ha,tn]; exact mem_tower _ _

private theorem all_mem (z : U) : z ∈ allU := by
  have hg (i : Fin 6) : gen i ∈ allU := by
    fin_cases i
    · exact mem_tower _ _
    · exact sub_tower _ _ (mem_tower _ _)
    · exact sub_tower _ _ (sub_tower _ _ (vmem 0))
    · exact sub_tower _ _ (sub_tower _ _ (vmem 1))
    · exact sub_tower _ _ (sub_tower _ _ (vmem 2))
    · exact sub_tower _ _ (sub_tower _ _ (vmem 3))
  have hι (x : L) : UniversalEnvelopingAlgebra.ι ℂ x ∈ allU := by
    have he : x = ∑ i : Fin 6, x i • basisVec i := by
      funext j
      simp [basisVec,Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
    rw [he,map_sum]
    exact allU.sum_mem (fun i _ => by rw [map_smul]; exact allU.smul_mem (hg i) _)
  obtain ⟨w,rfl⟩ : ∃ w, UniversalEnvelopingAlgebra.mkAlgHom ℂ L w = z :=
    (UniversalEnvelopingAlgebra.ringCon ℂ L).mkₐ_surjective z
  induction w using TensorAlgebra.induction with
  | algebraMap r => simpa only [AlgHom.commutes] using allU.algebraMap_mem r
  | add a b ha hb => simpa using allU.add_mem ha hb
  | mul a b ha hb => simpa using allU.mul_mem ha hb
  | ι x => exact hι x

private def orderedSpan : Submodule ℂ U := Submodule.span ℂ (Set.range ordered)

private theorem monomial_ordered (d : Fin 4 →₀ ℕ) (n m : ℕ) :
    poly (monomial d 1) * (gen 1 ^ n * gen 0 ^ m) ∈ orderedSpan := by
  let e : Fin 6 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2, d 3, n, m]
  have hp : (monomial d (1 : ℂ)) = X 0 ^ d 0 * (X 1 ^ d 1 * (X 2 ^ d 2 * X 3 ^ d 3)) := by
    rw [monic_monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
    simp [Fin.prod_univ_succ]
  apply Submodule.subset_span
  refine ⟨e, ?_⟩
  rw [hp]
  simp only [map_mul, map_pow, poly_X, ordered]
  simp only [mul_assoc]
  rfl

private theorem poly_ordered (p : MvPolynomial (Fin 4) ℂ) (n m : ℕ) :
    poly p * (gen 1 ^ n * gen 0 ^ m) ∈ orderedSpan := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    have h : monomial d c = c • monomial d (1 : ℂ) := by rw [smul_monomial, smul_eq_mul, mul_one]
    rw [h, map_smul, smul_mul_assoc]
    exact orderedSpan.smul_mem c (monomial_ordered d n m)
  | add p q hp hq =>
    rw [map_add, add_mul]
    exact orderedSpan.add_mem hp hq

private theorem ordered_spans (z : U) : z ∈ orderedSpan := by
  obtain ⟨m, a, rfl⟩ := normal low (gen 0) normal_t (all_mem z)
  refine orderedSpan.sum_mem ?_
  intro j hj
  obtain ⟨n, b, hb⟩ := normal base (gen 1) normal_n (a j).2
  rw [hb, sum_mul]
  refine orderedSpan.sum_mem ?_
  intro k hk
  obtain ⟨p, hp⟩ := base_poly (b k).2
  simpa only [hp, mul_assoc] using poly_ordered p k j

private theorem evaluateAtOne_injective : Injective evaluateAtOne := by
  let M := Finsupp.linearCombination ℂ ordered
  have surj : Surjective M := by
    intro z
    have hz := ordered_spans z
    rw [orderedSpan, ← Finsupp.range_linearCombination] at hz
    exact hz
  have indep : LinearIndependent ℂ (evaluateAtOne ∘ ordered) := by
    have h : evaluateAtOne ∘ ordered = basisMonomials (Fin 6) ℂ := by
      funext d
      exact ordered_monomial d
    rw [h]
    exact (basisMonomials (Fin 6) ℂ).linearIndependent
  intro u v huv
  obtain ⟨a, rfl⟩ := surj u
  obtain ⟨b, rfl⟩ := surj v
  congr 1
  apply indep
  simpa only [M, Finsupp.linearCombination_apply, Finsupp.sum, Function.comp_apply,
    map_sum, map_smul] using huv

private def translateH : V →ₐ[ℂ] V :=
  aeval (fun i : Fin 6 => if i = 5 then X i + 23 else X i)

private theorem x_on_last (n m : ℕ) :
    rho (gen 1 ^ n * gen 0 ^ m) (X 3) = X 3 * (X 4 ^ n * (X 5 + 23)^m) := by
  induction n with
  | zero => simpa using h_on_last m
  | succ n ih =>
    rw [pow_succ', mul_assoc, map_mul, Module.End.mul_apply, ih, rho_n]
    have hC : (C (23 : ℂ) : V) = 23 := map_natCast _ 23
    have hz : shift (X 3 * (X 4 ^ n * (X 5 + 23)^m)) = 0 := by
      rw [← hC]
      simp [Derivation.leibniz, Derivation.leibniz_pow, shift, nextV]
    change shift _ + X 4 * (X 3 * (X 4 ^ n * (X 5 + 23)^m)) = _
    rw [hz, zero_add, pow_succ']
    ring

private theorem ordered_on_last (d : Fin 6 →₀ ℕ) :
    rho (ordered d) (X 3) = X 3 * translateH (evaluateAtOne (ordered d)) := by
  have he : evaluateAtOne (ordered d) =
      X 0 ^ d 0 * (X 1 ^ d 1 * (X 2 ^ d 2 * (X 3 ^ d 3 * (X 4 ^ d 4 * X 5 ^ d 5)))) :=
    ordered_evaluation _ _ _ _ _ _
  rw [he]
  simp only [ordered, mul_us_pow, x_on_last]
  simp only [translateH, map_mul, map_pow, aeval_X]
  norm_num [Fin.ext_iff, show (1 : Fin 4).castLE (by decide) = (1 : Fin 6) by decide,
    show (2 : Fin 4).castLE (by decide) = (2 : Fin 6) by decide,
    show (3 : Fin 4).castLE (by decide) = (3 : Fin 6) by decide]
  ring

private theorem on_last (z : U) :
    rho z (X 3) = X 3 * translateH (evaluateAtOne z) := by
  induction ordered_spans z using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨d,rfl⟩ := hu
    exact ordered_on_last d
  | zero => simp
  | add u v _ _ hu hv => simp [hu, hv, mul_add]
  | smul a u _ hu => simp [hu]

private theorem translate_of_commute (z : U) (hz : Commute (us 3) z) :
    translateH (evaluateAtOne z) = evaluateAtOne z := by
  have h := congrArg (fun t : U => rho t 1) hz.eq
  simp only [map_mul, Module.End.mul_apply, rho_v] at h
  change X 3 * evaluateAtOne z = rho z (X 3 * 1) at h
  rw [mul_one, on_last] at h
  exact (mul_left_cancel₀ (X_ne_zero 3) h).symm

private theorem polynomial_of_period {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (p : Polynomial R) {t : R} (ht' : t ≠ 0) (h : Polynomial.taylor t p = p) :
    p = Polynomial.C (p.coeff 0) := by
  open Polynomial in
  apply eq_C_of_natDegree_le_zero
  by_contra! hn
  let k := p.natDegree - 1
  have hk : k + 1 = p.natDegree := by omega
  let q := hasseDeriv k p
  have hq : q.natDegree ≤ 1 := (natDegree_hasseDeriv_le p k).trans (by omega)
  have he : q.eval t = q.coeff 0 := by
    rw [← taylor_coeff, h]
    simp [q, hasseDeriv_coeff]
  have hlin : q = Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) :=
    eq_X_add_C_of_degree_le_one (q.degree_le_natDegree.trans (by exact_mod_cast hq))
  have hz : q.coeff 1 * t = 0 := by
    conv at he => lhs; rw [hlin]
    simpa using he
  have h1 := (mul_eq_zero.mp hz).resolve_right ht'
  have hc : (p.natDegree : R) * p.leadingCoeff = 0 := by
    change (hasseDeriv k p).coeff 1 = 0 at h1
    rw [hasseDeriv_coeff, add_comm 1 k, Nat.choose_succ_self_right, hk, coeff_natDegree] at h1
    exact h1
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (leadingCoeff_ne_zero.mpr (by
    rintro rfl
    simp at hn))) hc

private theorem degreeH_of_translate (p : V) (hp : translateH p = p) :
    p.degreeOf 5 = 0 := by
  let e := finSuccEquiv' (5 : Fin 6)
  let f := (optionEquivLeft ℂ (Fin 5)).toAlgHom.comp (rename e)
  let T := (Polynomial.taylorAlgHom (23 : MvPolynomial (Fin 5) ℂ)).restrictScalars ℂ
  have he : T.comp f = f.comp translateH := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : i = 5
    · subst i
      simp [T, f, e, translateH, finSuccEquiv'_at, Polynomial.taylor_apply]
      exact (map_natCast f 23).symm
    · cases h : e i with
      | none => exact (hi ((finSuccEquiv'_eq_none (i := (5 : Fin 6)) (j := i)).mp h).symm).elim
      | some j => simp [T, f, translateH, hi, h, Polynomial.taylor_apply]
  have hper : Polynomial.taylor (23 : MvPolynomial (Fin 5) ℂ) (f p) = f p := by
    change (T.comp f) p = _
    rw [he, AlgHom.comp_apply, hp]
  have hconst := polynomial_of_period (f p) (by norm_num : (23 : MvPolynomial (Fin 5) ℂ) ≠ 0) hper
  have hd : (f p).natDegree = 0 := hconst ▸ Polynomial.natDegree_C _
  change (optionEquivLeft ℂ (Fin 5) (rename e p)).natDegree = 0 at hd
  rw [natDegree_optionEquivLeft, ← show e 5 = none from finSuccEquiv'_at 5,
      degreeOf_rename_of_injective e.injective] at hd
  exact hd

private theorem ordered_expansion (z : U) :
    z = ∑ d ∈ (evaluateAtOne z).support, coeff d (evaluateAtOne z) • ordered d := by
  apply evaluateAtOne_injective
  let p := evaluateAtOne z
  change p = evaluateAtOne (∑ d ∈ p.support, coeff d p • ordered d)
  rw [map_sum]
  conv_lhs => rw [p.as_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [map_smul]
  change monomial d (coeff d p) = coeff d p • rho (ordered d) 1
  rw [ordered_monomial, smul_monomial, smul_eq_mul, mul_one]

private theorem h_exponent_zero (z : U) (hz : Commute (us 3) z)
    (d : Fin 6 →₀ ℕ) (hd : d ∈ (evaluateAtOne z).support) : d 5 = 0 := by
  have he := degreeH_of_translate _ (translate_of_commute z hz)
  rw [degreeOf_eq_sup] at he
  exact Nat.eq_zero_of_le_zero ((Finset.le_sup (f := fun d : Fin 6 →₀ ℕ => d 5) hd).trans_eq he)

private theorem ordered_on_preceding (d : Fin 6 →₀ ℕ) (hd : d 5 = 0) :
    rho (ordered d) (X 2) =
      X 2 * evaluateAtOne (ordered d) + X 3 * pderiv 4 (evaluateAtOne (ordered d)) := by
  have he : evaluateAtOne (ordered d) =
      X 0 ^ d 0 * (X 1 ^ d 1 * (X 2 ^ d 2 * (X 3 ^ d 3 * (X 4 ^ d 4 * X 5 ^ d 5)))) :=
    ordered_evaluation _ _ _ _ _ _
  rw [he]
  simp only [ordered, hd, pow_zero, mul_one, mul_us_pow]
  cases h : d 4 with
  | zero =>
    simp [Derivation.leibniz, Derivation.leibniz_pow, Fin.ext_iff]
    ring
  | succ n =>
    rw [x_on_preceding]
    simp [Derivation.leibniz, Derivation.leibniz_pow, Fin.ext_iff, Nat.cast_succ]
    ring

private theorem on_preceding (z : U) (hz : Commute (us 3) z) :
    rho z (X 2) = X 2 * evaluateAtOne z + X 3 * pderiv 4 (evaluateAtOne z) := by
  rw [ordered_expansion z]
  simp only [map_sum, map_smul, Derivation.map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, mul_sum, ← Finset.sum_add_distrib, mul_smul_comm, ← smul_add]
  exact Finset.sum_congr rfl (fun d hd =>
    congrArg (fun v : V => coeff d (evaluateAtOne z) • v)
      (ordered_on_preceding d (h_exponent_zero z hz d hd)))

private theorem x_deriv_zero (z : U) (hz : Commute (us 3) z) (hw : Commute (us 2) z) :
    pderiv 4 (evaluateAtOne z) = 0 := by
  have h := congrArg (fun t : U => rho t 1) hw.eq
  simp only [map_mul, Module.End.mul_apply, rho_v] at h
  change X 2 * evaluateAtOne z = rho z (X 2 * 1) at h
  rw [mul_one, on_preceding z hz] at h
  exact (mul_eq_zero.mp (add_left_cancel (h.symm.trans (add_zero _).symm))).resolve_left (X_ne_zero 3)

private theorem x_exponent_zero (z : U) (hz : Commute (us 3) z) (hw : Commute (us 2) z)
    (d : Fin 6 →₀ ℕ) (hd : d ∈ (evaluateAtOne z).support) : d 4 = 0 := by
  by_contra hn
  let e := d - Finsupp.single (4 : Fin 6) 1
  have he : e + Finsupp.single 4 1 = d :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hn))
  have hc := congrArg (coeff e) (x_deriv_zero z hz hw)
  rw [coeff_pderiv, coeff_zero, he] at hc
  exact ((mul_ne_zero (mem_support_iff.mp hd)) (by exact_mod_cast Nat.succ_ne_zero (e 4))) hc

private theorem base_of_commutes (z : U) (hz : Commute (us 3) z) (hw : Commute (us 2) z) :
    z ∈ base := by
  rw [ordered_expansion z]
  apply base.sum_mem
  intro d hd
  apply base.smul_mem
  simp only [ordered, h_exponent_zero z hz d hd, x_exponent_zero z hz hw d hd, pow_zero, mul_one]
  exact base.mul_mem (base.pow_mem (vmem 0) _) (base.mul_mem (base.pow_mem (vmem 1) _)
    (base.mul_mem (base.pow_mem (vmem 2) _) (base.pow_mem (vmem 3) _)))

private theorem trace_ad (x : L) : LinearMap.trace ℂ L (LieAlgebra.ad ℂ L x) = 87*x 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 6))]
  simp [Matrix.trace, Fin.sum_univ_succ, LieAlgebra.ad_apply,
    show (fun y : L => ⁅x,y⁆) = br x from rfl, br]
  ring

private theorem rho_base (z : U) (hz : z ∈ base) :
    rho z = Algebra.lmul ℂ V (evaluateAtOne z) := by
  obtain ⟨p, rfl⟩ := base_poly hz
  have he : rho.comp poly = (Algebra.lmul ℂ V).comp (rename (Fin.castLE (by decide : 4 ≤ 6))) :=
    MvPolynomial.algHom_ext (fun i => by simp [poly_X, rho_v])
  have hh := DFunLike.congr_fun he p
  change rho (poly p) = Algebra.lmul ℂ V _ at hh
  have hp := congrArg (fun t : E => t 1) hh
  change evaluateAtOne (poly p) = _ * 1 at hp
  rw [mul_one] at hp
  rw [hp]
  exact hh

private theorem eigen_conditions (z : U) (h : ∀ a : L,
    UniversalEnvelopingAlgebra.ι ℂ a*z - z*UniversalEnvelopingAlgebra.ι ℂ a =
      LinearMap.trace ℂ L (LieAlgebra.ad ℂ L a) • z) :
    Commute (us 3) z ∧ Commute (us 2) z ∧
      ht (evaluateAtOne z) = (87 : ℂ) • evaluateAtOne z ∧ shift (evaluateAtOne z) = 0 := by
  have rel (i : Fin 6) : gen i*z - z*gen i = (87*basisVec i 0) • z := by
    simpa only [gen, trace_ad] using h (basisVec i)
  have hc (i : Fin 4) : Commute (us i) z := by
    apply sub_eq_zero.mp
    have hh := rel (vi i)
    fin_cases i <;> simpa [vi, us, basisVec, Pi.single_apply, Fin.ext_iff] using hh
  refine ⟨hc 3, hc 2, ?_, ?_⟩
  · have hh := congrArg (fun t : U => rho t 1) (rel 0)
    simp only [map_sub, map_mul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.mul_apply, rho_t, rho_base z (base_of_commutes z (hc 3) (hc 2))] at hh
    simpa [basisVec, Algebra.lmul, mul_comm, add_sub_cancel_right] using hh
  · have hh := congrArg (fun t : U => rho t 1) (rel 1)
    simp only [map_sub, map_mul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.mul_apply, rho_n, rho_base z (base_of_commutes z (hc 3) (hc 2))] at hh
    simpa [basisVec, Pi.single_apply, Fin.ext_iff, Algebra.lmul, mul_comm, add_sub_cancel_right] using hh

private abbrev Exp := Fin 6 →₀ ℕ
private def mon (a b c d : ℕ) : Exp := Finsupp.equivFunOnFinite.symm ![a,b,c,d,0,0]
private theorem m0 (a b c d : ℕ) : mon a b c d 0 = a := rfl
private theorem m1 (a b c d : ℕ) : mon a b c d 1 = b := rfl
private theorem m2 (a b c d : ℕ) : mon a b c d 2 = c := rfl
private theorem m3 (a b c d : ℕ) : mon a b c d 3 = d := rfl
private theorem exp_eta (m : Exp) (h₄ : m 4 = 0) (h₅ : m 5 = 0) : mon (m 0) (m 1) (m 2) (m 3) = m := by
  ext i; fin_cases i <;> first | rfl | exact h₄.symm | exact h₅.symm

private theorem shift_formula (p : V) :
    shift p = X 1*pderiv 0 p + X 2*pderiv 1 p + X 3*pderiv 2 p := by
  have e : shift = (X 1 : V) • (pderiv 0 : Derivation ℂ V V) + (X 2 : V) • (pderiv 1 : Derivation ℂ V V) + (X 3 : V) • (pderiv 2 : Derivation ℂ V V) := by
    apply derivation_ext
    intro i
    fin_cases i <;> simp [shift,nextV,Fin.ext_iff]
  exact congrArg (fun d : Derivation ℂ V V => d p) e

private theorem weight_formula (p : V) :
    ht p = (20:ℂ) • (X 0*pderiv 0 p) + (21:ℂ) • (X 1*pderiv 1 p) +
      (22:ℂ) • (X 2*pderiv 2 p) + (23:ℂ) • (X 3*pderiv 3 p) + X 4*pderiv 4 p := by
  have e : ht = (20:ℂ) • ((X 0 : V) • (pderiv 0 : Derivation ℂ V V)) + (21:ℂ) • ((X 1 : V) • (pderiv 1 : Derivation ℂ V V)) +
      (22:ℂ) • ((X 2 : V) • (pderiv 2 : Derivation ℂ V V)) + (23:ℂ) • ((X 3 : V) • (pderiv 3 : Derivation ℂ V V)) +
      (X 4 : V) • (pderiv 4 : Derivation ℂ V V) := by
    apply derivation_ext
    intro i
    fin_cases i <;> norm_num [ht,weight,Pi.single_apply,Fin.ext_iff]
  exact congrArg (fun d : Derivation ℂ V V => d p) e

private theorem euler_coeff (p : V) (m : Exp) (i : Fin 6) :
    coeff m (X i*pderiv i p) = (m i:ℂ)*coeff m p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add,mul_add,coeff_add,hp,hq]
  | monomial d r =>
    rw [X_mul_pderiv_monomial,coeff_smul]
    by_cases h : d=m
    · subst d; simp [nsmul_eq_mul]
    · simp [coeff_monomial,h]

private theorem possible (p : V) (he : ht p = (87:ℂ) • p) {m : Exp} (hc : coeff m p ≠ 0)
    (h₄ : m 4 = 0) (h₅ : m 5 = 0) :
    m = mon 0 1 3 0 ∨ m = mon 0 2 1 1 ∨ m = mon 1 0 2 1 ∨ m = mon 1 1 0 2 := by
  have hh := congrArg (coeff m) he
  rw [weight_formula] at hh
  simp only [coeff_add,coeff_smul,euler_coeff,smul_eq_mul,h₄,Nat.cast_zero,zero_mul,add_zero] at hh
  have wz : (20*(m 0:ℂ)+21*(m 1:ℂ)+22*(m 2:ℂ)+23*(m 3:ℂ)-87)*coeff m p=0 := by
    linear_combination hh
  have h := (mul_eq_zero.mp wz).resolve_right hc
  have hn : 20*m 0 + 21*m 1 + 22*m 2 + 23*m 3 = 87 := by
    exact_mod_cast sub_eq_zero.mp h
  have ht : m 0+m 1+m 2+m 3=4 := by omega
  have hm : (m 0=0 ∧ m 1=1 ∧ m 2=3 ∧ m 3=0) ∨ (m 0=0 ∧ m 1=2 ∧ m 2=1 ∧ m 3=1) ∨
      (m 0=1 ∧ m 1=0 ∧ m 2=2 ∧ m 3=1) ∨ (m 0=1 ∧ m 1=1 ∧ m 2=0 ∧ m 3=2) := by omega
  have exponentsEq (a b c d : ℕ) (h : m 0 = a ∧ m 1 = b ∧ m 2 = c ∧ m 3 = d) : m = mon a b c d :=
    (exp_eta m h₄ h₅).symm.trans (by rw [h.1, h.2.1, h.2.2.1, h.2.2.2])
  rcases hm with h|h|h|h
  · exact Or.inl (exponentsEq _ _ _ _ h)
  · exact Or.inr (Or.inl (exponentsEq _ _ _ _ h))
  · exact Or.inr (Or.inr (Or.inl (exponentsEq _ _ _ _ h)))
  · exact Or.inr (Or.inr (Or.inr (exponentsEq _ _ _ _ h)))

private theorem tr0 (a b c d : ℕ) :
    mon a b c d - Finsupp.single (1:Fin 6) 1 + Finsupp.single 0 1 =
      mon (a+1) (b-1) c d := by
  ext j
  fin_cases j <;> simp only [Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply] <;> norm_num [Fin.ext_iff] <;> rfl

private theorem tr1 (a b c d : ℕ) :
    mon a b c d - Finsupp.single (2:Fin 6) 1 + Finsupp.single 1 1 =
      mon a (b+1) (c-1) d := by
  ext j
  fin_cases j <;> simp only [Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply] <;> norm_num [Fin.ext_iff] <;> rfl

private theorem tr2 (a b c d : ℕ) :
    mon a b c d - Finsupp.single (3:Fin 6) 1 + Finsupp.single 2 1 =
      mon a b (c+1) (d-1) := by
  ext j
  fin_cases j <;> simp only [Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply] <;> norm_num [Fin.ext_iff] <;> rfl

private theorem no_eigen (p : V) (he : ht p = (87:ℂ) • p) (hd : shift p = 0)
    (hx : ∀ d ∈ p.support, d 4 = 0) (hh : ∀ d ∈ p.support, d 5 = 0) : p=0 := by
  classical
  have row (a b c d : ℕ) := congrArg (coeff (mon a b c d)) hd
  simp only [shift_formula,coeff_add,coeff_X_mul',Finsupp.mem_support_iff,coeff_pderiv,
    tr0,tr1,tr2,m0,m1,m2,m3,coeff_zero,Finsupp.tsub_apply,Finsupp.single_apply] at row
  have h1 := row 0 0 4 0
  have h2 := row 0 1 2 1
  have h3 := row 0 2 0 2
  have h4 := row 1 0 1 2
  norm_num [Fin.ext_iff] at h1 h2 h3 h4
  apply MvPolynomial.ext
  intro m
  rw [coeff_zero]
  by_contra h
  have hm := mem_support_iff.mpr h
  rcases possible p he h (hx m hm) (hh m hm) with rfl|rfl|rfl|rfl <;> apply h
  · exact h1
  · linear_combination (2*h2-6*h1+h3-h4)/5
  · linear_combination (h2-3*h1-2*h3+2*h4)/5
  · linear_combination (4*h3-2*h2+6*h1+h4)/5



private theorem finish_e (z : U) (h : ∀ a : L,
    UniversalEnvelopingAlgebra.ι ℂ a*z - z*UniversalEnvelopingAlgebra.ι ℂ a =
      LinearMap.trace ℂ L (LieAlgebra.ad ℂ L a) • z) : z = 0 := by
  obtain ⟨h₃, h₂, he, hd⟩ := eigen_conditions z h
  apply evaluateAtOne_injective
  rw [map_zero]
  exact no_eigen _ he hd (x_exponent_zero z h₃ h₂) (h_exponent_zero z h₃)


end
end MO323927.DirectModel

open MO323927.DirectModel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323927.main) := by
  intro h
  obtain ⟨z, hz, he⟩ := h L
  exact hz (finish_e z he)
