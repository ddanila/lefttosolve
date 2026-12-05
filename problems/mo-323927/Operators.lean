import Mathlib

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

private theorem mul_us_pow (i : Fin 4) (n : ℕ) (u : U) :
    rho (us i ^ n * u) 1 = X (i.castLE (by decide)) ^ n * rho u 1 := by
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
      simp [ht, weight, MvPolynomial.smul_eq_C_mul, show (C (20 : ℂ) : V) = 20 from map_natCast _ 20] <;> ring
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

end
end MO323927.DirectModel
