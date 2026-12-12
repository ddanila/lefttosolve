import Mathlib
import PowerTargets
import OMAStatements.S_oeis_a266314

/-! Quadratic substitution in the cyclotomic factor for perfect powers. -/
namespace PowerTargets
open Polynomial IntermediateField
noncomputable section

private lemma affine {f : ℚ[X]} (hf : Irreducible f) (c : ℚ) (hc : c ≠ 0) :
    Irreducible (f.comp (1 + C c * X)) := by
  let L : ℚ[X] := 1 + C c * X
  let R : ℚ[X] := C c⁻¹ * (X-1)
  have e : L.comp R = X := by
    simp only [L,R,add_comp,one_comp,mul_comp,C_comp,X_comp]
    rw [← mul_assoc,← C.map_mul,mul_inv_cancel₀ hc,C_1]
    ring
  have d : R.comp L = X := by
    simp only [L,R,mul_comp,C_comp,sub_comp,X_comp,one_comp,add_sub_cancel_left]
    rw [← mul_assoc,← C.map_mul,inv_mul_cancel₀ hc,C_1,one_mul]
  exact (MulEquiv.irreducible_iff (algEquivOfCompEqX L R e d)).mpr hf

private lemma nonsquare {p : ℕ} (hp : p.Prime) (x : ℚ) : x^2 ≠ p := by
  intro e
  have h := congrArg Rat.num e
  rw [Rat.num_pow,Rat.num_natCast] at h
  have pr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  exact pr.not_isSquare ⟨x.num,by rw [← h,pow_two]⟩

private lemma quadratic {K : Type} [Field K] {f : K[X]} (hf : Irreducible f) (hm : f.Monic)
    (even : Even f.natDegree) (ns : ∀ t : K, t^2 ≠ f.coeff 0) :
    Irreducible (f.comp (X^2)) := by
  apply Polynomial.irreducible_comp hm (monic_X_pow 2) hf
  intro E _ _ x hx
  rw [Polynomial.map_pow,map_X]
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro t ht
  have hi : IsIntegral K x := by
    apply of_not_not
    intro hn
    exact hf.ne_zero (hx.symm.trans (minpoly.eq_zero hn))
  let pb := IntermediateField.adjoin.powerBasis hi
  have hmin : minpoly K pb.gen = f := by
    rw [show pb.gen = AdjoinSimple.gen K x from adjoin.powerBasis_gen hi,minpoly_gen,hx]
  have hnorm := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
  rw [← pb.natDegree_minpoly,hmin,even.neg_one_pow,one_mul] at hnorm
  apply ns (Algebra.norm K t)
  rw [← map_pow, ht, ← hnorm]
  rfl

theorem cyclotomicQuadratic {p : ℕ} (hp : p.Prime) (odd : Odd p)
    (c : ℚ) (hc : c ≠ 0) :
    Irreducible (((cyclotomic p ℚ).comp (1+C c*X)).comp (X^2)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let L : ℚ[X] := 1 + C c*X
  let f := (cyclotomic p ℚ).comp L
  have hf : Irreducible f := affine (cyclotomic.irreducible_rat hp.pos) c hc
  have dl : L.natDegree = 1 := by
    dsimp [L]
    rw [natDegree_add_eq_right_of_natDegree_lt] <;> simp [natDegree_C_mul hc]
  have lc : L.leadingCoeff = c := by
    dsimp [L]
    rw [leadingCoeff_add_of_degree_lt,leadingCoeff_C_mul_X]
    simp [degree_C_mul_X hc]
  have df : f.natDegree = p-1 := by
    simp [f,natDegree_comp,dl,natDegree_cyclotomic,Nat.totient_prime hp]
  have lf : f.leadingCoeff = c^(p-1) := by
    dsimp [f]
    rw [leadingCoeff_comp (by omega : L.natDegree ≠ 0),lc,
      (cyclotomic.monic p ℚ).leadingCoeff,natDegree_cyclotomic,Nat.totient_prime hp,one_mul]
  have zf : f.coeff 0 = p := by
    simp [coeff_zero_eq_eval_zero,f,L,cyclotomic_prime,eval_finsetSum]
  have unit : IsUnit (C f.leadingCoeff⁻¹) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero))).map C
  have even : Even (p-1) := by obtain ⟨k,e⟩ := odd; exact ⟨k,by omega⟩
  have h := quadratic ((irreducible_mul_isUnit unit).mpr hf)
    (monic_mul_leadingCoeff_inv hf.ne_zero)
    (by simpa [df,natDegree_mul_C,leadingCoeff_ne_zero.mpr hf.ne_zero] using even)
    (by
      intro t e
      rw [coeff_mul_C,zf,lf] at e
      obtain ⟨k,hk⟩ := even
      apply nonsquare hp (t*c^k)
      rw [mul_pow,e,← pow_mul,show k*2 = p-1 by omega,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hc),mul_one])
  rw [mul_comp,C_comp] at h
  exact (irreducible_mul_isUnit unit).mp h

theorem polynomialWitness {p : ℕ} (hp : p.Prime) (odd : Odd p) (b : ℤ) (hb : b ≠ 0) :
    ∃ f : ℚ[X], Irreducible f ∧ ∀ u : ℕ,
      f.eval (u:ℚ) = (factor p b (2*u+1) : ℚ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let c : ℚ := -2 / b
  have nb : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  have hc : c ≠ 0 := div_ne_zero (by norm_num) nb
  have ir := affine (cyclotomicQuadratic hp odd c hc) 2 (by norm_num)
  have unit : IsUnit (C ((-(b:ℚ))^(p-1))) :=
    (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr nb))).map C
  refine ⟨_,(irreducible_mul_isUnit unit).mpr ir,?_⟩
  intro u
  rw [eval_mul,eval_C,eval_comp,eval_comp,eval_comp,cyclotomic_prime,eval_finsetSum,Finset.sum_mul]
  simp only [eval_add,eval_one,eval_pow,eval_mul,eval_C,eval_X,factor]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  have le : i ≤ p-1 := by have := Finset.mem_range.mp hi; omega
  have e : (1+c*(1+2*(u:ℚ))^2)*(-b) = 2*(2*(u:ℚ)+1)^2-b := by
    dsimp [c]
    field_simp
    ring
  rw [← e,mul_pow, mul_assoc,← pow_add,Nat.add_sub_of_le le]

/-- Prime-value hypothesis in the integer-valued polynomial formulation.
The use of absolute values permits either sign for the leading coefficient. -/
def PrimeValues : Prop :=
  ∀ F : ℕ → ℤ, (∃ f : ℚ[X], Irreducible f ∧ ∀ n : ℕ, f.eval (n:ℚ) = (F n : ℚ)) →
    (∀ q : ℕ, q.Prime → ∃ n : ℕ, ¬ (q:ℤ) ∣ F n) →
    ∀ N : ℕ, ∃ n > N, (F n).natAbs.Prime

theorem perfectPowerCase (H : PrimeValues) (p : ℕ) (pr : p.Prime) (hp : Odd p)
    (a : ℤ) (ha : a ≠ 0) :
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ a^p+x^p = y^2+z^2 := by
  apply ofPrimeValues p hp _ a ha
  intro b hb N
  have nz : b ≠ 0 := by obtain ⟨j,e⟩ := hb; omega
  obtain ⟨u,hu,prime⟩ := H (fun u => factor p b (2*u+1)) (polynomialWitness pr hp b nz)
    (admissible pr hp hb) N
  let t : ℤ := 2*u+1
  have ht : 0 < t := by dsimp [t]; positivity
  have pos : 0 < factor p b t := by
    have lt : (-b)^p < (2*t^2-b)^p := hp.strictMono_pow (by nlinarith)
    rw [hp.neg_pow] at lt
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*t^2 by positivity) h
    rw [← identity hp] at this
    linarith
  exact ⟨u,_,hu,prime,by rw [Int.natCast_natAbs,abs_of_pos pos]⟩

private lemma linearResidue (q : ℕ) (hq : q.Prime) (ne : q ≠ 2) (r y : ℤ) :
    ∃ u : ℕ, r+8*u ≡ y [ZMOD q] := by
  let _ : Fact q.Prime := ⟨hq⟩
  have two : (2 : ZMod q) ≠ 0 := by
    have nd : ¬ q ∣ 2 := fun h => ne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 q).mp nd
  have eight : (8 : ZMod q) ≠ 0 := by rw [show (8:ZMod q) = 2^3 by ring]; exact pow_ne_zero _ two
  refine ⟨(((y:ZMod q)-r)/8).val,?_⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val,mul_div_cancel₀ _ eight,add_sub_cancel]

theorem otherCase (H : PrimeValues) (p : ℕ) (pr : p.Prime) (hp : Odd p)
    (m : ℤ) (no : ¬ ∃ a : ℤ, a^p = m) :
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m+x^p = y^2+z^2 := by
  have ir : Irreducible (X^p-C (-(m:ℚ))) := by
    apply X_pow_sub_C_irreducible_of_prime pr
    intro b e
    have d := congrArg Rat.den e
    rw [Rat.den_pow,← Int.cast_neg,Rat.den_intCast] at d
    have hd := Rat.coe_int_num_of_den_eq_one ((Nat.pow_eq_one.mp d).resolve_right pr.ne_zero)
    apply no
    refine ⟨-b.num,?_⟩
    have eq : ((-b.num:ℤ):ℚ)^p = (m:ℚ) := by rw [Int.cast_neg,hd,hp.neg_pow,e,neg_neg]
    exact_mod_cast eq
  let d : ℤ := if m % 2 = 0 then 1 else 2
  have hd : d = 1 ∨ d = 2 := by unfold d; split <;> simp
  let r := d-m
  let x := fun u : ℕ => r+8*(u:ℤ)
  let F := fun u : ℕ => (m+(x u)^p)/d
  have hF (u : ℕ) : m+(x u)^p = d*F u ∧ F u ≡ 1 [ZMOD 4] := by
    have odd : Odd (x u) := by rw [Int.odd_iff]; dsimp [x,r,d]; split <;> omega
    obtain ⟨t,ht⟩ := (oddPower odd hp).dvd
    have e : x u = d-m+8*u := rfl
    dsimp only [F]
    rw [Int.modEq_iff_dvd]
    rcases hd with h|h <;> rw [h] <;> omega
  have poly : ∃ f : ℚ[X], Irreducible f ∧ ∀ u : ℕ, f.eval (u:ℚ) = (F u:ℚ) := by
    have tr := (MulEquiv.irreducible_iff (taylorEquiv ((r:ℚ)-1))).mpr ir
    change Irreducible (taylor _ _) at tr
    rw [taylor_apply] at tr
    have unit : IsUnit (C (d:ℚ)⁻¹) :=
      (isUnit_iff_ne_zero.mpr (inv_ne_zero (by exact_mod_cast (show d ≠ 0 by omega)))).map C
    refine ⟨_,(irreducible_mul_isUnit unit).mpr (affine tr 8 (by norm_num)),?_⟩
    intro u
    simp only [eval_mul,eval_C,eval_comp,eval_sub,eval_pow,eval_X,eval_add,eval_one]
    have eq : (m:ℚ) + ((r:ℚ)+8*u)^p = (d:ℚ)*(F u:ℚ) := by
      exact_mod_cast (hF u).1
    have nd : (d:ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    rw [show (1+8*(u:ℚ)+(r-1)) = r+8*(u:ℚ) by ring,sub_neg_eq_add,add_comm,eq]
    field_simp
  have adm (q : ℕ) (hq : q.Prime) : ∃ u, ¬ (q:ℤ) ∣ F u := by
    by_cases ne : q = 2
    · subst q
      refine ⟨0,?_⟩
      have := (hF 0).2.dvd
      push_cast
      omega
    by_contra! h
    have dv (y : ℤ) : (q:ℤ) ∣ m+y^p := by
      obtain ⟨u,hu⟩ := linearResidue q hq ne r y
      apply ((hu.pow p).add_left m).dvd_iff.mp
      change (q:ℤ) ∣ m+(x u)^p
      rw [(hF u).1]
      exact dvd_mul_of_dvd_right (h u) _
    have one : (q:ℤ) ∣ 1 := by simpa [zero_pow pr.ne_zero] using dvd_sub (dv 1) (dv 0)
    exact hq.not_dvd_one (by exact_mod_cast one)
  obtain ⟨u,hu,prime⟩ := H F poly adm m.natAbs
  have hx : 0 < x u := by dsimp [x,r]; omega
  have val : 0 < F u := by
    have h : x u ≤ (x u)^p := le_self_pow₀ (by omega) pr.ne_zero
    have e := (hF u).1
    have : m+x u > 0 := by dsimp [x,r]; omega
    rcases hd with h|h <;> rw [h] at e <;> omega
  obtain ⟨k,hk⟩ : ∃ k : ℕ, d = 2^k := by
    rcases hd with h|h
    · exact ⟨0,by simp [h]⟩
    · exact ⟨1,by simp [h]⟩
  have abs : ((F u).natAbs:ℤ) = F u := by rw [Int.natCast_natAbs,abs_of_pos val]
  obtain ⟨y,z,hy,hz,h⟩ := scaledPrime _ k prime (by rw [abs]; exact (hF u).2)
  exact ⟨x u,y,z,hx,hy,hz,by rw [(hF u).1,hk,← abs]; exact h⟩

/-- Conditional solution of the original statement for every odd prime.
PrimeValues is an explicit hypothesis, not an axiom. -/
theorem conditional (H : PrimeValues) : type_of% @OMA.S_oeis_a266314.main := by
  intro p pr hp m
  by_cases zero : m = 0
  · obtain ⟨k,e⟩ := hp
    refine ⟨2,2^k,2^k,by decide,by positivity,by positivity,?_⟩
    rw [zero,e,pow_succ,mul_comm 2 k,pow_mul]
    ring
  by_cases h : ∃ a : ℤ, a^p = m
  · obtain ⟨a,rfl⟩ := h
    exact perfectPowerCase H p pr hp a (by intro ha; simp [ha,zero_pow pr.ne_zero] at zero)
  exact otherCase H p pr hp m h

#print axioms polynomialWitness
#print axioms conditional

end
end PowerTargets
