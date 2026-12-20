import Orbit

/-! A polynomial shadow with vanishing absolute error must eventually
be exact. The tail recurrence excludes a simple pattern of three values. -/
namespace PolynomialTail263
open Filter Topology Polynomial Orbit263 ReducedSeries263

private lemma lock (d : ℕ) (F : ℤ → ℤ) (c : ℝ) (X : ℕ → ℤ)
    (degree : (fwdDiff (1:ℤ))^[d] F = 0)
    (close : Tendsto (fun n => (X n:ℝ) - c*F n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, (X n:ℝ) = c*F n := by
  induction d generalizing F X with
  | zero =>
    change F = 0 at degree
    subst F
    filter_upwards [Metric.tendsto_nhds.mp close 1 one_pos] with n hn
    simp only [Pi.zero_apply,Int.cast_zero,mul_zero,sub_zero,Real.dist_eq,abs_lt] at hn
    have l : -1 < X n := by exact_mod_cast hn.1
    have u : X n < 1 := by exact_mod_cast hn.2
    simp [show X n = 0 by omega]
  | succ d ih =>
    rw [Function.iterate_succ_apply] at degree
    let Y (n : ℕ) := X (n+1)-X n
    have next : Tendsto (fun n => (Y n:ℝ)-c*fwdDiff (1:ℤ) F n) atTop (𝓝 0) := by
      have t := (close.comp (tendsto_add_atTop_nat 1)).sub close
      rw [sub_zero] at t
      refine t.congr' (Eventually.of_forall fun i => ?_)
      simp only [Y,Function.comp_apply,fwdDiff,Nat.cast_succ,Int.cast_sub]
      ring
    obtain ⟨N,hN⟩ := eventually_atTop.1 (ih _ _ degree next)
    let e (i : ℕ) := (X i:ℝ)-c*F i
    have const : ∀ i ≥ N, e i = e N := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => rfl
      | succ i hi he =>
        have t := hN i hi
        simp only [Y,Int.cast_sub,fwdDiff] at t
        rw [← he]
        unfold e
        rw [Nat.cast_succ]
        linarith
    have zero := tendsto_nhds_unique close
      (tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N,fun i hi => (const i hi).symm⟩) :
        Tendsto e atTop (𝓝 (e N)))
    exact eventually_atTop.2 ⟨N,fun i hi => sub_eq_zero.mp ((const i hi).trans zero.symm)⟩

/-- At three successive arguments the pattern C,C/2,C/3 with C nonzero
is incompatible with the integer recurrence, even at negative arguments. -/
theorem exclude (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (P : ℤ[X]) (c : ℝ) (cp : c ≠ 0)
    (close : Tendsto (fun n => scaledPrefix b n - c*P.eval (n:ℤ)) atTop (𝓝 0))
    (j : ℤ) (nz : P.eval j ≠ 0)
    (two : 2*P.eval (j+1) = P.eval j) (three : 3*P.eval (j+2) = P.eval j) :
    Irrational (∑' n, (1:ℝ) / b n) := by
  by_contra rat
  obtain ⟨q,U,G,R,vp,approx,zero,_,_,_,_,_,recX⟩ := representation b hb lim rat
  have track : Tendsto (fun n => ((U n:ℤ):ℝ) - (q*c)*P.eval (n:ℤ)) atTop (𝓝 0) := by
    have t := (close.const_mul (q:ℝ)).add zero
    rw [mul_zero, zero_add] at t
    refine t.congr' (Eventually.of_forall fun i => ?_)
    dsimp only
    rw [Int.cast_natCast,approx]
    ring
  obtain ⟨m,hm⟩ := eventually_atTop.1
    (lock _ _ _ _ P.fwdDiff_iter_degree_add_one_eq_zero track)
  simp only [Int.cast_natCast] at hm
  let d := P.eval (j+1)
  have dn : d ≠ 0 := by unfold d; intro h; rw [h,mul_zero] at two; exact nz two.symm
  let n := m*d.natAbs + (j % d).toNat
  have nd : d ∣ (n:ℤ)-j := by
    have hh : 0 ≤ j % d := Int.emod_nonneg _ dn
    unfold n
    rw [Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg hh,add_sub_assoc]
    exact dvd_add (dvd_mul_of_dvd_right (by simp) _)
      (by rw [Int.emod_def]; exact ⟨-(j/d),by ring⟩)
  have high : m ≤ n := by
    have := Nat.mul_le_mul_left m (Int.natAbs_pos.mpr dn)
    unfold n
    omega
  have e : (b n:ℝ)^2*U n + U (n+2) = (b n+(b (n+1):ℝ))*U (n+1) := by
    exact_mod_cast recX n
  rw [hm n high,hm (n+2) (by omega),hm (n+1) (by omega)] at e
  have h : (b n:ℝ)^2*P.eval (n:ℤ) + P.eval ((n+2:ℕ):ℤ) =
      (b n+(b (n+1):ℝ))*P.eval ((n+1:ℕ):ℤ) := by
    apply mul_left_cancel₀ (mul_ne_zero vp.ne' cp)
    linear_combination e
  have r : (b n:ℤ)^2*P.eval (n:ℤ) + P.eval ((n:ℤ)+2) =
      (b n+(b (n+1):ℤ))*P.eval ((n:ℤ)+1) := by exact_mod_cast h
  have carry (k : ℤ) : d ∣ P.eval ((n:ℤ)+k)-P.eval (j+k) :=
    (show d ∣ (n:ℤ)+k-(j+k) by simpa using nd).trans (sub_dvd_eval_sub _ _ P)
  have a : d ∣ P.eval (n:ℤ) := by
    have t := carry 0
    simp only [add_zero] at t
    exact (dvd_sub_left (show d ∣ P.eval j from two ▸ dvd_mul_left _ _)).mp t
  have f : d ∣ P.eval ((n:ℤ)+1) := (dvd_sub_left (dvd_refl d)).mp (carry 1)
  have l : d ∣ P.eval ((n:ℤ)+2) := by
    apply (dvd_add_right (dvd_mul_of_dvd_right a ((b n:ℤ)^2))).mp
    rw [r]
    exact dvd_mul_of_dvd_right f _
  obtain ⟨z,hz⟩ := (dvd_sub_right l).mp (carry 2)
  have bad : 3*z = 2 := by
    apply mul_left_cancel₀ dn
    change 2*d = _ at two
    rw [hz] at three
    linear_combination three - two
  omega

noncomputable def numerator (k : ℕ) : ℤ[X] :=
  X * ∏ i ∈ Finset.range k, (X + C (i:ℤ))

private theorem vanish (k i : ℕ) (hi : i < k) : (numerator k).eval (-(i:ℤ)) = 0 := by
  simp only [numerator,eval_mul,eval_X,eval_prod,eval_add,eval_C]
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by simp),mul_zero]

/-- All integral orders at least three. The polynomial part is forced
by the approximation and has the forbidden pattern at 1-k, 2-k, 3-k. -/
theorem integralOrder (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (k : ℕ) (hk : 3 ≤ k) (c : ℝ) (cp : c ≠ 0)
    (close : Tendsto (fun n : ℕ => scaledPrefix b n -
      c*(((numerator k).eval (n:ℤ):ℤ):ℝ)/((n:ℝ)+k)) atTop (𝓝 0)) :
    Irrational (∑' n, (1:ℝ) / b n) := by
  let Q := numerator k
  let a := -(k:ℤ)
  have nz : Q.eval a ≠ 0 := by
    simp only [Q,a,numerator,eval_mul,eval_X,eval_prod,eval_add,eval_C]
    exact mul_ne_zero (by omega) (Finset.prod_ne_zero_iff.mpr fun i hi => by
      have := Finset.mem_range.mp hi
      omega)
  obtain ⟨P,hP⟩ := (show X-C a ∣ Q-C (Q.eval a) from X_sub_C_dvd_sub_C_eval)
  have eq (n : ℤ) : Q.eval n - Q.eval a = (n-a)*P.eval n := by
    simpa using congrArg (Polynomial.eval n) hP
  have vanishAt (j : ℕ) (hj : 1 ≤ j) (jl : j ≤ 3) : (j:ℤ)*P.eval (a+j) = -Q.eval a := by
    have e := eq (a+j)
    rw [show Q.eval (a+j) = 0 by
      rw [show a+j = -((k-j:ℕ):ℤ) by unfold a; omega]
      exact vanish k _ (by omega),zero_sub,add_sub_cancel_left] at e
    exact e.symm
  have e1 := vanishAt 1 le_rfl (by decide)
  have e2 := vanishAt 2 (by decide) (by decide)
  have e3 := vanishAt 3 (by decide) le_rfl
  norm_num at e1 e2 e3
  apply exclude b hb lim P c cp _ (a+1)
  · rw [e1]; exact neg_ne_zero.mpr nz
  · rw [show a+1+1 = a+2 by ring,e2,e1]
  · rw [show a+1+2 = a+3 by ring,e3,e1]
  have growth : Tendsto (fun n : ℕ => (n:ℝ)+k) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (Nat.cast_nonneg k))
      tendsto_natCast_atTop_atTop
  have decay : Tendsto (fun n : ℕ => c*Q.eval a/((n:ℝ)+k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop growth
  have t := close.add decay
  rw [add_zero] at t
  refine t.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  have r : ((Q.eval (i:ℤ):ℤ):ℝ) - Q.eval a = ((i:ℝ)+k)*P.eval (i:ℤ) := by
    have l := congrArg (Int.cast (R := ℝ)) (eq i)
    push_cast at l
    rw [show (a:ℝ) = -(k:ℝ) by simp [a],sub_neg_eq_add] at l
    exact l
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  change scaledPrefix b i - c*((Q.eval (i:ℤ):ℤ):ℝ)/((i:ℝ)+k) + _ = _
  field_simp
  linear_combination -c*r

#print axioms exclude
#print axioms integralOrder
end PolynomialTail263
