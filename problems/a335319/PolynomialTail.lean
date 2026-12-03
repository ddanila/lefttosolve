import Mathlib

open scoped BigOperators Polynomial
open Polynomial

namespace A335319

def CoeffBound (p q : ℝ[X]) : Prop :=
  ∀ n : ℕ, |p.coeff n| ≤ q.coeff n

theorem CoeffBound.nonneg {p q : ℝ[X]} (h : CoeffBound p q) (n : ℕ) :
    0 ≤ q.coeff n := (abs_nonneg _).trans (h n)

theorem CoeffBound.support_subset {p q : ℝ[X]} (h : CoeffBound p q) :
    p.support ⊆ q.support := by
  intro n hn
  exact mem_support_iff.mpr ((abs_pos.mpr (mem_support_iff.mp hn)).trans_le (h n)).ne'

theorem CoeffBound.sub {p₁ p₂ q₁ q₂ : ℝ[X]}
    (h₁ : CoeffBound p₁ q₁) (h₂ : CoeffBound p₂ q₂) :
    CoeffBound (p₁ - p₂) (q₁ + q₂) := by
  intro n
  rw [coeff_sub, coeff_add]
  exact (abs_sub _ _).trans (add_le_add (h₁ n) (h₂ n))

theorem CoeffBound.mul {p₁ p₂ q₁ q₂ : ℝ[X]}
    (h₁ : CoeffBound p₁ q₁) (h₂ : CoeffBound p₂ q₂) :
    CoeffBound (p₁ * p₂) (q₁ * q₂) := by
  intro n
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ij _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (h₁ ij.1) (h₂ ij.2) (abs_nonneg _) (h₁.nonneg _)

theorem CoeffBound.one : CoeffBound (1 : ℝ[X]) 1 := by
  intro n
  by_cases hn : n = 0 <;> simp [coeff_one, hn]

theorem CoeffBound.pow {p q : ℝ[X]} (h : CoeffBound p q) (n : ℕ) :
    CoeffBound (p^n) (q^n) := by
  induction n with
  | zero => simpa using CoeffBound.one
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem CoeffBound.eval_tail {p q : ℝ[X]} (h : CoeffBound p q)
    {N : ℕ} (hvanish : ∀ i < N, p.coeff i = 0) {r x : ℝ} (hr : 0 < r)
    (hx : 0 ≤ x) (hxr : x ≤ r) :
    |p.eval x| ≤ (x / r)^N * q.eval r := by
  simp only [eval_eq_sum, sum_def, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg h.support_subset ?_)
  · intro i hi
    have hNi : N ≤ i := by
      by_contra! hlt
      exact mem_support_iff.mp hi (hvanish i hlt)
    have hdiv : 0 ≤ x / r := div_nonneg hx hr.le
    have hpow : (x / r)^i ≤ (x / r)^N :=
      pow_le_pow_of_le_one hdiv ((div_le_one hr).mpr hxr) hNi
    rw [abs_mul, abs_of_nonneg (pow_nonneg hx _),
      show x^i = (x/r)^i * r^i by rw [← mul_pow, div_mul_cancel₀ _ hr.ne']]
    calc
      _ = (x/r)^i * (|p.coeff i| * r^i) := by ring
      _ ≤ (x/r)^N * (q.coeff i * r^i) :=
        mul_le_mul hpow (mul_le_mul_of_nonneg_right (h i) (pow_nonneg hr.le _))
          (mul_nonneg (abs_nonneg _) (pow_nonneg hr.le _)) (pow_nonneg hdiv _)
      _ = _ := by ring
  · intro i _ _
    exact mul_nonneg (pow_nonneg (div_nonneg hx hr.le) _) (mul_nonneg (h.nonneg i) (pow_nonneg hr.le _))

theorem CoeffBound.prod {ι : Type*} (S : Finset ι) (p q : ι → ℝ[X])
    (h : ∀ i ∈ S, CoeffBound (p i) (q i)) :
    CoeffBound (∏ i ∈ S, p i) (∏ i ∈ S, q i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using CoeffBound.one
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem CoeffBound.one_sub_X_pow (n : ℕ) :
    CoeffBound (1 - X^n : ℝ[X]) (1 + X^n) := by
  refine CoeffBound.one.sub ?_
  intro i
  by_cases hi : i = n <;> simp [coeff_X_pow, hi]

theorem prod_one_sub_lower {ι : Type*} (S : Finset ι) (d : ι → ℝ)
    (hd : ∀ i ∈ S, 0 ≤ d i ∧ d i ≤ 1) :
    1 - (∑ i ∈ S, d i) ≤ ∏ i ∈ S, (1 - d i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have hdi := hd i (Finset.mem_insert_self _ _)
    have hrest j hj := hd j (Finset.mem_insert_of_mem hj)
    have hsum : 0 ≤ ∑ j ∈ S, d j := Finset.sum_nonneg fun j hj => (hrest j hj).1
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    calc
      _ ≤ (1 - d i) * (1 - ∑ j ∈ S, d j) := by
        nlinarith only [mul_nonneg hdi.1 hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hrest) (sub_nonneg.mpr hdi.2)

theorem prod_one_sub_pow_lower {ι : Type*} (S : Finset ι) (x : ι → ℝ) (w : ι → ℕ)
    (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 1) :
    1 - (∑ i ∈ S, (w i : ℝ) * x i) ≤ ∏ i ∈ S, (1 - x i)^w i := by
  let d (i : ι) : ℝ := 1 - (1 - x i)^w i
  have hd (i : ι) (hi : i ∈ S) : 0 ≤ d i ∧ d i ≤ 1 := by
    have h := hx i hi
    have hpow : (1 - x i)^w i ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr h.2) (by linarith [h.1])
    exact ⟨sub_nonneg.mpr hpow, by dsimp [d]; linarith [pow_nonneg (sub_nonneg.mpr h.2) (w i)]⟩
  have hsum : (∑ i ∈ S, d i) ≤ ∑ i ∈ S, (w i : ℝ) * x i := by
    apply Finset.sum_le_sum
    intro i hi
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -x i by linarith [(hx i hi).2]) (w i)
    dsimp [d]
    rw [← sub_eq_add_neg] at h
    linarith
  exact (sub_le_sub_left hsum 1).trans (by simpa only [d, sub_sub_cancel] using (prod_one_sub_lower S d hd))

theorem prod_one_add_pow_upper {ι : Type*} (S : Finset ι) (x : ι → ℝ) (w : ι → ℕ)
    (hx : ∀ i ∈ S, 0 ≤ x i) :
    (∏ i ∈ S, (1 + x i)^w i) ≤ Real.exp (∑ i ∈ S, (w i : ℝ) * x i) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod
  · intro i hi
    positivity [hx i hi]
  · intro i hi
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity [hx i hi]) (by simpa [add_comm] using Real.add_one_le_exp (x i)) _

theorem CoeffBound.add {p₁ p₂ q₁ q₂ : ℝ[X]}
    (h₁ : CoeffBound p₁ q₁) (h₂ : CoeffBound p₂ q₂) :
    CoeffBound (p₁ + p₂) (q₁ + q₂) := by
  intro n
  rw [coeff_add, coeff_add]
  exact (abs_add_le _ _).trans (add_le_add (h₁ n) (h₂ n))

theorem CoeffBound.X_pow (n : ℕ) : CoeffBound (X^n : ℝ[X]) (X^n) := by
  intro i
  by_cases hi : i = n <;> simp [coeff_X_pow, hi]

noncomputable def localPolyDen : ℝ[X] := (1-X)^2 * (1+X)

noncomputable def localPolyProd (S : Finset ℕ) (w : ℕ → ℕ) : ℝ[X] :=
  ∏ i ∈ S, (1-X^i)^w i

noncomputable def localPolyMajorant (S : Finset ℕ) (w : ℕ → ℕ) : ℝ[X] :=
  ∏ i ∈ S, (1+X^i)^w i

theorem localPolyProd_coeffBound (S : Finset ℕ) (w : ℕ → ℕ) :
    CoeffBound (localPolyProd S w) (localPolyMajorant S w) :=
  CoeffBound.prod S _ _ fun i _ => (CoeffBound.one_sub_X_pow i).pow (w i)

theorem localPolyMajorant_at_quarter {S : Finset ℕ} {w : ℕ → ℕ}
    (h : (∑ i ∈ S, (w i : ℝ) * (1/4 : ℝ)^i) ≤ 1/10) :
    (localPolyMajorant S w).eval (1/4) ≤ 2 := by
  simp only [localPolyMajorant, eval_prod, eval_pow, eval_add, eval_one, eval_X]
  calc
    _ ≤ Real.exp (∑ i ∈ S, (w i : ℝ) * (1/4 : ℝ)^i) :=
      prod_one_add_pow_upper S _ w (fun _ _ => by positivity)
    _ ≤ Real.exp (1/10) := Real.exp_le_exp.mpr h
    _ ≤ 2 :=
      (Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)).le.trans (by norm_num)

theorem localPolyProd_lower {S : Finset ℕ} {w : ℕ → ℕ}
    (h : (∑ i ∈ S, (w i : ℝ) * (1/4 : ℝ)^i) ≤ 1/10) {x : ℝ}
    (hx : 0 ≤ x) (hxr : x ≤ 1/4) :
    9/10 ≤ (localPolyProd S w).eval x := by
  simp only [localPolyProd, eval_prod, eval_pow, eval_sub, eval_one, eval_X]
  have hsum : (∑ i ∈ S, (w i : ℝ) * x^i) ≤ 1/10 :=
    (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxr i) (Nat.cast_nonneg _)).trans h
  have hb := prod_one_sub_pow_lower S (fun i => x^i) w
    (fun i _ => ⟨pow_nonneg hx _, pow_le_one₀ hx (by linarith)⟩)
  linarith

set_option maxRecDepth 1024 in
theorem local_tail_error (S : Finset ℕ) (positive negative : ℕ → ℕ)
    (hp : (∑ i ∈ S, (positive i : ℝ) * (1/4 : ℝ)^i) ≤ 1/10)
    (hn : (∑ i ∈ S, (negative i : ℝ) * (1/4 : ℝ)^i) ≤ 1/10)
    (hvanish : ∀ i < 81,
      (((localPolyDen + X^2) * localPolyProd S positive) -
        localPolyDen * localPolyProd S negative).coeff i = 0)
    {x : ℝ} (hx : 0 ≤ x) (hxr : x ≤ 1/4) :
    let A := (localPolyDen + X^2) * localPolyProd S positive
    let B := localPolyDen * localPolyProd S negative
    0 < B.eval x ∧ |A.eval x / B.eval x - 1| ≤ 24 * (4*x)^81 := by
  let A := (localPolyDen + X^2) * localPolyProd S positive
  let B := localPolyDen * localPolyProd S negative
  let M := (1+X : ℝ[X])^2 * (1+X)
  have hden : CoeffBound localPolyDen M := by
    simpa only [localPolyDen, M, pow_one] using
      ((CoeffBound.one_sub_X_pow 1).pow 2).mul (CoeffBound.one.add (CoeffBound.X_pow 1))
  let Q := (M+X^2) * localPolyMajorant S positive + M * localPolyMajorant S negative
  have hbound : CoeffBound (A-B) Q :=
    ((hden.add (CoeffBound.X_pow 2)).mul (localPolyProd_coeffBound S positive)).sub
      (hden.mul (localPolyProd_coeffBound S negative))
  have hQ : Q.eval (1/4) ≤ 12 := by
    have hpos := localPolyMajorant_at_quarter hp
    have hneg := localPolyMajorant_at_quarter hn
    simp only [Q, M, eval_add, eval_mul, eval_pow, eval_one, eval_X]
    norm_num
    linarith
  have hD : 9/16 ≤ localPolyDen.eval x := by
    simp only [localPolyDen, eval_mul, eval_pow, eval_sub, eval_add, eval_one, eval_X]
    have hleft : (3/4 : ℝ)^2 ≤ (1-x)^2 := by gcongr; linarith
    have hright : 1 ≤ 1 + x := by linarith
    have := mul_le_mul hleft hright (by norm_num : (0 : ℝ) ≤ 1)
      (sq_nonneg (1-x))
    norm_num at this
    exact this
  have hB : 1/2 < B.eval x := by
    have hprod := localPolyProd_lower hn hx hxr
    simp only [B, eval_mul]
    have := mul_le_mul hD hprod (by norm_num : (0 : ℝ) ≤ 9/10) (by linarith)
    linarith
  have ht := hbound.eval_tail hvanish (by norm_num : (0 : ℝ) < 1/4) hx hxr
  have hs : (x / (1/4 : ℝ))^81 = (4*x)^81 := by congr 1; ring
  rw [hs, eval_sub] at ht
  change 0 < B.eval x ∧ _
  refine ⟨by linarith, ?_⟩
  have hbpos : 0 < B.eval x := by linarith
  rw [div_sub_one hbpos.ne', abs_div, abs_of_pos hbpos]
  apply (div_le_iff₀ hbpos).mpr
  have hpow : 0 ≤ (4*x)^81 := pow_nonneg (mul_nonneg (by norm_num) hx) _
  calc
    _ ≤ (4*x)^81 * Q.eval (1/4) := ht
    _ ≤ (4*x)^81 * 12 := mul_le_mul_of_nonneg_left hQ hpow
    _ = (24 * (4*x)^81) * (1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hB.le (mul_nonneg (by norm_num) hpow)

end A335319

namespace A335319

theorem prod_relative_error {ι : Type*} (S : Finset ι) (r d : ι → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hhalf : ε ≤ 1/2)
    (hd : ∀ i ∈ S, 0 ≤ d i) (hr : ∀ i ∈ S, |r i - 1| ≤ d i)
    (hs : (∑ i ∈ S, d i) ≤ ε) :
    |(∏ i ∈ S, r i) - 1| ≤ 2*ε := by
  classical
  have hdle (i : ι) (hi : i ∈ S) : d i ≤ ε :=
    (Finset.single_le_sum (fun j hj => hd j hj) hi).trans hs
  have hd' i hi : 0 ≤ d i ∧ d i ≤ 1 := ⟨hd i hi, by linarith [hdle i hi]⟩
  have hsub i hi : 0 ≤ 1-d i := sub_nonneg.mpr (hd' i hi).2
  have hr' (i : ι) (hi : i ∈ S) : 1-d i ≤ r i ∧ r i ≤ 1+d i := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hr i hi)
    constructor <;> linarith
  have hr0 i hi : 0 ≤ r i := (hsub i hi).trans (hr' i hi).1
  have hprod0 : 0 ≤ ∏ i ∈ S, r i := Finset.prod_nonneg hr0
  have hlow : 1-ε ≤ ∏ i ∈ S, (1-d i) :=
    (by linarith : 1-ε ≤ 1-∑ i ∈ S, d i).trans (prod_one_sub_lower S d hd')
  have hlo : 1-ε ≤ ∏ i ∈ S, r i :=
    hlow.trans (Finset.prod_le_prod hsub fun i hi => (hr' i hi).1)
  have hmul : (∏ i ∈ S, r i) * (∏ i ∈ S, (1-d i)) ≤ 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_one
    · exact fun i hi => mul_nonneg (hr0 i hi) (hsub i hi)
    · intro i hi
      calc
        r i * (1-d i) ≤ (1+d i)*(1-d i) :=
          mul_le_mul_of_nonneg_right (hr' i hi).2 (hsub i hi)
        _ ≤ 1 := by nlinarith only [sq_nonneg (d i)]
  have hu : (∏ i ∈ S, r i) * (1-ε) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hlow hprod0).trans hmul
  have hbig : (∏ i ∈ S, r i) ≤ 1+2*ε := by
    apply le_of_mul_le_mul_right _ (show 0 < 1-ε by linarith)
    refine hu.trans ?_
    have h := mul_nonneg hε (show 0 ≤ 1-2*ε by linarith)
    nlinarith only [h]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem hasProd_relative_error {ι : Type*} (f g d : ι → ℝ) {a b ε : ℝ}
    (hf : HasProd f a) (hg : HasProd g b) (hb : 0 < b)
    (hε : 0 ≤ ε) (hhalf : ε ≤ 1/2)
    (hd : ∀ i, 0 ≤ d i) (hr : ∀ i, |f i / g i - 1| ≤ d i)
    (hs : ∀ s : Finset ι, (∑ i ∈ s, d i) ≤ ε) :
    |a-b| ≤ (2*ε)*b := by
  have h := hf.div₀ hg hb.ne'
  have hc : IsClosed {x : ℝ | |x-1| ≤ 2*ε} :=
    isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  have hlim : |a/b-1| ≤ 2*ε :=
    hc.mem_of_tendsto h (Filter.Eventually.of_forall fun s =>
      prod_relative_error s (fun i => f i / g i) d hε hhalf
        (fun i _ => hd i) (fun i _ => hr i) (hs s))
  calc
    |a-b| = |a/b-1| * b := by
      rw [show |a/b-1| * b = |(a/b-1)*b| by rw [abs_mul, abs_of_pos hb],
        sub_mul, div_mul_cancel₀ _ hb.ne']
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hlim hb.le

end A335319
