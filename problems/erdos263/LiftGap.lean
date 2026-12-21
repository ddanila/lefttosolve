import DenominatorLift

/-! Relative separation of two denominator lifts with identical reduced data. -/
namespace LiftGap263
open Finset DenominatorLift263

theorem difference {u x g v w b y z c : ℕ} (a : Step u x g v w b)
    (d : Step u x g y z c) (vp : 0 < v) (wp : 0 < w) :
    (z:ℝ)/w-1 = (2-(g:ℝ)*x/(v+(g:ℝ)*x))*((y:ℝ)/v-1) +
      ((y:ℝ)-v)^2/(v*(v+(g:ℝ)*x)) := by
  have t : (v:ℝ)^2 + (g:ℝ)*x*v = (g:ℝ)*u*w := by exact_mod_cast quadratic a
  have r : (y:ℝ)^2 + (g:ℝ)*x*y = (g:ℝ)*u*z := by exact_mod_cast quadratic d
  have h : (0:ℝ) < v+(g:ℝ)*x := by positivity
  field_simp
  nlinarith [congrArg (fun t : ℝ => t*z) t,congrArg (fun t : ℝ => t*w) r]

noncomputable def loss (u g v : ℕ → ℕ) (i : ℕ) : ℝ :=
  (g i:ℝ)*u (i+1)/(v i+(g i:ℝ)*u (i+1))

theorem separation {u g v y b c : ℕ → ℕ} {m n : ℕ} (mn : m ≤ n)
    (vp : ∀ i, 0 < v i) (start : v m ≤ y m)
    (a : ∀ i, m ≤ i → i < n → Step (u i) (u (i+1)) (g i) (v i) (v (i+1)) (b i))
    (d : ∀ i, m ≤ i → i < n → Step (u i) (u (i+1)) (g i) (y i) (y (i+1)) (c i)) :
    (2:ℝ)^(n-m)*(1-(∑ i ∈ Ico m n, loss u g v i)/2)*((y m:ℝ)/v m-1) ≤
      (y n:ℝ)/v n-1 := by
  induction n,mn using Nat.le_induction with
  | base => simp
  | succ n le ih =>
    have prev := ih (fun i mi l => a i mi (by omega)) (fun i mi l => d i mi (by omega))
    have vn := vp n
    have ep : 0 ≤ loss u g v n := by unfold loss; positivity
    have e : loss u g v n ≤ 1 := by
      unfold loss
      apply (div_le_one (by positivity)).mpr
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have r : 0 ≤ (y m:ℝ)/v m-1 := sub_nonneg.mpr
      ((one_le_div (by exact_mod_cast vp m : (0:ℝ)<v m)).mpr (by exact_mod_cast start))
    have t : 0 ≤ ∑ i ∈ Ico m n, loss u g v i := by
      apply sum_nonneg
      intro i _
      unfold loss
      positivity
    have z := difference (a n le (by omega)) (d n le (by omega)) vn (vp (n+1))
    rw [z,sum_Ico_succ_top le,show n+1-m = n-m+1 by omega,pow_succ]
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_left prev (show 0 ≤ 2-loss u g v n by linarith))
    have h := mul_nonneg (mul_nonneg (mul_nonneg
      (show 0 ≤ (2:ℝ)^(n-m) by positivity) ep) t) r
    linarith only [h]

open Filter Joint263

theorem sharp {b u v g U : ℕ → ℕ} (o : Orbit b u v g U) (hb : ∀ i, 0 < b i)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ m in atTop, ∀ n ≥ m, ∀ y c : ℕ → ℕ, v m ≤ y m →
      (∀ i, m ≤ i → i < n → Step (u i) (u (i+1)) (g i) (y i) (y (i+1)) (c i)) →
      (2:ℝ)^(n-m)*(1-ε)*((y m:ℝ)/v m-1) ≤ (y n:ℝ)/v n-1 := by
  have sm : Summable (fun j => (1:ℝ)/b j) := by
    by_contra no
    have z := (o.data 0).2.2
    simp only [tail,zero_add,tsum_eq_zero_of_not_summable no,mul_zero,Nat.cast_eq_zero] at z
    have := Nat.pos_of_mul_pos_right (show 0 < u 0*U 0 from o.flow.hp 0)
    omega
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp sm ε ep
  obtain ⟨N,hN⟩ := exists_nat_subset_range s
  obtain ⟨a,ha⟩ := eventually_atTop.1 (o.limit.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num)))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop a] with m nm am n mn y c start d
  have low : (∑ i ∈ Ico m n, (1:ℝ)/b i) ≤ ε := by
    have z := hs (Ico m n) (disjoint_left.mpr (by
      intro i hi mem
      have := mem_range.mp (hN mem)
      have := (mem_Ico.mp hi).1
      omega))
    rw [Real.norm_eq_abs] at z
    exact (le_abs_self _).trans z.le
  have cap : (∑ i ∈ Ico m n, loss u g v i) ≤ 2*ε := by
    apply le_trans _ (mul_le_mul_of_nonneg_left low (show (0:ℝ) ≤ 2 by norm_num))
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have up : (0:ℝ) < u i := by
      exact_mod_cast Nat.pos_of_mul_pos_right (show 0 < u i*U i from o.flow.hp i)
    have bp : (0:ℝ) < b i := by exact_mod_cast hb i
    have t : (b i:ℝ)*u i = v i + (g i:ℝ)*u (i+1) := by exact_mod_cast (o.move i).2.1
    unfold loss
    rw [← t,o.ru,mul_comm (b i:ℝ),← div_div, mul_div_cancel_right₀ _ up.ne',
      ← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (ha i (am.trans (mem_Ico.mp hi).1)).le bp.le
  apply le_trans _ (separation mn (fun i => (o.data i).2.1) start (fun i _ _ => orbit o i) d)
  have r : 0 ≤ (y m:ℝ)/v m-1 := sub_nonneg.mpr
    ((one_le_div (by exact_mod_cast (o.data m).2.1 : (0:ℝ)<v m)).mpr (by exact_mod_cast start))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) r

#print axioms difference
#print axioms separation
#print axioms sharp
end LiftGap263
