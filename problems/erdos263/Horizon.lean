import Aggregate

/-! Uniform loss bounds from every sufficiently late start. -/
namespace Horizon263
open Filter Finset Joint263 Budget263 Aggregate263 Topology ReducedSeries263

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem localBound {R : ℝ} (one : 1 < R) :
    ∀ᶠ m in atTop, Low u m → ∀ n ≥ m,
      (lost v m n : ℝ)^2 ≤ R^(n-m) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.limit.eventually (gt_mem_nhds one))
  filter_upwards [eventually_ge_atTop N] with m nm low n mn
  have eq : ((∏ i ∈ Ico m n, g i : ℕ):ℝ)*u n = (∏ i ∈ Ico m n, rate b i)*u m := by
    induction n,mn using Nat.le_induction with
    | base => simp
    | succ n le ih =>
      rw [prod_Ico_succ_top le,prod_Ico_succ_top le,Nat.cast_mul,mul_assoc,h.ru]
      linear_combination rate b n * ih
  have up : 0 < (u m:ℝ) := by
    exact_mod_cast Nat.pos_of_mul_pos_right (show 0 < u m*U m from h.flow.hp _)
  have bd : (lost v m n:ℝ)^2 ≤ ((∏ i ∈ Ico m n, g i : ℕ):ℝ) := by
    exact_mod_cast Nat.le_of_dvd (prod_pos fun i _ => (h.move i).1) (Aggregate263.square h mn)
  have r := prod_le_prod (s := Ico m n) (fun i _ => (h.flow.rp i).le)
    (fun i hi => (hN i (nm.trans (mem_Ico.mp hi).1)).le)
  rw [prod_const,Nat.card_Ico] at r
  apply le_of_mul_le_mul_right _ up
  exact (mul_le_mul bd (by exact_mod_cast low n mn : (u m:ℝ) ≤ u n) up.le (by positivity)).trans
    (eq.le.trans (mul_le_mul_of_nonneg_right r up.le))

lemma prefixSmall (k : ℕ) :
    ∀ᶠ n in atTop, ((∏ j ∈ range (n+1), g j) * u (n+1)) ^ k < 2^n := by
  let X (i : ℕ) := (∏ j ∈ range i, g j) * u i
  have up (i : ℕ) : 0 < u i := Nat.pos_of_mul_pos_right (show 0 < u i*U i from h.flow.hp _)
  have xp (i : ℕ) : 0 < X i := Nat.mul_pos (prod_pos fun j _ => (h.move j).1) (up i)
  have xr : Tendsto (fun n => (X (n+1):ℝ)/X n) atTop (𝓝 1) := by
    refine h.limit.congr' (Eventually.of_forall fun i => ?_)
    symm
    apply (div_eq_iff (by exact_mod_cast (xp i).ne' : (X i:ℝ) ≠ 0)).mpr
    unfold X
    rw [prod_range_succ,mul_assoc,Nat.cast_mul,Nat.cast_mul,h.ru,Nat.cast_mul]
    ring
  have r : Tendsto (fun n => ((X (n+1)^k:ℕ):ℝ)/((X n^k:ℕ):ℝ)) atTop (𝓝 1) := by
    simpa only [Nat.cast_pow,div_pow,one_pow] using xr.pow k
  filter_upwards [Sparse263.subexp (fun i => X i ^ k) (fun i => pow_pos (xp i) _)
    r 2 (by norm_num)] with n small
  change X (n+1)^k < 2^n
  exact_mod_cast small

theorem globalBound (k : ℕ) :
    ∀ᶠ n in atTop, ∀ m ≤ n, lost v m n ^ k < 2^n := by
  let X (i : ℕ) := (∏ j ∈ range i, g j) * u i
  have up (i : ℕ) : 0 < u i := Nat.pos_of_mul_pos_right (show 0 < u i*U i from h.flow.hp _)
  have xp (i : ℕ) : 0 < X i := Nat.mul_pos (prod_pos fun j _ => (h.move j).1) (up i)
  filter_upwards [prefixSmall h k] with n t m mn
  have dv : lost v m n ∣ X (n+1) := by
    apply dvd_mul_of_dvd_left
    exact ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans (Aggregate263.square h mn)).trans
      (prod_dvd_prod_of_subset _ _ g fun i hi => mem_range.mpr
        ((mem_Ico.mp hi).2.trans (Nat.lt_succ_self _)))
  exact (Nat.pow_le_pow_left (Nat.le_of_dvd (xp _) dv) k).trans_lt t

theorem huge (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) :
    ∀ᶠ m in atTop, 2^2^m ≤ v m := by
  filter_upwards [lim.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),
    PrimeCollapse263.rateBound h,h.escape.eventually (eventually_ge_atTop 4),
    eventually_ge_atTop 3] with m l r up big
  have bp : 0 < b m := Nat.pos_of_mul_pos_right (show 0 < b m*u m by
    rw [(h.move m).2.1]; exact Nat.add_pos_left (h.data m).2.1 _)
  have t : 2^2^m < 2*b m := by
    unfold A at l
    exact_mod_cast (div_lt_iff₀ (by exact_mod_cast bp : (0:ℝ) < b m)).mp l
  have a : 8 ≤ 2^2^m := by
    exact (show 8 ≤ (2:ℕ)^2^3 by decide).trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) big))
  have e := (h.move m).2.1
  have := r m le_rfl
  nlinarith [show 4 < b m by omega]

theorem horizon (K k : ℕ) :
    ∀ᶠ m in atTop, ∀ n ≥ m, n-m ≤ K*2^m →
      lost v m n ^ k < 2^2^m ∧ v m ^ k < common v m n ^ k * 2^2^m := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (globalBound h (k*(K+1)))
  filter_upwards [eventually_ge_atTop N] with m nm n mn len
  have l : n ≤ 2^m*(K+1) := by
    rw [mul_add,mul_one,mul_comm (2^m) K]
    have := m.lt_two_pow_self
    omega
  have t := (hN n (nm.trans mn) m mn).trans_le (Nat.pow_le_pow_right (by decide) l)
  rw [pow_mul,pow_mul] at t
  have a : lost v m n ^ k < 2^2^m := lt_of_not_ge
    (fun bad => t.not_ge (Nat.pow_le_pow_left bad (K+1)))
  have eq : common v m n * lost v m n = v m := Nat.mul_div_cancel' (commonDvd le_rfl mn)
  have cp := Nat.pos_of_dvd_of_pos (commonDvd le_rfl mn) (h.data m).2.1
  refine ⟨a,?_⟩
  calc
    _ = (common v m n * lost v m n)^k := by rw [eq]
    _ < _ := by rw [mul_pow]; exact Nat.mul_lt_mul_of_pos_left a (pow_pos cp k)

theorem survival (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) (K k : ℕ) :
    ∀ᶠ m in atTop, ∀ n ≥ m, n-m ≤ K*2^m →
      v m ^ k < common v m n ^ (k+1) ∧ hit v u m n ^ (k+1) < v m := by
  filter_upwards [horizon h K (k+1),huge h lim] with m budget big n mn len
  obtain ⟨l,r⟩ := budget n mn len
  have dv := Aggregate263.encounter h mn
  have lp : 0 < lost v m n := Nat.div_pos (Nat.le_of_dvd (h.data m).2.1 (commonDvd le_rfl mn))
    (Nat.pos_of_dvd_of_pos (commonDvd le_rfl mn) (h.data m).2.1)
  refine ⟨?_,(Nat.pow_le_pow_left (Nat.le_of_dvd lp dv) (k+1)).trans_lt (l.trans_le big)⟩
  suffices v m ^ k * v m < common v m n ^ (k+1) * v m from Nat.lt_of_mul_lt_mul_right this
  rw [← pow_succ]
  exact r.trans_le (Nat.mul_le_mul_left _ big)

#print axioms localBound
#print axioms globalBound
#print axioms huge
#print axioms horizon
#print axioms survival
end Horizon263
