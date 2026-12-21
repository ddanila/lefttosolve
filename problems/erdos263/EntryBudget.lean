import Frequency

/-! Simultaneous entry costs and the time needed to raise the future minimum. -/
namespace EntryBudget263
open Filter Finset Joint263 RecordSeries263 Density263 Budget263 Retained263 Frequency263
variable {b u v g U p : ℕ → ℕ} {K N m n i : ℕ}

lemma extend (h : Group b p K N) (ni : N ≤ i) : Group b p K i :=
  ⟨h.prime,h.large,h.sep,fun j hj => (h.old j hj).trans (Finset.lcm_dvd fun _ hx =>
    dvd_lcm (f := b) (mem_range.mpr ((mem_range.mp hx).trans_le ni)))⟩

variable (o : Orbit b u v g U) (hb : ∀ i, 0 < b i)
include o hb

theorem packed (h : Group b p K N) (ni : N ≤ i) :
    ∃ P : ℕ, 2^arrivals U p K i ≤ P ∧ P ∣ shared b i ∧ P^2 ∣ g i ∧ P^3 ∣ cost g b i := by
  let S := (range K).filter (fun j => ¬ p j ∣ U i ∧ p j ∣ U (i+1))
  let T := S.image p
  have card : T.card = arrivals U p K i := by
    have inj : Set.InjOn p S := by
      intro x hx y hy eq
      exact by_contra fun ne => h.sep x (mem_range.mp (mem_filter.mp hx).1)
        y (mem_range.mp (mem_filter.mp hy).1) ne eq
    unfold T
    rw [card_image_of_injOn inj]
    simp [S,arrivals,enter]
  have facts (r : ℕ) (hr : r ∈ T) :
      r.Prime ∧ r^1 ∣ shared b i ∧ r^2 ∣ g i ∧ r^3 ∣ cost g b i := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
    obtain ⟨jk,a,c⟩ := mem_filter.mp hj
    have pr := h.prime j (mem_range.mp jk)
    exact ⟨pr,Reentry263.entry o hb pr (show 0 < 1 by decide)
      (by simpa using (extend h ni).old j (mem_range.mp jk)) a c⟩
  have pr := fun r hr => (facts r hr).1
  refine ⟨∏ r ∈ T, r,?_,?_,Repayment263.pack T pr (fun r hr => (facts r hr).2.2.1),
    Repayment263.pack T pr (fun r hr => (facts r hr).2.2.2)⟩
  · rw [← card,← prod_const]
    exact prod_le_prod' fun r hr => (pr r hr).two_le
  simpa using Repayment263.pack T pr (fun r hr => (facts r hr).2.1)

theorem power (h : Group b p K N) (ni : N ≤ i) :
    2^arrivals U p K i ≤ shared b i := by
  obtain ⟨P,l,d,_⟩ := packed o hb h ni
  exact l.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (hb i)) d)

theorem duration (h : Group b p K N) (D : ℕ) :
    ∀ᶠ m in atTop, Low U m → ∀ n ≥ m, total U p K m n * D ≤ n-m := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((eventually_ge_atTop N).and
    ((o.limit.pow D).eventually (gt_mem_nhds (show (1:ℝ)^D < 2 by simp))))
  filter_upwards [eventually_ge_atTop a] with m am l n mn
  have up : 0 < (U m:ℝ) := by
    exact_mod_cast Nat.pos_of_mul_pos_left (show 0 < u m*U m from o.flow.hp _)
  have bd : (2:ℝ)^total U p K m n ≤ ∏ i ∈ Ico m n, rate b i := by
    apply le_of_mul_le_mul_right _ up
    rw [Levels263.balance o mn]
    unfold total
    rw [← prod_pow_eq_pow_sum]
    exact mul_le_mul (prod_le_prod (fun _ _ => by positivity) (fun i hi => by
      exact_mod_cast power o hb h (ha i (am.trans (mem_Ico.mp hi).1)).1))
      (by exact_mod_cast l n mn) up.le (by positivity)
  apply (pow_le_pow_iff_right₀ (show (1:ℝ) < 2 by norm_num)).mp
  rw [pow_mul]
  apply (pow_le_pow_left₀ (by positivity) bd D).trans
  rw [← prod_pow]
  have e := prod_le_prod (s := Ico m n) (fun i _ => pow_nonneg (o.flow.rp i).le D)
    (fun i hi => (ha i (am.trans (mem_Ico.mp hi).1)).2.le)
  simpa using e

theorem slow (kp : 0 < K) (h : Group b p K N)
    (bd : ∀ᶠ i in atTop, low U (i+1) ≤ low U i + K) (D : ℕ) :
    ∀ᶠ s in atTop, ∃ m n, Levels263.edge U s m ∧ Levels263.edge U (2*s) n ∧
      s ≤ 4*C p K*total U p K m n ∧ D*s ≤ n-m := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((eventually_ge_atTop N).and
    (bd.and (duration o hb h (D*(4*C p K)))))
  filter_upwards [doubling o hb kp (extend h (ha a le_rfl).1)] with s hs
  obtain ⟨m,n,am,mn,x,y,l,_,r⟩ := hs
  have z : excess U K m n = 0 := sum_eq_zero fun i hi =>
    if_neg (not_lt.mpr (ha i (am.trans (mem_Ico.mp hi).1)).2.1)
  rw [z,zero_add] at r
  refine ⟨m,n,x,y,r,(Nat.mul_le_mul_left D r).trans ?_⟩
  rw [← mul_assoc,mul_comm]
  exact (ha m am).2.2 l n mn.le

theorem sublinear (kp : 0 < K) (h : Group b p K N)
    (bd : ∀ᶠ i in atTop, low U (i+1) ≤ low U i + K) (D : ℕ) :
    ∀ᶠ n in atTop, D * low U n < n := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (slow o hb kp h bd (4*D))
  obtain ⟨j,hj⟩ := eventually_atTop.1 (o.escU.eventually (eventually_ge_atTop (2*a+4)))
  filter_upwards [eventually_ge_atTop j] with n jn
  obtain ⟨t,nt,e⟩ := attains U n
  have big := hj t (jn.trans nt)
  let s := (low U n - 1)/2
  have lo : 2*s < low U n := by unfold s; omega
  have hi : low U n ≤ 4*s := by unfold s; omega
  obtain ⟨m,k,_,y,_,time⟩ := ha s (by unfold s; omega)
  have kn : k < n := lt_of_not_ge fun nk => lo.not_ge ((below U nk).trans y.1)
  have r := Nat.mul_le_mul_left D hi
  rw [← mul_assoc,mul_comm D 4] at r
  omega

#print axioms packed
#print axioms power
#print axioms duration
#print axioms slow
#print axioms sublinear
end EntryBudget263
