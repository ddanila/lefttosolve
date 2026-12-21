import Clearance
import Adaptive

/-! A window with fixed relative gain contains a merger even if some
individual jumps exceed the cap, provided their relative masses are summable. -/
namespace LocalBlocks263
open Filter Finset Joint263 JumpMass263 Budget263 Topology

lemma account {u : ℕ → ℕ} {m n J C : ℕ} (mn : m ≤ n)
    (big : 20*C < u m) (pos : ∀ i ≥ m, 0 < u i)
    (small : (∑ i ∈ Ico m n, mass u J i) ≤ 1/(40*((C:ℝ)+1)))
    (bound : ∀ a ≥ m, ∀ b ≥ a, b ≤ n → (∀ i, a ≤ i → i < b → u (i+1) ≤ u i+J) →
      u b ≤ u a+C) : (u n:ℝ) ≤ (6/5)*u m := by
  let A := 2*(u m:ℝ)*(C+1)
  let B (i : ℕ) := (u m:ℝ)+A*∑ j ∈ Ico m i, mass u J j
  have large : 20*(C:ℝ) < u m := by exact_mod_cast big
  have top (i : ℕ) (hi : i ≤ n) : B i+C ≤ (6/5)*(u m:ℝ) := by
    have le := (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right hi)
      (fun j _ _ => nonneg u J j)).trans small
    have z := mul_le_mul_of_nonneg_left le (show 0 ≤ A by unfold A; positivity)
    have e : A*(1/(40*((C:ℝ)+1))) = (u m:ℝ)/20 := by
      unfold A; field_simp; ring
    rw [e] at z
    unfold B
    linarith
  have prefixBound (i : ℕ) (mi : m ≤ i) (hi : i ≤ n) :
      ∃ t ≥ m, t ≤ i ∧ (u t:ℝ) ≤ B i ∧ ∀ j, t ≤ j → j < i → u (j+1) ≤ u j+J := by
    induction i,mi using Nat.le_induction with
    | base => exact ⟨m,le_rfl,le_rfl,by simp [B],by intros; omega⟩
    | succ i mi ih =>
      obtain ⟨t,mt,ti,lt,steps⟩ := ih (by omega)
      have add : B (i+1) = B i+A*mass u J i := by
        unfold B; rw [sum_Ico_succ_top mi,mul_add,add_assoc]
      rw [add]
      by_cases jump : u i+J < u (i+1)
      · refine ⟨i+1,by omega,le_rfl,?_,by intros; omega⟩
        have v : (u i:ℝ) ≤ u t+(C:ℝ) := by exact_mod_cast bound t mt i ti (by omega) steps
        have ip : 0 < (u i:ℝ) := by exact_mod_cast pos i mi
        have le : (u i:ℝ) ≤ 2*(u m:ℝ) := by linarith [top i (by omega)]
        have rise : (u i:ℝ)+1 ≤ u (i+1) := by exact_mod_cast (show u i+1 ≤ u (i+1) by omega)
        have cost := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right le (show 0 ≤ (C:ℝ)+1 by positivity)) (nonneg u J i)
        change _ ≤ A*mass u J i at cost
        have e : (u i:ℝ)*(C+1)*mass u J i = (C+1:ℝ)*(u (i+1)-(u i:ℝ)) := by
          rw [mass,if_pos jump]
          field_simp
        rw [e] at cost
        nlinarith [Nat.cast_nonneg (α := ℝ) C]
      refine ⟨t,mt,by omega,le_add_of_le_of_nonneg lt (mul_nonneg
        (by unfold A; positivity) (nonneg u J i)),?_⟩
      intro j tj ji
      rcases (show j ≤ i by omega).eq_or_lt with rfl | l
      · omega
      exact steps j tj l
  obtain ⟨t,mt,tn,lt,steps⟩ := prefixBound n mn le_rfl
  have v : (u n:ℝ) ≤ u t+(C:ℝ) := by exact_mod_cast bound t mt n tn le_rfl steps
  linarith [top n le_rfl]

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem merger {J L a : ℕ} (bd : J ≤ 624) (sm : Summable (mass u J))
    (S : Finset ℕ) (good : ∀ p ∈ S, Merger263.Good p L) (gt : ∀ p ∈ S, J < p) (ap : 0 < a) :
    ∀ᶠ m in atTop, ∀ n ≥ m, (6/5:ℝ)*u m < u n →
      ∃ j ≥ m+L+1, j < n ∧ (∏ p ∈ S, p)^a ∣ u j ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ L → (∏ p ∈ S, p)^a ∣ b (j-k)-1 := by
  obtain ⟨C,hC⟩ := Cycles263.constantRuns h bd (L+1+(∏ p ∈ S, p)^a)
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp sm (1/(40*((C:ℝ)+1))) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_subset_range s
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hC.and (h.escape.eventually (eventually_gt_atTop (20*C))))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M] with m nm mm
  intro n mn gain
  by_contra fail
  apply gain.not_ge
  apply account (J := J) mn (hM m mm).2
    (fun i mi => lt_of_le_of_lt (Nat.zero_le _) (hM i (mm.trans mi)).2)
  · have t := hs (Ico m n) (disjoint_left.mpr (by
      intro i hi mem
      have := mem_range.mp (hN mem)
      have := (mem_Ico.mp hi).1
      omega))
    rw [Real.norm_eq_abs] at t
    exact (abs_lt.mp t).2.le
  intro x mx y xy yn cap
  by_contra! jump
  obtain ⟨j,jx,jy,dv,inps⟩ := align h S good gt ap ((hM x (mm.trans mx)).1 y xy jump.le cap)
  exact fail ⟨j,by omega,by omega,dv,inps⟩

theorem rough {J p : ℕ} (bd : J ≤ 624) (sm : Summable (mass u J))
    (pr : p.Prime) (gt : J < p) :
    ∀ᶠ m in atTop, Low (height u U) m → ¬ p ∣ v m := by
  have good : ∀ q ∈ ({p} : Finset ℕ), Merger263.Good q 0 := by
    intro q hq
    rw [mem_singleton.mp hq]
    exact ⟨pr,pr.one_lt,by intros; omega⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.limit.eventually (gt_mem_nhds
    (show (1:ℝ) < 11/10 by norm_num)))
  filter_upwards [merger h bd sm {p} good (by simpa) (by decide : 0 < 1),
    eventually_ge_atTop N] with m hit nm
  intro low dv
  obtain ⟨n,mn,l,_,clean,_⟩ := FirstGain263.crossing h low
    (by norm_num : (1:ℝ) < 6/5) (by norm_num : (1:ℝ) ≤ 11/10) (by norm_num)
    (fun j hj => (hN j (nm.trans hj)).le)
  obtain ⟨j,jm,jn,endpt,_⟩ := hit n mn.le l
  have gone : p ∣ u j := by simpa using endpt
  have active := Adaptive263.retain h (show m ≤ j by omega)
    (fun i hi => (clean i (Ico_subset_Ico_right jn.le hi)).1) dv
  exact pr.not_dvd_one ((h.data j).1 ▸ Nat.dvd_gcd gone active)

#print axioms account
#print axioms merger
#print axioms rough
end LocalBlocks263
