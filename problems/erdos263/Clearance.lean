import Cycles

/-! A summable tail of large relative jumps still gives a linear
bound for positive variation, with an additive cost at the starting height. -/
namespace Clearance263
open Filter Finset Joint263 JumpMass263 Budget263

theorem variation {u : ℕ → ℕ} {J : ℕ} (grow : Tendsto u atTop atTop)
    (sm : Summable (mass u J)) : ∀ᶠ m in atTop, ∀ n ≥ m,
      (∑ i ∈ Ico m n, (u (i+1)-u i)) ≤ u m + 2*J*(n-m) := by
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp sm (1/2) (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_subset_range s
  obtain ⟨M,hM⟩ := eventually_atTop.1 (grow.eventually (eventually_gt_atTop 0))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M] with m nm mm
  intro n mn
  let V (k : ℕ) := ∑ i ∈ Ico m k, (u (i+1)-u i)
  have size (i : ℕ) (mi : m ≤ i) : u i ≤ u m + V i := by
    induction i,mi using Nat.le_induction with
    | base => omega
    | succ i mi ih =>
      have e : V (i+1) = V i + (u (i+1)-u i) := sum_Ico_succ_top mi _
      omega
  have low : (∑ i ∈ Ico m n, mass u J i) ≤ 1/2 := by
    have t := hs (Ico m n) (disjoint_left.mpr (by
      intro i hi mem
      have := mem_range.mp (hN mem)
      have := (mem_Ico.mp hi).1
      omega))
    rw [Real.norm_eq_abs] at t
    exact (abs_lt.mp t).2.le
  let H := ((u m:ℝ)+V n)
  have step (i : ℕ) (hi : i ∈ Ico m n) :
      ((u (i+1)-u i:ℕ):ℝ) ≤ J + H*mass u J i := by
    obtain ⟨mi,il⟩ := mem_Ico.mp hi
    have pos : (0:ℝ) < u i := by exact_mod_cast hM i (mm.trans mi)
    have top : (u i:ℝ) ≤ H := by
      have e : V i ≤ V n := sum_le_sum_of_subset_of_nonneg
        (Ico_subset_Ico_right il.le) (by intros; omega)
      unfold H
      exact_mod_cast (show u i ≤ u m+V n by have := size i mi; omega)
    rw [mass]
    split
    · rename_i jump
      rw [Nat.cast_sub (by omega)]
      have non : (0:ℝ) ≤ (u (i+1):ℝ)-u i :=
        sub_nonneg.mpr (by exact_mod_cast (show u i ≤ u (i+1) by omega))
      apply le_add_of_nonneg_of_le (Nat.cast_nonneg _)
      calc
        _ = (u i:ℝ)*(((u (i+1):ℝ)-u i)/u i) := (mul_div_cancel₀ _ pos.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_right top (div_nonneg non pos.le)
    · rw [mul_zero,add_zero]
      exact_mod_cast (show u (i+1)-u i ≤ J by omega)
  have total := sum_le_sum step
  rw [← Nat.cast_sum,sum_add_distrib,← mul_sum,sum_const,Nat.card_Ico,nsmul_eq_mul] at total
  have half := mul_le_mul_of_nonneg_left low (show 0 ≤ H by unfold H; positivity)
  change (V n:ℝ) ≤ _ at total
  have result : (V n:ℝ) ≤ u m + 2*(J:ℝ)*((n-m:ℕ):ℝ) := by
    unfold H at total half
    linarith
  exact_mod_cast result

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem recurring {J : ℕ} (bound : J ≤ 624) (sm : Summable (mass u J))
    (S : Finset ℕ) (pr : ∀ p ∈ S, Nat.Prime p) (gt : ∀ p ∈ S, J < p)
    (N : ℕ) : ∃ n ≥ N, ∀ p ∈ S, ¬ p ∣ v n := by
  have good : ∀ p ∈ S, Merger263.Good p 0 :=
    fun p hp => ⟨pr p hp,(pr p hp).one_lt,by intros; omega⟩
  obtain ⟨n,hn,dv,_⟩ := ((Cycles263.alternative h bound S good gt
    (by decide : 0 < 1)).resolve_right (fun no => no sm)) N
  rw [pow_one] at dv
  exact ⟨n,by omega,fun q hq div => (pr q hq).not_dvd_one ((h.data n).1 ▸
    Nat.dvd_gcd ((dvd_prod_of_mem (fun i => i) hq).trans dv) div)⟩

theorem elapsed (hb : ∀ i, 0 < b i) {J : ℕ} (sm : Summable (mass u J)) :
    ∀ᶠ m in atTop, Low u m → ∀ n ≥ m, ∀ S : Finset ℕ,
      (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, p ∣ v m) → (∀ p ∈ S, ¬ p ∣ v n) →
      u m*(∑ p ∈ S, p^2) ≤ 2*u m + 4*J*(n-m) := by
  filter_upwards [Repayment263.variation h hb,variation h.escape sm] with m test cost
  intro low n mn S pr active gone
  have v := test n mn (u m) (fun i hi => low _ (by have := (mem_Ico.mp hi).1; omega))
    S pr active gone
  have := cost n mn
  have := low n mn
  simp only [mul_assoc] at *
  omega

#print axioms variation
#print axioms recurring
#print axioms elapsed
end Clearance263
