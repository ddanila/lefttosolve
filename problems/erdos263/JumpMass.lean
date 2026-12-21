import Overlap

/-! No assumption that the numerator increments are eventually bounded. -/
namespace JumpMass263
open Filter Topology Finset Joint263 Overlap263

noncomputable def mass (u : ℕ → ℕ) (J i : ℕ) : ℝ :=
  if u i+J < u (i+1) then ((u (i+1):ℝ)-u i)/u i else 0

lemma nonneg (u : ℕ → ℕ) (J i : ℕ) : 0 ≤ mass u J i := by
  unfold mass
  split
  · exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (show u i ≤ u (i+1) by omega)))
      (Nat.cast_nonneg _)
  exact le_rfl

theorem diverge {u : ℕ → ℕ} {J C : ℕ} (grow : Tendsto u atTop atTop)
    (bound : ∀ᶠ m in atTop, ∀ n ≥ m, (∀ i, m ≤ i → i < n → u (i+1) ≤ u i+J) →
      u n ≤ u m+C) : ¬ Summable (mass u J) := by
  intro sm
  obtain ⟨m,hm⟩ := eventually_atTop.1 (bound.and (grow.eventually (eventually_gt_atTop 0)))
  have pos (i : ℕ) (hi : m ≤ i) : (0:ℝ) < u i := by exact_mod_cast (hm i hi).2
  let L (n : ℕ) := Real.log ((u n:ℝ)+C)
  let B (n : ℕ) := L m+((C:ℝ)+1)*∑ i ∈ range n, mass u J i
  have account (n : ℕ) (mn : m ≤ n) : ∃ t ≥ m, t ≤ n ∧ L t ≤ B n ∧
      ∀ i, t ≤ i → i < n → u (i+1) ≤ u i+J := by
    induction n,mn using Nat.le_induction with
    | base =>
      refine ⟨m,le_rfl,le_rfl,le_add_of_nonneg_right ?_,by intros; omega⟩
      exact mul_nonneg (by positivity) (sum_nonneg fun i _ => nonneg u J i)
    | succ n mn ih =>
      obtain ⟨t,mt,tn,lt,steps⟩ := ih
      have add : B (n+1) = B n+((C:ℝ)+1)*mass u J n := by
        unfold B; rw [sum_range_succ,mul_add,add_assoc]
      rw [add]
      by_cases jump : u n+J < u (n+1)
      · refine ⟨n+1,by omega,le_rfl,?_,by intros; omega⟩
        have pi := pos n mn
        have pn := pos (n+1) (by omega)
        have top : (u n:ℝ) ≤ u t+(C:ℝ) := by exact_mod_cast (hm t mt).1 n tn steps
        have before := (Real.log_le_log pi top).trans lt
        have z := Real.log_le_sub_one_of_pos (div_pos
          (add_pos_of_pos_of_nonneg pn (Nat.cast_nonneg (α := ℝ) C)) pi)
        rw [Real.log_div (by positivity) pi.ne'] at z
        rw [mass,if_pos jump,← mul_div_assoc]
        have one : (u n:ℝ)+1 ≤ u (n+1) := by exact_mod_cast (show u n+1 ≤ u (n+1) by omega)
        have s : ((u (n+1):ℝ)+C)/u n-1 ≤ (C+1:ℝ)*(u (n+1)- (u n:ℝ))/u n := by
          rw [sub_le_iff_le_add,div_le_iff₀ pi,add_mul,div_mul_cancel₀ _ pi.ne']
          nlinarith [Nat.cast_nonneg (α := ℝ) C]
        unfold L
        linarith
      refine ⟨t,mt,by omega,le_add_of_le_of_nonneg lt
        (mul_nonneg (by positivity) (nonneg u J n)),?_⟩
      intro i ti lim
      rcases (show i ≤ n by omega).eq_or_lt with rfl | lo
      · omega
      exact steps i ti lo
  have g : Tendsto (fun n => (u n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  obtain ⟨n,mn,large⟩ := ((eventually_ge_atTop m).and
    ((Real.tendsto_log_atTop.comp g).eventually
      (eventually_gt_atTop (L m+((C:ℝ)+1)*∑' i, mass u J i)))).exists
  obtain ⟨t,mt,tn,lt,steps⟩ := account n mn
  have top : (u n:ℝ) ≤ u t+(C:ℝ) := by exact_mod_cast (hm t mt).1 n tn steps
  exact large.not_ge (((Real.log_le_log (pos n mn) top).trans lt).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (sm.sum_le_tsum (range n) (fun i _ => nonneg u J i)) (by positivity)) _))

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem align {J L a m n : ℕ} (S : Finset ℕ) (good : ∀ p ∈ S, Merger263.Good p L)
    (gt : ∀ p ∈ S, J < p) (ap : 0 < a)
    (block : Constant u g J (L+1+(∏ p ∈ S, p)^a) m n) :
    ∃ j ≥ m+L+1, j < n ∧ (∏ p ∈ S, p)^a ∣ u j ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ L → (∏ p ∈ S, p)^a ∣ b (j-k)-1 := by
  let Q := (∏ p ∈ S, p)^a
  have pos : 0 < Q := pow_pos (prod_pos fun p hp => (good p hp).1.pos) _
  obtain ⟨s,ms,lim,d,dp,dj,run⟩ := block
  have unit : ∀ p ∈ S, ¬ p ∣ d := fun p hp dv =>
    (gt p hp).not_ge ((Nat.le_of_dvd dp dv).trans dj)
  have cop : d.Coprime Q := Nat.Coprime.pow_right _ (Nat.coprime_prod_right_iff.mpr
    fun p hp => ((good p hp).1.coprime_iff_not_dvd.mpr (unit p hp)).symm)
  let t := s+(L+1)
  obtain ⟨z,left,right⟩ := Nat.chineseRemainder cop 0 (Q-u t%Q)
  obtain ⟨r,hr⟩ := Nat.modEq_zero_iff_dvd.mp left
  let j := t+r%Q
  have small : r%Q < Q := Nat.mod_lt _ pos
  have endpoint : Q ∣ u j := by
    have chain (k : ℕ) (hk : k ≤ Q) : u (t+k) = u t+d*k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← Nat.add_assoc,show t+k = s+(L+1+k) by unfold t; omega,
          (run (L+1+k) (by change L+1+k ≤ L+1+Q; omega)).2,
          ← Nat.add_assoc,ih (by omega),Nat.mul_succ,add_assoc]
    have eq := right.add (show u t ≡ u t%Q [MOD Q] by simp [Nat.ModEq])
    rw [hr,Nat.sub_add_cancel (Nat.mod_lt _ pos).le] at eq
    rw [show j=t+r%Q by rfl,chain _ small.le,add_comm]
    have red : r%Q ≡ r [MOD Q] := by simp [Nat.ModEq]
    exact Nat.modEq_zero_iff_dvd.mp (((red.mul_left d).add_right (u t)).trans
      (eq.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))))
  change s+(L+1+Q)+1 ≤ n at lim
  refine ⟨j,by omega,by omega,endpoint,Merger263.joint h S good unit ap (by omega) endpoint ?_⟩
  intro i lo hi
  have e := run (i-s) (by change i-s ≤ L+1+Q; omega)
  rwa [Nat.add_sub_of_le (by omega : s ≤ i)] at e

theorem alternative {J L a : ℕ} (S : Finset ℕ) (good : ∀ p ∈ S, Merger263.Good p L)
    (gt : ∀ p ∈ S, J < p) (ap : 0 < a) :
    (∃ w, ∀ n, Live J (L+1+(∏ p ∈ S, p)^a) w n) ∨
    (∀ T : ℕ, ∃ j ≥ T+L+1, (∏ p ∈ S, p)^a ∣ u j ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ L → (∏ p ∈ S, p)^a ∣ b (j-k)-1) ∨
    ¬ Summable (mass u J) := by
  by_cases alive : ∃ w, ∀ n, Live J (L+1+(∏ p ∈ S, p)^a) w n
  · exact Or.inl alive
  right
  obtain ⟨_,ban⟩ := finiteExclusion (J := J) (R := L+1+(∏ p ∈ S, p)^a)
    (fun w live => alive ⟨w,live⟩)
  obtain ⟨C,hC⟩ := constantRuns h ban
  by_cases sm : Summable (mass u J)
  · left
    intro T
    by_contra fail
    apply diverge (J := J) (C := C) h.escape _ sm
    filter_upwards [hC,eventually_ge_atTop T] with m hm tm
    intro n mn cap
    by_contra! gain
    obtain ⟨j,jm,_,dv,inputs⟩ := align h S good gt ap (hm n mn gain.le cap)
    exact fail ⟨j,by omega,dv,inputs⟩
  exact Or.inr sm

#print axioms diverge
#print axioms align
#print axioms alternative
end JumpMass263
