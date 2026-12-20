import FirstGain

/-! CRT barriers priced in the remaining gain of a single clean interval. -/
namespace Adaptive263
open Filter Topology Finset Budget263 Density263 Joint263
variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem retain {a n d : ℕ} (an : a ≤ n)
    (clean : ∀ i ∈ Ico a n, g i = 1) (dv : d ∣ v a) : d ∣ v n := by
  induction n, an using Nat.le_induction with
  | base => exact dv
  | succ i hi ih =>
    have e := (h.move i).2.2
    rw [clean i (mem_Ico.mpr ⟨hi,by omega⟩),one_mul] at e
    rw [← e]
    exact dvd_mul_of_dvd_right (ih (fun j hj => clean j (mem_Ico.mpr
      ⟨(mem_Ico.mp hj).1,by have := (mem_Ico.mp hj).2; omega⟩))) _

theorem acquired {a n d : ℕ} (an : a < n)
    (clean : ∀ i ∈ Ico a n, g i = 1) (dv : d ∣ b a) : d ∣ v n := by
  have e := (h.move a).2.2
  rw [clean a (mem_Ico.mpr ⟨le_rfl,an⟩),one_mul] at e
  apply retain h (a := a+1) an (fun i hi => clean i
    (mem_Ico.mpr ⟨by have := (mem_Ico.mp hi).1; omega,(mem_Ico.mp hi).2⟩))
  rw [← e]
  exact dvd_mul_of_dvd_left dv _

theorem jump {a n K : ℕ} (an : a ≤ n)
    (clean : ∀ i ∈ Ico a n, g i = 1) (d : ℕ → ℕ)
    (big : ∀ i < K, 1 < d i) (dv : ∀ i < K, d i ∣ v a)
    (cp : ∀ i < K, ∀ j < K, i ≠ j → (d i).Coprime (d j))
    (gain : u a + (∏ i ∈ range K, d i) ≤ u n) :
    ∃ i ∈ Ico a n, u i + K < u (i+1) := by
  by_contra! no
  obtain ⟨j,l,r,i,hi,du⟩ := Reduced263.hitBlock u d a n K an
    (fun i hi => lt_trans Nat.zero_lt_one (big i hi)) cp gain
    (fun t x y => no t (mem_Ico.mpr ⟨x,y⟩))
  have stay := retain h l (fun t ht => clean t (mem_Ico.mpr
    ⟨(mem_Ico.mp ht).1,lt_of_lt_of_le (mem_Ico.mp ht).2 r⟩)) (dv i hi)
  have e : d i ∣ 1 := (h.data j).1 ▸ Nat.dvd_gcd du stay
  exact (big i hi).ne (Nat.eq_one_of_dvd_one e).symm

/-- All eligible K and all intermediate starts use the same end index. -/
theorem barrier {m : ℕ} (low : Low (height u U) m)
    {t R : ℝ} (one : 1 < t) (rp : 1 ≤ R) (small : (t*R)^2 < 2)
    (cap : ∀ j ≥ m, rate b j ≤ R) :
    ∃ n > m, t*u m < (u n:ℝ) ∧ (u n:ℝ) ≤ t*R*u m ∧
      (∀ j ∈ Ico m n, g j = 1 ∧ shared b j = 1) ∧
      ∀ a ∈ Icc m n, ∀ K : ℕ, ∀ d : ℕ → ℕ,
        (∀ i < K, 1 < d i) → (∀ i < K, d i ∣ v a) →
        (∀ i < K, ∀ j < K, i ≠ j → (d i).Coprime (d j)) →
        u a + (∏ i ∈ range K, d i) ≤ u n →
        ∃ i ∈ Ico a n, u i + K < u (i+1) := by
  obtain ⟨n,mn,l,r,c,_⟩ := FirstGain263.crossing h low one rp small cap
  refine ⟨n,mn,l,r,c,?_⟩
  intro a ha K d
  obtain ⟨ma,an⟩ := mem_Icc.mp ha
  exact jump h an (fun i hi => (c i (mem_Ico.mpr
    ⟨ma.trans (mem_Ico.mp hi).1,(mem_Ico.mp hi).2⟩)).1) d

/-- A fixed upper jump bound forces rough denominators at late product minima. -/
theorem rough (K : ℕ) (upper : ∀ᶠ i in atTop, u (i+1) ≤ u i + K)
    {t R : ℝ} (one : 1 < t) (rp : 1 < R) (small : (t*R)^2 < 2) :
    ∀ᶠ m in atTop, Low (height u U) m → ∀ d : ℕ → ℕ,
      (∀ i < K, 1 < d i) → (∀ i < K, d i ∣ v m) →
      (∀ i < K, ∀ j < K, i ≠ j → (d i).Coprime (d j)) →
      (t-1)*u m < ((∏ i ∈ range K, d i : ℕ):ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (upper.and (h.limit.eventually (gt_mem_nhds rp)))
  filter_upwards [eventually_ge_atTop N] with m hm
  intro low d big dv cp
  obtain ⟨n,mn,l,_,_,test⟩ := barrier h low one rp.le small
    (fun i hi => (hN i (hm.trans hi)).2.le)
  by_contra! ge
  have gain : u m + (∏ i ∈ range K, d i) ≤ u n := by
    exact_mod_cast (show (u m:ℝ) + ((∏ i ∈ range K, d i : ℕ):ℝ) ≤ u n by linarith)
  obtain ⟨i,hi,j⟩ := test m (mem_Icc.mpr ⟨le_rfl,mn.le⟩) K d big dv cp gain
  exact j.not_ge (hN i (hm.trans (mem_Ico.mp hi).1)).1

#print axioms retain
#print axioms acquired
#print axioms jump
#print axioms barrier
#print axioms rough
end Adaptive263
