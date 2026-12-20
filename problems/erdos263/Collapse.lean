import NearDouble

/-! A bounded multiplier and bounded positive jumps force a future
relative collapse, even from a start that is not a minimum. -/
namespace Collapse263
open Filter Topology Finset Budget263 Joint263 Records263 Finance263
variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem positive (i : ℕ) : 0 < mult u U i := by
  have p := h.flow.hp i
  rw [height,multiple h i] at p
  exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left p)

theorem uniform (hb : ∀ i, 0 < b i) {K : ℕ}
    (cap : ∀ᶠ i in atTop, u (i+1) ≤ u i+K) (D : ℕ) :
    ∃ C : ℕ, ∀ᶠ m in atTop, mult u U m ≤ D → ∀ n ≥ m,
      (∀ i ∈ Ico m n, g i = 1) → u n ≤ u m+C := by
  classical
  obtain ⟨M,P,recU⟩ := h.record (D*K)
  obtain ⟨N,hN⟩ := eventually_atTop.1 cap
  let L := P+D*K+K
  have aux (d : ℕ) (hd : d ≤ D) (m : ℕ) (hm : M ≤ m) (mn : N ≤ m)
      (sm : mult u U m ≤ d) (n : ℕ) (le : m ≤ n)
      (clean : ∀ i ∈ Ico m n, g i = 1) : u n ≤ u m+d*L := by
    induction d generalizing m with
    | zero => have := positive h m; omega
    | succ d ih =>
      have flat (z : ℕ) (mz : m ≤ z) (same : ∀ i ∈ Icc m z, mult u U i = mult u U m) :
          u z ≤ u m+(P+D*K) := by
        have zero : score (fun i => U (max m i)) (D*K) (U z) m z = 0 := by
          apply sum_eq_zero
          intro i hi
          obtain ⟨a,t⟩ := mem_Ico.mp hi
          have e : U (i+1) ≤ U i+D*K := by
            rw [multiple h (i+1),multiple h i,same _ (mem_Icc.mpr ⟨by omega,t⟩),
              same _ (mem_Icc.mpr ⟨a,t.le⟩)]
            have l := Nat.mul_le_mul_left (mult u U m) (hN i (mn.trans a))
            rw [mul_add] at l
            exact l.trans (Nat.add_le_add_left (Nat.mul_le_mul_right K (sm.trans hd)) _)
          unfold credit
          simp only [max_eq_right a,max_eq_right (show m ≤ i+1 by omega)]
          omega
        have t := recU m hm z mz
        rw [zero,mul_zero,multiple h z,multiple h m,same z (mem_Icc.mpr ⟨mz,le_rfl⟩)] at t
        apply Nat.le_of_mul_le_mul_left _ (positive h m)
        rw [mul_add]
        have := Nat.le_mul_of_pos_left (P+D*K) (positive h m)
        omega
      rw [Nat.succ_mul]
      by_cases change : ∃ i, i ∈ Icc m n ∧ mult u U i ≠ mult u U m
      · let j := Nat.find change
        obtain ⟨mem,ne⟩ : j ∈ Icc m n ∧ mult u U j ≠ mult u U m := Nat.find_spec change
        obtain ⟨mj,jn⟩ := mem_Icc.mp mem
        have lt : m < j := mj.lt_of_ne (by intro eq; exact ne (congrArg _ eq.symm))
        have same (i : ℕ) (hi : i ∈ Icc m (j-1)) : mult u U i = mult u U m := by
          obtain ⟨a,t⟩ := mem_Icc.mp hi
          exact by_contra (fun bad => Nat.find_min change (show i < j by omega)
            ⟨mem_Icc.mpr ⟨a,by omega⟩,bad⟩)
        have eq := update h (j-1)
        rw [clean _ (mem_Ico.mpr ⟨by omega,by omega⟩),mul_one,
          same _ (mem_Icc.mpr ⟨by omega,le_rfl⟩),Nat.sub_add_cancel (by omega)] at eq
        have sp : 0 < Density263.shared b (j-1) := Nat.gcd_pos_of_pos_right _ (hb _)
        have small : mult u U j ≤ d := by
          have := Nat.le_mul_of_pos_right (mult u U j) sp
          omega
        have tail := ih (by omega) j (by omega) (by omega) small jn
          (fun i hi => clean i (mem_Ico.mpr ⟨mj.trans (mem_Ico.mp hi).1,(mem_Ico.mp hi).2⟩))
        have pre := flat (j-1) (by omega) same
        have jump := hN (j-1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at jump
        unfold L at *
        omega
      · push Not at change
        have := flat n le change
        unfold L
        omega
  exact ⟨D*L,eventually_atTop.2 ⟨max M N,fun m hm =>
    aux D le_rfl m (le_trans (le_max_left _ _) hm) (le_trans (le_max_right _ _) hm)⟩⟩

theorem drop (hb : ∀ i, 0 < b i) {K : ℕ}
    (cap : ∀ᶠ i in atTop, u (i+1) ≤ u i+K) (D : ℕ) :
    ∃ C : ℕ, ∀ᶠ m in atTop, mult u U m ≤ D →
      ∃ i ≥ m, 1 < g i ∧ u i ≤ u m+C ∧ 3*u (i+1) ≤ 2*(u m+C) := by
  classical
  obtain ⟨C,hC⟩ := uniform h hb cap D
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (h.limit.eventually (gt_mem_nhds (show (1:ℝ) < 4/3 by norm_num)))
  refine ⟨C,?_⟩
  filter_upwards [hC,eventually_ge_atTop N] with m bound hm
  intro sm
  have ex : ∃ i, m ≤ i ∧ g i ≠ 1 := by
    by_contra! no
    obtain ⟨n,l,r⟩ := ((eventually_ge_atTop m).and
      (h.escape.eventually (eventually_gt_atTop (u m+C)))).exists
    exact r.not_ge (bound sm n l (fun i hi => no i (mem_Ico.mp hi).1))
  let i := Nat.find ex
  have e : m ≤ i ∧ g i ≠ 1 := Nat.find_spec ex
  have small := bound sm i e.1 (fun j hj => by
    by_contra bad
    exact Nat.find_min ex (mem_Ico.mp hj).2 ⟨(mem_Ico.mp hj).1,bad⟩)
  have big : 2 ≤ g i := by have := (h.move i).1; omega
  refine ⟨i,e.1,big,small,le_trans ?_ (Nat.mul_le_mul_left 2 small)⟩
  have l : (2:ℝ) ≤ g i := by exact_mod_cast big
  have a : (3:ℝ)*u (i+1) ≤ 2*u i := by
    nlinarith [h.ru i, mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α := ℝ) (u (i+1))),
      mul_le_mul_of_nonneg_right (hN i (hm.trans e.1)).le (Nat.cast_nonneg (α := ℝ) (u i))]
  exact_mod_cast a

theorem diverge (hb : ∀ i, 0 < b i) {K : ℕ}
    (cap : ∀ᶠ i in atTop, u (i+1) ≤ u i+K) (D : ℕ) :
    ∀ᶠ m in atTop, Low u m → D < mult u U m := by
  obtain ⟨C,hC⟩ := drop h hb cap D
  filter_upwards [hC,h.escape.eventually (eventually_gt_atTop (2*C))] with m bad big
  intro low
  by_contra! sm
  obtain ⟨i,hi,_,_,d⟩ := bad sm
  have := low (i+1) (by omega)
  omega

#print axioms positive
#print axioms uniform
#print axioms drop
#print axioms diverge
end Collapse263
