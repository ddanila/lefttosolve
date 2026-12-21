import LocalBlocks

/-! Localized prime-power losses and their consequences at future minima. -/
namespace PrimeCollapse263
open Filter Finset Joint263 JumpMass263 Budget263 Topology

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem firstLoss (hb : ∀ i, 0 < b i) {p k m n : ℕ} (hp : p.Prime) (mn : m ≤ n)
    (active : p^k ∣ v m) (gone : ¬ p^k ∣ v n) :
    ∃ i ∈ Ico m n, (∀ j ∈ Icc m i, p^k ∣ v j) ∧ ¬ p^k ∣ v (i+1) ∧
      p^k ∣ b i ∧ p^(k+1) ∣ g i := by
  classical
  have ex : ∃ t ≥ m, ¬ p^k ∣ v t := ⟨n,mn,gone⟩
  let t := Nat.find ex
  have spec : m ≤ t ∧ ¬ p^k ∣ v t := Nat.find_spec ex
  have le : t ≤ n := Nat.find_min' ex ⟨mn,gone⟩
  have lt : m < t := by
    by_contra! e
    exact spec.2 ((show t=m by omega).symm ▸ active)
  have prev (r : ℕ) (mr : m ≤ r) (rt : r < t) : p^k ∣ v r := by
    by_contra fail
    exact (Nat.find_min ex rt) ⟨mr,fail⟩
  have last : ¬ p^k ∣ v (t-1+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ t)]; exact spec.2
  exact ⟨t-1,mem_Ico.mpr (by omega),fun r hr => prev r (mem_Icc.mp hr).1
    (by have := (mem_Icc.mp hr).2; omega),last,
    Persistence263.exit hp (hb _) (h.data _).2.1 (h.move _).1 (h.data _).2.1
      (h.data _).1 (h.move _).2.1 (h.move _).2.2 (prev (t-1) (by omega) (by omega)) last⟩
lemma rateBound : ∀ᶠ m in atTop, ∀ i ≥ m, 4*(g i*u (i+1)) < 5*u i := by
  obtain ⟨N,hn⟩ := eventually_atTop.1
    (h.limit.eventually (gt_mem_nhds (show (1:ℝ) < 5/4 by norm_num)))
  filter_upwards [eventually_ge_atTop N] with m nm i mi
  have pos : 0 < (u i:ℝ) := by
    exact_mod_cast (Nat.pos_of_mul_pos_right (show 0 < u i*U i from h.flow.hp i))
  have lt := mul_lt_mul_of_pos_right (hn i (nm.trans mi)) pos
  exact_mod_cast (show (4:ℝ)*(g i*(u (i+1):ℝ)) < 5*u i by rw [h.ru]; linarith)

theorem collapse (hb : ∀ i, 0 < b i) {J p : ℕ} (bd : J ≤ 624) (sm : Summable (mass u J))
    (pr : p.Prime) (gt : J < p) :
    ∀ᶠ m in atTop, ∀ k : ℕ, 0 < k → p^k ∣ v m →
      ∃ i ≥ m, (∀ j ∈ Icc m i, p^k ∣ v j) ∧ ¬ p^k ∣ v (i+1) ∧
        p^k ∣ b i ∧ p^(k+1) ∣ g i ∧ 2*(p^(k+1)*u (i+1)) < 3*u m := by
  have good : ∀ q ∈ ({p} : Finset ℕ), Merger263.Good q 0 := by
    intro q hq; rw [mem_singleton.mp hq]; exact ⟨pr,pr.one_lt,by intros; omega⟩
  filter_upwards [LocalBlocks263.merger h bd sm {p} good (by simpa) (by decide : 0 < 1),
    rateBound h] with m hit rate
  intro k kp active
  obtain ⟨n,mn,clear⟩ := Clearance263.recurring h bd sm {p} (by simpa) (by simpa) m
  have dv := dvd_pow_self p kp.ne'
  obtain ⟨i,hi,keep,gone,bi,gi⟩ := firstLoss h hb pr mn active
    (fun d => clear p (by simp) (dv.trans d))
  have mi := (mem_Ico.mp hi).1
  have top : 5*u i ≤ 6*u m := by
    by_contra! fail
    have l : (6:ℝ)*u m < 5*u i := by exact_mod_cast fail
    obtain ⟨j,jm,ji,endpt,_⟩ := hit i mi (by linarith)
    have x : p ∣ u j := by simpa using endpt
    exact pr.not_dvd_one ((h.data j).1 ▸ Nat.dvd_gcd x
      (dv.trans (keep j (mem_Icc.mpr (by omega)))))
  have := rate i mi
  have := Nat.mul_le_mul_right (u (i+1)) (Nat.le_of_dvd (h.move i).1 gi)
  exact ⟨i,mi,keep,gone,bi,gi,by omega⟩

theorem low (hb : ∀ i, 0 < b i) {J p : ℕ} (bd : J ≤ 624) (sm : Summable (mass u J))
    (pr : p.Prime) (gt : J < p) :
    ∀ᶠ m in atTop, Low u m → ¬ p ∣ v m ∧ ¬ p ∣ b m := by
  obtain ⟨N,hn⟩ := eventually_atTop.1 (collapse h hb bd sm pr gt)
  filter_upwards [eventually_ge_atTop N,rateBound h] with m nm rate
  intro minU
  have forbid (r : ℕ) (mr : m ≤ r) (dv : p ∣ v r) : 8*u m < 3*u r := by
    obtain ⟨i,ri,_,_,_,_,small⟩ := hn r (nm.trans mr) 1 (by decide) (by simpa)
    have t := Nat.mul_le_mul (Nat.pow_le_pow_left pr.two_le 2) (minU (i+1) (by omega))
    change 4*u m ≤ p^(1+1)*u (i+1) at t
    omega
  have no : ¬ p ∣ v m := fun d => by have := forbid m le_rfl d; omega
  refine ⟨no,?_⟩
  intro div
  obtain ⟨pos,num,den⟩ := h.move m
  have next : p ∣ v (m+1) := by
    have d : p ∣ g m*v (m+1) := den ▸ dvd_mul_of_dvd_left div _
    exact (pr.dvd_mul.mp d).resolve_left (fun e => no
      ((Nat.dvd_add_left (dvd_mul_of_dvd_left e (u (m+1)))).mp (num ▸ dvd_mul_of_dvd_left div _)))
  have := forbid (m+1) (by omega) next
  have := rate m le_rfl
  have := Nat.le_mul_of_pos_left (u (m+1)) pos
  omega

theorem finite (hb : ∀ i, 0 < b i) {J : ℕ} (bd : J ≤ 624) (sm : Summable (mass u J))
    (S : Finset ℕ) (good : ∀ p ∈ S, Nat.Prime p ∧ J < p) :
    ∀ᶠ m in atTop, Low u m → ∀ p ∈ S, ¬ p ∣ v m ∧ ¬ p ∣ b m := by
  have t : ∀ᶠ m in atTop, ∀ p ∈ S, Low u m → ¬ p ∣ v m ∧ ¬ p ∣ b m :=
    (eventually_all_finset S).mpr fun p hp => low h hb bd sm (good p hp).1 (good p hp).2
  filter_upwards [t] with m hm l p hp
  exact hm p hp l

theorem unbounded (hb : ∀ i, 0 < b i) (large : ∀ᶠ i in atTop, 1 < b i)
    {J : ℕ} (bd : J ≤ 624) (sm : Summable (mass u J)) (B N : ℕ) :
    ∃ i ≥ N, ∃ p > B, Nat.Prime p ∧ p ∣ b i ∧ p^2 ∣ g i := by
  let K := B+J+1
  obtain ⟨m,hm,mn,big⟩ := ((Support263.active h hb large 2).and
    ((eventually_ge_atTop N).and (eventually_gt_atTop (2*K)))).exists
  have ex : ∃ p ∈ (v m).primeFactors, K ≤ p := by
    by_contra! fail
    have := card_le_card (show (v m).primeFactors ⊆ range K from fun p hp =>
      mem_range.mpr (fail p hp))
    rw [card_range] at this
    omega
  obtain ⟨p,hp,kp⟩ := ex
  have pr := Nat.prime_of_mem_primeFactors hp
  obtain ⟨n,an,gone⟩ := Clearance263.recurring h bd sm {p} (by simpa) (by simp; omega) m
  obtain ⟨i,hi,x,y⟩ := Persistence263.interval h hb (k := 1) pr an
    (by simpa using Nat.dvd_of_mem_primeFactors hp) (by simpa using gone p (by simp))
  exact ⟨i,by have := (mem_Ico.mp hi).1; omega,p,by omega,pr,by simpa using x,y⟩

#print axioms firstLoss
#print axioms collapse
#print axioms low
#print axioms finite
#print axioms unbounded
end PrimeCollapse263
