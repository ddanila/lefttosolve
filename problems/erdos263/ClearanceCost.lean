import PrimeCollapse

/-! Local accounting without a summability assumption, and recovery under summability. -/
namespace ClearanceCost263
open Filter Finset Joint263 JumpMass263 Budget263 PrimeCollapse263

theorem packing {u : ℕ → ℕ} {J T : ℕ} {c : ℝ} (S : Finset ℕ) (e : ℕ → ℕ)
    (bound : ∀ m ∈ S, e m ≤ T)
    (disj : Set.PairwiseDisjoint (↑S : Set ℕ) (fun m => Ico m (e m)))
    (pay : ∀ m ∈ S, c ≤ ∑ i ∈ Ico m (e m), mass u J i) :
    S.card*c ≤ ∑ i ∈ range T, mass u J i := by
  calc
    _ = ∑ _m ∈ S, c := by simp
    _ ≤ ∑ m ∈ S, ∑ i ∈ Ico m (e m), mass u J i := sum_le_sum pay
    _ = ∑ i ∈ S.biUnion (fun m => Ico m (e m)), mass u J i := (sum_biUnion disj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
      intro i hi
      obtain ⟨m,hm,mem⟩ := mem_biUnion.mp hi
      exact mem_range.mpr ((mem_Ico.mp mem).2.trans_le (bound m hm))) (fun i _ _ => nonneg u J i)

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h
/-- A single starting threshold works for all primes, powers and endpoints.
The price is a lower bound on the intervening peak, with no deadline. -/
theorem peak (hb : ∀ i, 0 < b i) :
    ∀ᶠ m in atTop, Low u m → ∀ p k : ℕ, p.Prime → p^k ∣ v m →
      ∀ n ≥ m, ¬ p^k ∣ v n → ∃ i ∈ Ico m n, 4*(p^(k+1)*u m) < 5*u i := by
  filter_upwards [rateBound h] with m rate minU p k pr dv n mn gone
  obtain ⟨i,hi,_,_,_,gi⟩ := firstLoss h hb pr mn dv gone
  have mi := (mem_Ico.mp hi).1
  have le := Nat.mul_le_mul (Nat.le_of_dvd (h.move i).1 gi) (minU (i+1) (by omega))
  exact ⟨i,hi,(Nat.mul_le_mul_left 4 le).trans_lt (rate i mi)⟩

/-- A constant block itself supplies a deadline, even for a moving prime.
No fixed cap or summability is assumed. -/
theorem adaptive (hb : ∀ i, 0 < b i) :
    ∀ᶠ m in atTop, Low u m → ∀ J R n : ℕ, Overlap263.Constant u g J R m n →
      ∀ p k : ℕ, p.Prime → J < p → p < R → 0 < k → p^k ∣ v m →
        ∃ i ∈ Ico m n, 4*(p^(k+1)*u m) < 5*u i := by
  filter_upwards [peak h hb] with m price minU J R n block p k pr gt lt kp active
  have good : ∀ q ∈ ({p} : Finset ℕ), Merger263.Good q 0 := by
    intro q hq; rw [mem_singleton.mp hq]; exact ⟨pr,pr.one_lt,by intros; omega⟩
  have short : Overlap263.Constant u g J (0+1+(∏ q ∈ ({p} : Finset ℕ), q)^1) m n := by
    simp only [prod_singleton,pow_one]
    obtain ⟨s,ms,sn,d,dp,dj,run⟩ := block
    exact ⟨s,ms,by omega,d,dp,dj,fun j hj => run j (by omega)⟩
  obtain ⟨j,jm,jn,endpt,_⟩ := align h {p} good (by simpa) (by decide : 0 < 1) short
  have x : p ∣ u j := by simpa using endpt
  obtain ⟨i,hi,l⟩ := price minU p k pr active j (by omega) (fun d =>
    pr.not_dvd_one ((h.data j).1 ▸ Nat.dvd_gcd x ((dvd_pow_self p kp.ne').trans d)))
  exact ⟨i,Ico_subset_Ico_right jn.le hi,l⟩

#print axioms peak
#print axioms adaptive

theorem window (hb : ∀ i, 0 < b i) {J p : ℕ} (bd : J ≤ 624)
    (pr : p.Prime) (gt : J < p) :
    ∃ C : ℕ, ∀ᶠ m in atTop, ∀ k : ℕ, 0 < k → p^k ∣ v m → ∀ n ≥ m, 6*u m < 5*u n →
      (∃ i ∈ Ico m n, ¬ p^k ∣ v (i+1) ∧ p^k ∣ b i ∧ p^(k+1) ∣ g i ∧
        2*(p^(k+1)*u (i+1)) < 3*u m) ∨
      1/(40*((C:ℝ)+1)) < ∑ i ∈ Ico m n, mass u J i := by
  let S : Finset ℕ := {p}
  have good : ∀ q ∈ S, Merger263.Good q 0 := by
    intro q hq; rw [mem_singleton.mp hq]; exact ⟨pr,pr.one_lt,by intros; omega⟩
  obtain ⟨C,hC⟩ := Cycles263.constantRuns h bd (0+1+(∏ q ∈ S, q)^1)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hC.and (h.escape.eventually (eventually_gt_atTop (20*C))))
  refine ⟨C,?_⟩
  filter_upwards [eventually_ge_atTop M,rateBound h] with m mm rate
  intro k kp active n mn gain
  by_cases small : (∑ i ∈ Ico m n, mass u J i) ≤ 1/(40*((C:ℝ)+1))
  · left
    have top (r : ℕ) (mr : m ≤ r) (rn : r ≤ n)
        (keep : ∀ j ∈ Ico m r, p^k ∣ v j) : 5*u r ≤ 6*u m := by
      have t : (u r:ℝ) ≤ (6/5)*u m := by
        apply LocalBlocks263.account (J := J) mr (hM m mm).2
          (fun i mi => lt_of_le_of_lt (Nat.zero_le _) (hM i (mm.trans mi)).2)
        · exact (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right rn)
            (fun i _ _ => nonneg u J i)).trans small
        intro x mx y xy yr cap
        by_contra! jump
        obtain ⟨j,jx,jy,dv,_⟩ := align h S good (by simpa [S]) (by decide : 0 < 1)
          ((hM x (mm.trans mx)).1 y xy jump.le cap)
        have d : p ∣ u j := by simpa [S] using dv
        exact pr.not_dvd_one ((h.data j).1 ▸ Nat.dvd_gcd d
          ((dvd_pow_self p kp.ne').trans (keep j (mem_Ico.mpr (by omega)))))
      exact_mod_cast (show 5*(u r:ℝ) ≤ 6*u m by linarith)
    have ex : ∃ r ∈ Ico m n, ¬ p^k ∣ v r := by
      by_contra! fail
      exact gain.not_ge (top n mn le_rfl fail)
    obtain ⟨r,hr,lost⟩ := ex
    obtain ⟨mr,rn⟩ := mem_Ico.mp hr
    obtain ⟨i,hi,keep,gone,bi,gi⟩ := firstLoss h hb pr mr active lost
    obtain ⟨mi,ir⟩ := mem_Ico.mp hi
    have bound := top i mi (by omega) (fun j hj => keep j (Ico_subset_Icc_self hj))
    have := rate i mi
    have := Nat.mul_le_mul_right (u (i+1)) (Nat.le_of_dvd (h.move i).1 gi)
    exact ⟨i,mem_Ico.mpr (by omega),gone,bi,gi,by omega⟩
  exact Or.inr (lt_of_not_ge small)

theorem recovery {J : ℕ} (sm : Summable (mass u J)) :
    ∀ᶠ i in atTop, 4 ≤ g i → ∀ n ≥ i+1, u i ≤ u n → 3*u i < 16*J*(n-(i+1)) := by
  filter_upwards [rateBound h,(tendsto_add_atTop_nat 1).eventually
    (Clearance263.variation h.escape sm)] with i rate var
  intro gi n inn back
  have size (r : ℕ) (ir : i+1 ≤ r) :
      u r ≤ u (i+1) + ∑ j ∈ Ico (i+1) r, (u (j+1)-u j) := by
    induction r,ir using Nat.le_induction with
    | base => simp
    | succ r ir ih => rw [sum_Ico_succ_top ir]; omega
  have v := var n inn
  have := size n inn
  have := rate i le_rfl
  have := Nat.mul_le_mul_right (u (i+1)) gi
  rw [mul_assoc 16]
  rw [mul_assoc 2] at v
  omega

#print axioms packing
#print axioms window
#print axioms recovery
end ClearanceCost263
