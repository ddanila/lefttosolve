import SignedDivision

/-! A long interval without cancellation at a numerator low. On the
positive branch it is strictly increasing. -/
namespace CleanSpan263
open Filter Finset Joint263 Topology Budget263 SylvesterBridge263

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem clean (cap : ∀ᶠ i in atTop, u (i+1) ≤ u i+3) {t : ℝ} (tp : 0 < t) (lt : t < 1) :
    ∀ᶠ m in atTop, Low u m → ∀ i ≥ m, 3*((i-m:ℕ):ℝ) ≤ t*u m → g i = 1 := by
  have a : (1:ℝ) < 2/(1+t) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (cap.and (h.limit.eventually (gt_mem_nhds a)))
  filter_upwards [eventually_ge_atTop N] with m late low i mi len
  have le (j : ℕ) (mj : m ≤ j) : u j ≤ u m + 3*(j-m) := by
    induction j,mj using Nat.le_induction with
    | base => simp
    | succ j mj ih => have := (hN j (late.trans mj)).1; omega
  have bd : (u i:ℝ) ≤ (1+t)*u m := by
    have e : (u i:ℝ) ≤ u m+3*((i-m:ℕ):ℝ) := by exact_mod_cast le i mi
    linarith
  have p := (h.move i).1
  by_contra no
  have l : 2*(u m:ℝ) ≤ (g i:ℝ)*u (i+1) := by
    exact_mod_cast Nat.mul_le_mul (show 2 ≤ g i by omega) (low _ (by omega))
  rw [h.ru] at l
  have hi := (lt_div_iff₀ (by positivity : 0 < 1+t)).mp (hN i (late.trans mi)).2
  have mp : 0 < (u m:ℝ) := by exact_mod_cast pos h m
  exact (mul_lt_mul_of_pos_right hi mp).not_ge (by
    rw [mul_assoc]; exact l.trans (mul_le_mul_of_nonneg_left bd (h.flow.rp i).le))

theorem increasing (cap : ∀ᶠ i in atTop, u (i+1) ≤ u i+3)
    (above : ∀ᶠ i in atTop, 0 < delta b i) {t : ℝ} (tp : 0 < t) (lt : t < 1) :
    ∀ᶠ m in atTop, Low u m → ∀ i ≥ m, 3*((i-m:ℕ):ℝ) ≤ t*u m →
      g i = 1 ∧ u i < u (i+1) ∧ u (i+1) ≤ u i+3 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (cap.and above)
  filter_upwards [eventually_ge_atTop N,clean h cap tp lt] with m late span low i mi len
  have gi := span low i mi len
  obtain ⟨le,d⟩ := hN i (late.trans mi)
  have f := h.ru i
  rw [gi,Nat.cast_one,one_mul] at f
  have p : 0 < (u i:ℝ) := by exact_mod_cast pos h _
  have l := mul_lt_mul_of_pos_right (sub_pos.mp d : 1 < rate b i) p
  rw [one_mul,← f] at l
  exact ⟨gi,by exact_mod_cast l,le⟩

/-- Sharp arithmetic restriction on any positive constant progression
from an active prime, with no global cap required. -/
theorem shorter {p m d : ℕ} (pr : p.Prime) (active : p ∣ v m) (nd : ¬ p ∣ d)
    (run : ∀ j : ℕ, j+1 < p → g (m+j) = 1 ∧ u (m+j+1) = u (m+j)+d) :
    False := by
  have data (j : ℕ) (hj : j < p) : p ∣ v (m+j) ∧ u (m+j) = u m+j*d := by
    induction j with
    | zero => simpa using active
    | succ j ih =>
      obtain ⟨dv,e⟩ := ih (by omega)
      obtain ⟨gi,s⟩ := run j hj
      have den := (h.move (m+j)).2.2
      rw [gi,one_mul] at den
      rw [← Nat.add_assoc m j 1,← den,s,e,Nat.succ_mul,add_assoc]
      exact ⟨dvd_mul_of_dvd_right dv _,rfl⟩
  let : Fact p.Prime := ⟨pr⟩
  let x := -(u m : ZMod p)/(d : ZMod p)
  obtain ⟨dv,e⟩ := data x.val (ZMod.val_lt x)
  have nz : (d : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp nd
  have z : p ∣ u (m+x.val) := by
    rw [e,← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    unfold x
    rw [div_mul_cancel₀ _ nz,add_neg_cancel]
  exact pr.not_dvd_one ((h.data _).1 ▸ Nat.dvd_gcd z dv)

#print axioms clean
#print axioms increasing
#print axioms shorter
end CleanSpan263
