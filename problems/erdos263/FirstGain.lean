import Joint

/-! A lossless interval ending in a definite relative gain, without
specifying a convergence rate or estimating the length of the interval. -/
namespace FirstGain263
open Filter Topology Finset Budget263 Density263 Joint263

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem scale {m n : ℕ} (mn : m ≤ n)
    (clean : ∀ i ∈ Ico m n, g i = 1) :
    (u n:ℝ) = (∏ i ∈ Ico m n, rate b i)*u m := by
  induction n, mn using Nat.le_induction with
  | base => simp
  | succ n le ih =>
    have e := h.ru n
    rw [clean n (mem_Ico.mpr ⟨le,by omega⟩),Nat.cast_one,one_mul] at e
    rw [e,ih (fun i hi => clean i (mem_Ico.mpr
      ⟨(mem_Ico.mp hi).1,by have := (mem_Ico.mp hi).2; omega⟩)),prod_Ico_succ_top le]
    ring

theorem crossing {m : ℕ} (low : Low (height u U) m)
    {t R : ℝ} (one : 1 < t) (rp : 1 ≤ R) (small : (t*R)^2 < 2)
    (cap : ∀ j ≥ m, rate b j ≤ R) :
    ∃ n > m, t*u m < (u n:ℝ) ∧ (u n:ℝ) ≤ t*R*u m ∧
      (∀ j ∈ Ico m n, g j = 1 ∧ shared b j = 1) ∧
      ∀ j ∈ Icc m n, U j*u m = U m*u j := by
  classical
  let G (j : ℕ) := ∏ i ∈ Ico m j, rate b i
  have reached : ∃ n, m ≤ n ∧ t < G n := by
    obtain ⟨n,hn⟩ := eventually_atTop.1
      (h.escape.eventually (eventually_ge_atTop (2*height u U m+1)))
    let z := max n m
    have mz : m ≤ z := le_max_right _ _
    have big : 2*height u U m < height u U z :=
      (hn z (le_max_left _ _)).trans (Nat.le_of_dvd (h.flow.hp z) (dvd_mul_right _ _))
    have step := identity h.flow m z mz
    have costOne : (1:ℝ) ≤ ((∏ i ∈ Ico m z, cost g b i : ℕ):ℝ) := by
      exact_mod_cast (show 1 ≤ ∏ i ∈ Ico m z, cost g b i from prod_pos fun i _ => h.flow.cp i)
    have ge : (height u U z:ℝ) ≤ G z^2*height u U m := by
      unfold G
      rw [← step]
      exact le_mul_of_one_le_left (by positivity) costOne
    have gt : 2*(height u U m:ℝ) < height u U z := by exact_mod_cast big
    have large : 2 < G z ^ 2 := lt_of_mul_lt_mul_right (gt.trans_le ge) (by positivity)
    have gp : 0 < G z := prod_pos fun i _ => h.flow.rp i
    have boundT : t ≤ t*R := le_mul_of_one_le_right (by linarith) rp
    exact ⟨z,mz,by nlinarith⟩
  let n := Nat.find reached
  have reach : m ≤ n ∧ t < G n := Nat.find_spec reached
  have mn : m < n := by
    have : G m = 1 := by simp [G]
    exact lt_of_le_of_ne reach.1 (fun e => by rw [e] at this; linarith [reach.2])
  have upper : G n ≤ t*R := by
    have ne : n-1+1 = n := by omega
    have prev : G (n-1) ≤ t := le_of_not_gt fun t =>
      Nat.find_min reached (show n-1 < n by omega) ⟨by omega,t⟩
    have eq : G n = G (n-1)*rate b (n-1) := by
      unfold G
      rw [← prod_Ico_succ_top (show m ≤ n-1 by omega),ne]
    rw [eq]
    exact mul_le_mul prev (cap _ (by omega)) (h.flow.rp _).le (by linarith)
  have gp : 0 < G n := prod_pos fun i _ => h.flow.rp i
  have one : (∏ i ∈ Ico m n, cost g b i) = 1 := by
    have lim : G n^2 < 2 := (pow_le_pow_left₀ gp.le upper 2).trans_lt small
    have t : (∏ i ∈ Ico m n, cost g b i) < 2 := by
      exact_mod_cast (bound h.flow low mn.le).trans_lt lim
    have := prod_pos (s := Ico m n) (fun i _ => h.flow.cp i)
    omega
  have free (j : ℕ) (hj : j ∈ Ico m n) : g j = 1 ∧ shared b j = 1 := by
    have d := dvd_prod_of_mem (cost g b) hj
    rw [one] at d
    have e := Nat.eq_one_of_dvd_one d
    unfold cost at e
    have f := Nat.eq_one_of_dvd_one (show g j ∣ 1 by rw [← e]; exact dvd_mul_right _ _)
    rw [f,one_mul] at e
    exact ⟨f,e⟩
  have x : (u n:ℝ) = G n*u m := scale h mn.le (fun i hi => (free i hi).1)
  have up : (0:ℝ) < u m := by
    exact_mod_cast Nat.pos_of_mul_pos_right (show 0 < u m*U m from h.flow.hp m)
  refine ⟨n,mn,?_,?_,free,?_⟩
  · rw [x]; exact mul_lt_mul_of_pos_right reach.2 up
  · rw [x]; exact mul_le_mul_of_nonneg_right upper up.le
  intro j hj
  obtain ⟨mj,jn⟩ := mem_Icc.mp hj
  clear hj
  induction j, mj using Nat.le_induction with
  | base => rfl
  | succ j mj ih =>
    have fj := free j (mem_Ico.mpr ⟨mj,jn⟩)
    have e := h.flow.step j
    rw [cost,fj.1,fj.2,one_mul,Nat.cast_one,one_mul,height,height,Nat.cast_mul,Nat.cast_mul] at e
    have r := h.ru j
    rw [fj.1,Nat.cast_one,one_mul] at r
    have z : (U (j+1):ℝ) = rate b j * U j := by
      have jp : 0 < (u (j+1):ℝ) := by
        exact_mod_cast Nat.pos_of_mul_pos_right (show 0 < u (j+1)*U (j+1) from h.flow.hp _)
      apply mul_left_cancel₀ jp.ne'
      rw [e,r]
      ring
    have s : (U j:ℝ)*u m = U m*(u j:ℝ) := by exact_mod_cast ih (by omega)
    suffices (U (j+1):ℝ)*u m = U m*(u (j+1):ℝ) by exact_mod_cast this
    rw [z,r]
    linear_combination rate b j*s

theorem first {m : ℕ} (low : Low (height u U) m)
    (cap : ∀ j ≥ m, rate b j ≤ 11/10) :
    ∃ n > m, 5*u m < 4*u n ∧ 8*u n ≤ 11*u m ∧
      (∀ j ∈ Ico m n, g j = 1 ∧ shared b j = 1) ∧
      ∀ j ∈ Icc m n, U j*u m = U m*u j := by
  obtain ⟨n,mn,l,r,f,s⟩ := crossing h low (t := 5/4) (R := 11/10)
    (by norm_num) (by norm_num) (by norm_num) cap
  refine ⟨n,mn,?_,?_,f,s⟩
  · exact_mod_cast (show 5*(u m:ℝ) < 4*u n by linarith)
  · exact_mod_cast (show 8*(u n:ℝ) ≤ 11*u m by linarith)

#print axioms crossing
#print axioms scale
#print axioms first
end FirstGain263

namespace FirstGain263
open Filter Topology Finset Budget263 Density263 Joint263 Records263

/-- Bounded reduced jumps force an unbounded multiplier at every sufficiently
late product minimum, using the local record bound for the LCM observations. -/
theorem multiplier {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
    (K : ℕ) (upper : ∀ᶠ i in atTop, u (i+1) ≤ u i+K) (D : ℕ) :
    ∀ᶠ m in atTop, Low (height u U) m → D*u m < U m := by
  obtain ⟨M,P,recU⟩ := h.record (D*K)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (upper.and (h.limit.eventually (gt_mem_nhds (show (1:ℝ) < 11/10 by norm_num))))
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop N,
    h.escU.eventually (eventually_gt_atTop (4*(P+D*K)))] with m hm mn big
  intro low
  by_contra! small
  obtain ⟨n,l,gain,_,_,prop⟩ := first h low (fun i hi => (hN i (mn.trans hi)).2.le)
  have up : 0 < u m := Nat.pos_of_mul_pos_right (show 0 < u m*U m from h.flow.hp _)
  have zero : score (fun i => U (max m i)) (D*K) (U n) m n = 0 := by
    apply sum_eq_zero
    intro i hi
    obtain ⟨a,d⟩ := mem_Ico.mp hi
    have e : U (i+1) ≤ U i + D*K := by
      apply Nat.le_of_mul_le_mul_right _ up
      rw [add_mul,prop _ (mem_Icc.mpr ⟨by omega,d⟩),prop _ (mem_Icc.mpr ⟨a,d.le⟩)]
      have z := Nat.mul_le_mul_left (U m) (hN i (mn.trans a)).1
      rw [mul_add] at z
      exact z.trans (Nat.add_le_add_left ((Nat.mul_le_mul_right K small).trans_eq (by ring)) _)
    unfold credit
    simp only [max_eq_right a,max_eq_right (show m ≤ i+1 by omega)]
    omega
  have t := recU m hm n l.le
  rw [zero,mul_zero] at t
  have w : 5*U m < 4*U n := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (u m))
    rw [mul_assoc,mul_assoc 4,prop _ (mem_Icc.mpr ⟨l.le,le_rfl⟩)]
    nlinarith [Nat.mul_lt_mul_of_pos_left gain (show 0 < U m by omega)]
  omega

#print axioms multiplier
end FirstGain263
