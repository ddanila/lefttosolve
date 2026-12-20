import Joint

/-! Quantitative restrictions at product minima and reduced-numerator minima. -/
namespace BarriersJoint263
open Filter Topology Finset Budget263 Density263 Joint263 ReducedSeries263

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

/-- At the same minimum, retain one extra clean step for the outgoing jump. -/
theorem characters {m L : ℕ} (low : Low (height u U) m) {R : ℝ}
    (cap : ∀ i ∈ Ico m (m+(L+1)), rate b i ≤ R) (small : R^(2*(L+1)) < 2) :
    ∀ i ∈ Ico m (m+L), shared b i = 1 ∧ b i*u i = v i + u (i+1) ∧
      v (i+1) = b i*v i ∧ b i ^ 2 ∣ v (i+1)+b i*u (i+1) ∧
      (∀ a : ℕ, a ∣ u (i+1) →
        jacobiSym ((u (i+2):ℤ)-u (i+1)) a = jacobiSym ((u (i+1):ℤ)-u i) a) := by
  intro i hi
  obtain ⟨l,r⟩ := mem_Ico.mp hi
  have ok := Joint263.interval h low cap small
  obtain ⟨one,s⟩ := ok i (mem_Ico.mpr ⟨l,by omega⟩)
  have next := (ok (i+1) (mem_Ico.mpr ⟨by omega,by omega⟩)).1
  obtain ⟨_,e,f⟩ := h.move i
  have t := (h.move (i+1)).2.1
  rw [one,one_mul] at e f
  rw [next,one_mul] at t
  refine ⟨s,e,f.symm,⟨u i,by rw [← f, ← mul_add, ← e]; ring⟩,?_⟩
  intro a da
  have unit : (b i).Coprime a := ((h.data (i+1)).1.symm.of_dvd_left
    (show b i ∣ v (i+1) from ⟨v i,f.symm⟩)).of_dvd_right da
  have eq : b i^2*u i+u (i+2) = (b i+b (i+1))*u (i+1) := by
    linear_combination b i*e - t + f
  apply Jump263.jacobi (b i) (b (i+1)) (u i) (u (i+2)) (u (i+1)) a da
  · exact_mod_cast eq
  · simpa [Int.gcd] using (show Nat.gcd (b i) a = 1 from unit)

/-- A different minimum, for u alone. Bound the height BEFORE the large step,
so the estimate is uniform even if the first crossing is arbitrarily late. -/
theorem primeBound {m p : ℕ} (low : Low u m) (big : 2 ≤ u m)
    (pr : p.Prime) (dv : p ∣ v m) {ε : ℝ} (pos : 0 ≤ ε) (sm : ε < 1)
    (cap : ∀ j ≥ m, rate b j ≤ 1+ε) :
    2 ≤ ε*((u m:ℝ)+p-1) := by
  classical
  let S := u m + p
  have reached : ∃ n, m ≤ n ∧ S ≤ u n := by
    obtain ⟨n,hn⟩ := eventually_atTop.1 (h.escape.eventually (eventually_ge_atTop S))
    exact ⟨max m n,le_max_left _ _,hn _ (le_max_right _ _)⟩
  obtain ⟨mn,gain⟩ := Nat.find_spec reached
  obtain ⟨j,l,r,alt⟩ := Reduced263.window b u v g (fun _ => p) m _ 1 mn
    (fun i => (h.data i).1) (fun i => (h.move i).2.1) (fun i => (h.move i).2.2)
    (fun _ _ => pr) (fun _ _ => dv) (by intros; omega) (by simpa [S] using gain)
  have below : u j < S := lt_of_not_ge fun ge => Nat.find_min reached r ⟨l,ge⟩
  have e : (g j:ℝ)*u (j+1) ≤ (1+ε)*u j := by
    rw [h.ru]; exact mul_le_mul_of_nonneg_right (cap j l) (by positivity)
  have jp : 0 < (u j:ℝ) := by exact_mod_cast (show 0 < u j by have := low j l; omega)
  rcases alt with jump | ⟨i,_,_,_,_,loss⟩
  · have w : (u j:ℝ)+2 ≤ (g j:ℝ)*u (j+1) := by
      exact_mod_cast (show u j+2 ≤ g j*u (j+1) from
        le_trans jump (Nat.le_mul_of_pos_left _ (h.move j).1))
    have z : (u j:ℝ)+1 ≤ (u m:ℝ)+p := by exact_mod_cast below
    nlinarith
  · have w : 2*S ≤ p^2*u m := by
      unfold S
      have := pr.two_le
      nlinarith [Nat.mul_le_mul_right (u m) (show 2*p ≤ p^2 by nlinarith),
        show 2*u m + 2*p ≤ 2*p*u m by nlinarith]
    have z : 2*(u j:ℝ) ≤ (g j:ℝ)*u (j+1) := by
      exact_mod_cast (Nat.mul_le_mul_left 2 below.le).trans (w.trans
        (Nat.mul_le_mul (Nat.le_of_dvd (h.move j).1 loss) (low _ (by omega))))
    nlinarith

/-- Bounded compensated growth on a subsequence contradicts escape. -/
theorem excess (m : ℕ) :
    Tendsto (fun n => 2 * (∑ i ∈ Ico m n, Real.log (rate b i)) -
      ∑ i ∈ Ico m n, Real.log (cost g b i)) atTop atTop := by
  have grow : Tendsto (fun n => (height u U n:ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun i => Nat.le_of_dvd (h.flow.hp i) (dvd_mul_right _ _)) h.escape
  have hp : (0:ℝ) < height u U m := by exact_mod_cast h.flow.hp m
  apply (Real.tendsto_log_atTop.comp (grow.atTop_div_const hp)).congr'
  filter_upwards [eventually_ge_atTop m] with n hn
  exact Budget263.logs h.flow m n hn

#print axioms characters
#print axioms primeBound
#print axioms excess
end BarriersJoint263

namespace BarriersJoint263
open Filter Topology Joint263

/-- Bounded upward steps force arbitrarily severe relative drops.
The same indices land below any prescribed positive linear scale. -/
theorem drops {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
    (K M : ℕ) (upper : ∀ i ≥ M, u (i+1) ≤ u i + K) (D N : ℕ) :
    ∃ i ≥ N, ∃ p > D, p.Prime ∧ p ∣ v i ∧ ¬ p ∣ v (i+1) ∧ p^2 ∣ g i ∧
      D*u (i+1) < u i ∧ D*u (i+1) < i := by
  have linear (i : ℕ) (hi : M ≤ i) : u i ≤ u M + K*i := by
    induction i, hi using Nat.le_induction with
    | base => omega
    | succ i hi ih =>
      rw [Nat.mul_succ]
      have := upper i hi
      omega
  obtain ⟨a,ha⟩ := eventually_atTop.1
    (h.limit.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)))
  let B := K+D+2*(K+1)*D
  rcases h.alternative B (N+M+a+u M) with ⟨i,l,j⟩ | ⟨i,l,p,gt,pr,dv,nd,_,loss⟩
  · have := upper i (by omega)
    unfold B at j
    omega
  have large : 2*(K+1)*D ≤ g i := by
    have := Nat.le_of_dvd (h.move i).1 loss
    have sq : p ≤ p^2 := by nlinarith [pr.two_le]
    unfold B at gt
    omega
  have pos : 0 < (u i:ℝ) := by
    have := Nat.pos_of_mul_pos_right (show 0 < u i * U i from h.flow.hp i)
    exact_mod_cast this
  have lt : g i*u (i+1) < 2*u i := by
    exact_mod_cast (show (g i:ℝ)*u (i+1) < 2*u i by
      rw [h.ru]; exact mul_lt_mul_of_pos_right (ha i (by omega)) pos)
  have z := (Nat.mul_le_mul_right (u (i+1)) large).trans_lt lt
  have z' : (K+1)*(D*u (i+1)) < u i := by nlinarith
  have endpt : u i ≤ (K+1)*i := by
    rw [add_mul,one_mul]
    have := linear i (by omega)
    omega
  exact ⟨i,by omega,p,by unfold B at gt; omega,pr,dv,nd,loss,
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos K)).trans_lt z',
    lt_of_mul_lt_mul_left (z'.trans_le endpt) (Nat.zero_le _)⟩

#print axioms drops
end BarriersJoint263

namespace BarriersJoint263
open Finset Budget263 Density263 Joint263

/-- Losing a prime already used by an input costs its cube in the joint budget. -/
theorem cube {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
    {m L i j p : ℕ} (low : Low (height u U) m) {R : ℝ}
    (cap : ∀ t ∈ Ico m (m+L), rate b t ≤ R)
    (hi : i ∈ Ico m (m+L)) (hj : j < i) (hp : p.Prime)
    (old : p ∣ b j) (beforeLoss : p ∣ v i) (afterLoss : ¬ p ∣ v (i+1)) :
    p^3 ∣ cost g b i ∧ (p:ℝ)^3 ≤ R^(2*L) := by
  obtain ⟨pb,pg⟩ := Reduced263.loss hp (h.data i).1 (h.move i).2.1
    (h.move i).2.2 beforeLoss afterLoss
  have pf : p ∣ shared b i := Nat.dvd_gcd
    (old.trans (Finset.dvd_lcm (f := b) (Finset.mem_range.mpr hj))) pb
  have d : p^3 ∣ cost g b i := by
    rw [pow_succ]
    exact mul_dvd_mul pg pf
  refine ⟨d, le_trans ?_ (Budget263.power h.flow low cap)⟩
  have e : p^3 ≤ ∏ t ∈ Ico m (m+L), cost g b t := Nat.le_of_dvd
    (prod_pos (fun t _ => h.flow.cp t)) (d.trans (dvd_prod_of_mem _ hi))
  exact_mod_cast e

/-- The Jacobi sign excludes an exact reversal at every divisor with
negative character of -1 on which the incoming difference is a unit. -/
theorem noReverse {d e : ℤ} {a : ℕ} (same : jacobiSym e a = jacobiSym d a)
    (unit : d.gcd a = 1) (neg : jacobiSym (-1) a = -1) : e ≠ -d := by
  intro eq
  rw [eq,← neg_one_mul d,jacobiSym.mul_left,neg] at same
  rcases jacobiSym.eq_one_or_neg_one unit with z | z <;> omega

#print axioms cube
#print axioms noReverse
end BarriersJoint263
