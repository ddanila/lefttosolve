import Reentry

/-! If permanent rises are bounded, each group of K old primes has a
member repeatedly requiring a square cancellation. -/
namespace Permanent263
open Filter Finset Joint263 Density263 Finance263 RecordSeries263 Retained263 Budget263
  ReducedSeries263 Topology

variable {b u v g U p : ℕ → ℕ} {K N : ℕ} (o : Orbit b u v g U)
include o

theorem repeated (hb : ∀ i, 0 < b i) (kp : 0 < K) (h : Group b p K N)
    (bound : ∀ᶠ i in atTop, low U (i+1) ≤ low U i + K) :
    ∃ l < K, ∀ a : ℕ, ∃ t ≥ a, ¬ p l ∣ U t ∧ p l ∣ U (t+1) ∧
      p l ∣ shared b t ∧ p l^2 ∣ g t ∧ p l^3 ∣ cost g b t := by
  by_contra! no
  have stable (l : ℕ) (lk : l ∈ range K) :
      ∀ᶠ i in atTop, p l ∣ U i → p l ∣ U (i+1) := by
    have lt := mem_range.mp lk
    obtain ⟨a,ha⟩ := no l lt
    let m := max a N
    have back (i : ℕ) (mi : m ≤ i) (t : p l ∣ U (i+1)) : p l ∣ U i := by
      by_contra bad
      have old : p l ^ 1 ∣ lcmB b i := by
        rw [pow_one]
        exact (h.old l lt).trans (Finset.lcm_dvd fun x hx => dvd_lcm (f := b)
          (mem_range.mpr ((mem_range.mp hx).trans_le ((le_max_right _ _).trans mi))))
      obtain ⟨f,gp,c⟩ := Reentry263.entry o hb (h.prime l lt) (by decide : 0 < 1) old bad t
      exact ha i ((le_max_left _ _).trans mi) bad t (by simpa using f) gp c
    by_cases loss : ∃ j ≥ m, ¬ p l ∣ U j
    · obtain ⟨j,mj,d⟩ := loss
      filter_upwards [eventually_ge_atTop j] with i ji dv
      exfalso
      apply d
      clear d
      induction i,ji using Nat.le_induction with
      | base => exact dv
      | succ i ji ih => exact ih (back i (mj.trans ji) dv)
    push Not at loss
    filter_upwards [eventually_ge_atTop m] with i mi _
    exact loss _ (by omega)
  obtain ⟨a,ha⟩ := eventually_atTop.1
    ((eventually_ge_atTop N).and (bound.and ((eventually_all_finset (range K)).mpr stable)))
  obtain ⟨M,hm⟩ := eventually_atTop.1
    (o.escU.eventually (eventually_gt_atTop (U a + width p K)))
  obtain ⟨n,ln,last⟩ := Budget263.late U (max a M)
  obtain ⟨i,j,ai,ij,_,li,lj,_,_,cases⟩ := cross o kp h (ha a le_rfl).1
    (show a ≤ n by omega) last (hm n (by omega))
  rcases cases with big | ⟨_,l,lk,t,ht,_,d,e⟩
  · have z := (ha i ai).2.1
    rw [li,lj] at z
    omega
  exact e ((ha t (ai.trans (mem_Ico.mp ht).1)).2.2 l (mem_range.mpr lk) d)

theorem close (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' i, (1:ℝ)/b i)) :
    ∃ q : ℕ, 0 < q ∧ Tendsto (fun i => (U i:ℝ)-q*W b i) atTop (𝓝 0) := by
  obtain ⟨q,qp,s⟩ := o.scale
  obtain ⟨r,V,rp,_,z,t,_⟩ := RecordSeries263.nearLast b hb lim rat
  refine ⟨q,qp,?_⟩
  have r0 : (r:ℝ) ≠ 0 := by exact_mod_cast rp.ne'
  have e := z.const_mul ((q:ℝ)/r)
  rw [mul_zero] at e
  apply e.congr'
  filter_upwards with i
  simp only [s,t,tail]
  field_simp

theorem transfer (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' i, (1:ℝ)/b i)) (C : ℝ)
    (small : ∀ᶠ i in atTop, ∃ j > i, W b j ≤ W b i + C) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ i in atTop, low U (i+1) ≤ low U i + K := by
  obtain ⟨q,qp,e⟩ := close o hb lim rat
  obtain ⟨K,big⟩ := exists_nat_gt (max 0 (q*C+2))
  have pos : 0 < (K:ℝ) := lt_of_le_of_lt (le_max_left _ _) big
  obtain ⟨a,ha⟩ := eventually_atTop.1
    (small.and (Metric.tendsto_nhds.mp e 1 one_pos))
  refine ⟨K,by exact_mod_cast pos,?_⟩
  filter_upwards [eventually_ge_atTop a] with i ai
  obtain ⟨s,is,eq⟩ := attains U i
  obtain ⟨j,sj,d⟩ := (ha s (ai.trans is)).1
  have f (t : ℕ) (at' : a ≤ t) := (ha t at').2
  have x := f s (by omega)
  have y := f j (by omega)
  rw [Real.dist_eq,sub_zero,abs_lt] at x y
  have h : (U j:ℝ) ≤ U s + (K:ℝ) := by
    linarith [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α := ℝ) q),le_max_right (0:ℝ) (q*C+2)]
  rw [← eq]
  exact (below U (show i+1 ≤ j by omega)).trans (by exact_mod_cast h)

omit o in
theorem irrational (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) (C : ℝ)
    (small : ∀ᶠ i in atTop, ∃ j > i, W b j ≤ W b i + C)
    (rare : ∀ K : ℕ, 0 < K → ∃ p N, Group b p K N ∧
      ∀ l < K, ∀ᶠ i in atTop, ¬ p l ∣ b i) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨u,v,g,U,h⟩ := Joint263.necessary b hb lim rat
  obtain ⟨K,kp,bd⟩ := transfer h hb lim rat C small
  obtain ⟨p,N,grp,r⟩ := rare K kp
  obtain ⟨l,lk,t⟩ := repeated h hb kp grp bd
  obtain ⟨a,ha⟩ := eventually_atTop.1 (r l lk)
  obtain ⟨i,ai,_,_,f,_⟩ := t a
  exact ha i ai (f.trans (Nat.gcd_dvd_right _ _))

#print axioms repeated
#print axioms close
#print axioms transfer
#print axioms irrational
end Permanent263
