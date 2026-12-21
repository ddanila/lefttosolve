import HeightGCD

/-! Detect old-prime switches using the numerator of the partial sum over its LCM. -/
namespace PrefixReturn263
open Filter Finset Joint263 Finance263 RecordSeries263 Density263 Retained263
  ReducedSeries263 Topology EntryBudget263 Frequency263

def numer (b : ℕ → ℕ) (n : ℕ) := ∑ j ∈ range n, lcmB b n / b j
def content (b : ℕ → ℕ) (n : ℕ) := Nat.gcd (numer b n) (lcmB b n)

variable {b u v g U p : ℕ → ℕ} {K N : ℕ}

theorem clearSum (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) (n : ℕ) :
    (numer b n:ℝ) = lcmB b n * ∑ j ∈ range n, (1:ℝ)/b j := by
  unfold numer
  rw [Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [← mul_div_assoc,mul_one,Nat.cast_div (show b j ∣ lcmB b n from dvd_lcm (f := b) hj) (by exact_mod_cast (hb j).ne' : (b j:ℝ) ≠ 0)]

variable (o : Orbit b u v g U) (hb : ∀ i, 0 < b i)
include o hb

theorem identity :
    ∃ q : ℕ, 0 < q ∧ ∀ i, U i + q*numer b i = lcmB b i * U 0 := by
  obtain ⟨q,qp,scale⟩ := o.scale
  refine ⟨q,qp,fun i => ?_⟩
  have sm : Summable (fun j => (1:ℝ)/b j) := by
    by_contra no
    have z := (o.data 0).2.2
    simp only [tail,zero_add,tsum_eq_zero_of_not_summable no,mul_zero,Nat.cast_eq_zero] at z
    have up := Nat.pos_of_mul_pos_right (show 0 < u 0*U 0 from o.flow.hp 0)
    omega
  have e : tail b i + ∑ j ∈ range i, (1:ℝ)/b j = tail b 0 := by
    unfold tail
    simp only [zero_add]
    rw [add_comm]
    simpa only [add_comm] using sm.sum_add_tsum_nat_add i
  have eq : (U i:ℝ) + q*(numer b i:ℝ) = (lcmB b i:ℝ)*U 0 := by
    rw [scale,scale,clearSum b hb,← e,show lcmB b 0 = 1 by simp [lcmB]]
    push_cast
    ring
  exact_mod_cast eq

theorem visible :
    ∃ q : ℕ, 0 < q ∧ ∀ i d, d ∣ lcmB b i → d.Coprime q →
      (d ∣ U i ↔ d ∣ numer b i) := by
  obtain ⟨q,qp,h⟩ := identity o hb
  refine ⟨q,qp,fun i d old cp => ?_⟩
  have a : d ∣ U i + q*numer b i := by rw [h]; exact dvd_mul_of_dvd_left old _
  exact ⟨fun x => cp.dvd_of_dvd_mul_left ((Nat.dvd_add_right x).mp a),
    fun y => (Nat.dvd_add_left (dvd_mul_of_dvd_right y _)).mp a⟩

theorem divides (i : ℕ) : content b i ∣ mult u U i := by
  obtain ⟨q,_,h⟩ := identity o hb
  obtain ⟨r,_,t⟩ := HeightGCD263.prefixFactor o
  have a : content b i ∣ lcmB b i := Nat.gcd_dvd_right _ _
  have c : content b i ∣ numer b i := Nat.gcd_dvd_left _ _
  rw [← (t i).2]
  refine Nat.dvd_gcd ?_ (dvd_mul_of_dvd_right a r)
  apply (Nat.dvd_add_left (dvd_mul_of_dvd_right c q)).mp
  rw [h]
  exact dvd_mul_of_dvd_left a _

omit o hb in
theorem synchronize (h : Group b p K N)
    {q : ℕ} (cp : ∀ j < K, (p j).Coprime q)
    (test : ∀ i d, d ∣ lcmB b i → d.Coprime q → (d ∣ U i ↔ d ∣ numer b i))
    {m : ℕ} (nm : N ≤ m) (n : ℕ) :
    total U p K m n = total (numer b) p K m n := by
  unfold total arrivals
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  have jk := mem_range.mp hj
  have ni := nm.trans (mem_Ico.mp hi).1
  unfold enter
  simp only [test i _ ((extend h ni).old j jk) (cp j jk),
    test (i+1) _ ((extend h (show N ≤ i+1 by omega)).old j jk) (cp j jk)]

omit o hb in
theorem irrational (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) (c : ℝ)
    (small : ∀ᶠ i in atTop, ∃ j > i, W b j ≤ W b i + c)
    (rare : ∀ K D : ℕ, 0 < K → ∃ p N, Group b p K N ∧
      ∀ j < K, D < p j ∧ ∀ᶠ i in atTop, p j ∣ numer b (i+1) → p j ∣ numer b i) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨u,v,g,U,h⟩ := Joint263.necessary b hb lim rat
  obtain ⟨K,kp,bd⟩ := Permanent263.transfer h hb lim rat c small
  obtain ⟨q,qp,test⟩ := visible h hb
  obtain ⟨p,N,grp,s⟩ := rare K q kp
  obtain ⟨l,lk,t⟩ := Permanent263.repeated h hb kp grp bd
  obtain ⟨a,ha⟩ := eventually_atTop.1 (s l lk).2
  obtain ⟨i,ai,pre,post,_⟩ := t (max a N)
  have cp := (grp.prime l lk).coprime_iff_not_dvd.mpr
    (fun d => (s l lk).1.not_ge (Nat.le_of_dvd qp d))
  apply pre
  apply (test i _ ((extend grp (show N ≤ i by omega)).old l lk) cp).mpr
  exact ha i (by omega) ((test (i+1) _ ((extend grp (show N ≤ i+1 by omega)).old l lk) cp).mp post)

theorem thin (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' i, (1:ℝ)/b i)) (D : ℕ) :
    ∀ᶠ i in atTop, (D:ℝ)*content b i < W b i := by
  obtain ⟨q,qp,e⟩ := Permanent263.close o hb lim rat
  filter_upwards [o.escape.eventually (eventually_ge_atTop (q*D+2)),
    Metric.tendsto_nhds.mp e 1 one_pos] with i big near
  rw [Real.dist_eq,sub_zero,abs_lt] at near
  have pos : 0 < mult u U i := Nat.pos_of_mul_pos_right
    (show 0 < mult u U i*u i by
      rw [← multiple o]
      exact Nat.pos_of_mul_pos_left (show 0 < u i*U i from o.flow.hp i))
  have a : q*D*content b i + 2 ≤ U i := by
    rw [multiple o i,mul_comm (mult u U i)]
    apply le_trans _ (Nat.mul_le_mul_right (mult u U i) big)
    rw [add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_of_dvd pos (divides o hb i)))
      (Nat.le_mul_of_pos_right _ pos)
  have r : (q:ℝ)*D*content b i + 2 ≤ U i := by exact_mod_cast a
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) q)
  linarith

omit o hb in
theorem obstruction (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) (D : ℕ)
    (often : ∃ᶠ i in atTop, W b i ≤ (D:ℝ)*content b i) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨u,v,g,U,h⟩ := Joint263.necessary b hb lim rat
  exact often (thin h hb lim rat D |>.mono fun _ x => x.not_ge)

#print axioms clearSum
#print axioms identity
#print axioms visible
#print axioms divides
#print axioms synchronize
#print axioms irrational
#print axioms thin
#print axioms obstruction
end PrefixReturn263
