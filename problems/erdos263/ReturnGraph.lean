import PrefixReturn

/-! Exact changes of the partial numerator, with no division by a nonunit. -/
namespace ReturnGraph263
open Filter Finset Joint263 RecordSeries263 Density263 Finance263 Retained263
  PrefixReturn263 Frequency263 EntryBudget263 ReducedSeries263 Topology

variable {b : ℕ → ℕ} (hb : ∀ i, 0 < b i)
include hb

theorem updateSum (i : ℕ) :
    numer b (i+1) = b i / shared b i * numer b i + lcmB b i / shared b i := by
  let f := shared b i
  have fp : 0 < f := Nat.gcd_pos_of_pos_right _ (hb i)
  have x : f*(b i/f) = b i := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have y : f*(lcmB b i/f) = lcmB b i := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have e : f*lcmB b (i+1) = lcmB b i*b i := by rw [advance]; exact Nat.gcd_mul_lcm _ _
  apply Nat.eq_of_mul_eq_mul_left fp
  rw [mul_add,← mul_assoc,x,y]
  have z : (f:ℝ)*lcmB b (i+1) = (lcmB b i:ℝ)*b i := by exact_mod_cast e
  have eq : (f:ℝ)*numer b (i+1) = (b i:ℝ)*numer b i + lcmB b i := by
    rw [clearSum b hb,clearSum b hb,sum_range_succ,← mul_assoc,z]
    have bp : (b i:ℝ) ≠ 0 := by exact_mod_cast (hb i).ne'
    field_simp
  exact_mod_cast eq

theorem transition (i p : ℕ) (pr : p.Prime) :
    let a := lcmB b i / shared b i
    let d := b i / shared b i
    (p ∣ a → (p ∣ numer b (i+1) ↔ p ∣ numer b i)) ∧
    (p ∣ d → ¬ p ∣ numer b (i+1)) ∧
    (¬ p ∣ a → p ∣ numer b i → ¬ p ∣ numer b (i+1)) := by
  intro a d
  have cp : a.Coprime d := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (hb i))
  have no (x : p ∣ a) (y : p ∣ d) := pr.not_dvd_one
    ((Nat.dvd_gcd x y).trans (by rw [show a.gcd d = 1 from cp]))
  rw [updateSum hb]
  refine ⟨fun h => ?_,fun h t => ?_,fun h r t => ?_⟩
  · rw [Nat.dvd_add_left h,pr.dvd_mul]
    exact or_iff_right (no h)
  · exact no ((Nat.dvd_add_right (dvd_mul_of_dvd_left h _)).mp t) h
  exact h ((Nat.dvd_add_right (dvd_mul_of_dvd_right r _)).mp t)

theorem toggle (i : ℕ) (a : lcmB b i / shared b i % 2 = 1)
    (d : b i / shared b i % 2 = 1) :
    numer b (i+1) % 2 ≠ numer b i % 2 := by
  rw [updateSum hb,Nat.add_mod,Nat.mul_mod,d,a,one_mul]
  omega

theorem counted (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' i, (1:ℝ)/b i)) (c : ℝ)
    (small : ∀ᶠ i in atTop, ∃ j > i, W b j ≤ W b i + c) :
    ∃ K q : ℕ, 0 < K ∧ ∀ p N, Group b p K N → (∀ j < K, q < p j) →
      ∀ t ≥ N, ∀ᶠ s : ℕ in atTop, ∃ m n, t ≤ m ∧ m < n ∧ W b n ≤ 2*(s:ℝ)+1 ∧
        s ≤ 4*C p K*total (numer b) p K m n := by
  obtain ⟨u,v,g,U,o⟩ := Joint263.necessary b hb lim rat
  obtain ⟨K,kp,bd⟩ := Permanent263.transfer o hb lim rat c small
  obtain ⟨q,qp,test⟩ := visible o hb
  refine ⟨K,q,kp,?_⟩
  intro p N h large t nt
  obtain ⟨r,rp,near⟩ := Permanent263.close o hb lim rat
  have cp (j : ℕ) (jk : j < K) := (h.prime j jk).coprime_iff_not_dvd.mpr
    (fun d => (large j jk).not_ge (Nat.le_of_dvd qp d))
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((eventually_ge_atTop t).and
    (bd.and (Metric.tendsto_nhds.mp near 1 one_pos)))
  filter_upwards [doubling o hb kp (extend h (nt.trans (ha a le_rfl).1))] with s hs
  obtain ⟨m,n,am,mn,_,y,_,_,bound⟩ := hs
  have z : excess U K m n = 0 := sum_eq_zero fun i hi =>
    if_neg (not_lt.mpr (ha i (am.trans (mem_Ico.mp hi).1)).2.1)
  rw [z,zero_add,synchronize h cp test (nt.trans (ha m am).1)] at bound
  refine ⟨m,n,(ha m am).1,mn,?_,bound⟩
  have w := (ha n (am.trans mn.le)).2.2
  rw [Real.dist_eq,sub_zero,abs_lt] at w
  have pos : 0 ≤ W b n := by unfold W; positivity
  have h1 : (U n:ℝ) ≤ (2:ℝ)*(s:ℝ) := by exact_mod_cast y.1
  have h2 : W b n ≤ (r:ℝ)*W b n := le_mul_of_one_le_left pos (by exact_mod_cast rp : (1:ℝ) ≤ r)
  apply h2.trans
  linarith only [w.1,h1]

theorem sparseReturns (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) (c : ℝ)
    (small : ∀ᶠ i in atTop, ∃ j > i, W b j ≤ W b i + c)
    (rare : ∀ K D : ℕ, 0 < K → ∃ p N, Group b p K N ∧ (∀ j < K, D < p j) ∧
      ∀ᶠ n in atTop, (12:ℝ)*C p K*total (numer b) p K 0 n < W b n) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨K,q,kp,force⟩ := counted hb lim rat c small
  obtain ⟨p,N,h,big,thin⟩ := rare K q kp
  obtain ⟨a,ha⟩ := eventually_atTop.1 thin
  obtain ⟨s,sp,m,n,am,mn,w,r⟩ := ((eventually_ge_atTop 1).and
    (force p N h big (max a N) (le_max_right _ _))).exists
  have t : total (numer b) p K m n ≤ total (numer b) p K 0 n :=
    sum_le_sum_of_subset (Ico_subset_Ico (Nat.zero_le m) le_rfl)
  have l := r.trans (Nat.mul_le_mul_left _ t)
  have x : (s:ℝ) ≤ 4*(C p K:ℝ)*total (numer b) p K 0 n := by exact_mod_cast l
  have y : (1:ℝ) ≤ s := by exact_mod_cast sp
  have z := ha n (by omega)
  linarith only [x,y,z,w]

#print axioms updateSum
#print axioms transition
#print axioms toggle
#print axioms counted
#print axioms sparseReturns
end ReturnGraph263
