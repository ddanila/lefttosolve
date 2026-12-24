import OriginGrid

/-! Small downward changes in the normalized signal force a gap in growth rates. -/
namespace OriginCubic263
open Filter Topology ReducedSeries263 Orbit263 OriginSignal263 OriginGrowth263
open OriginGrid263 Plateau263

noncomputable def drop (b : ℕ → ℕ) (i : ℕ) := max 0 (value b i-value b (i+1))

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
include o hb lim

theorem monotone (slow : Tendsto (drop b) atTop (𝓝 0)) :
    ∃ z : ℕ → ℤ, (∀ i, (z i:ℝ) = (OriginSignal263.change X i:ℝ)/repetition b i) ∧
      ∀ᶠ i in atTop, z i ≤ z (i+1) := by
  choose z hz using lattice o hb lim
  refine ⟨z,fun i => (hz i).symm,?_⟩
  have tight : ∀ᶠ i in atTop, |(z i:ℝ)-q*value b i| < 1/4 := by
    filter_upwards [Metric.tendsto_nhds.mp (error o hb) (1/4) (by norm_num)] with i h
    rw [Real.dist_eq,sub_zero] at h
    rw [← hz,value,← mul_div_assoc,← sub_div,abs_div,abs_of_pos (weightPos hb i)]
    exact (div_le_self (abs_nonneg _) (one hb i)).trans_lt h
  have qp := o.qp
  filter_upwards [tight,(tendsto_add_atTop_nat 1).eventually tight,slow.eventually
    (gt_mem_nhds (show (0:ℝ) < 1/(2*q) by positivity))] with i a c l
  have d := (lt_div_iff₀ (by positivity)).mp
    ((le_max_right _ _).trans_lt (show max 0 (value b i-value b (i+1)) < 1/(2*q) from l))
  rw [abs_lt] at a c
  have w : (z i:ℝ) < (z (i+1):ℝ)+1 := by linarith
  have v : z i < z (i+1)+1 := by exact_mod_cast w
  omega

omit hb lim in
theorem split {z : ℕ → ℤ}
    (eq : ∀ i, (z i:ℝ) = (OriginSignal263.change X i:ℝ)/repetition b i)
    (rp : ∀ i, 0 < repetition b i) (mon : ∀ᶠ i in atTop, z i ≤ z (i+1)) :
    (∃ m, ∀ i ≥ m, E X i = E X m) ∨ ∀ᶠ i in atTop, E X i < E X (i+1) := by
  obtain ⟨m,l⟩ := eventually_atTop.1 mon
  have cmp (i j : ℕ) (mi : m ≤ i) (ij : i ≤ j) : z i ≤ z j := by
    induction j,ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j ij ih => exact ih.trans (l j (by omega))
  by_cases pos : ∃ i ≥ m, 0 < z i
  · obtain ⟨i,mi,t⟩ := pos
    right
    filter_upwards [eventually_ge_atTop i] with j ij
    have e : 0 < (z j:ℝ) := by exact_mod_cast t.trans_le (cmp i j mi ij)
    rw [eq,div_pos_iff_of_pos_right (rp j)] at e
    exact sub_pos.mp (by exact_mod_cast (show 0 < (OriginSignal263.change X j:ℝ) from e) :
      0 < E X (j+1)-E X j)
  left
  push Not at pos
  obtain ⟨r,w⟩ := PlateauTail263.freeze
    (mon.and (show ∀ᶠ i in atTop, z i ≤ 0 from eventually_atTop.2 ⟨m,pos⟩))
  have neg (i : ℕ) (ri : r ≤ i) (h : z r < 0) : E X (i+1)+1 ≤ E X i := by
    have e : (z i:ℝ) < 0 := by exact_mod_cast (w i ri).trans_lt h
    rw [eq,div_lt_iff₀ (rp i),zero_mul] at e
    have t : E X (i+1)-E X i < 0 := by exact_mod_cast e
    omega
  have t : 0 ≤ z r := by
    by_contra! h
    have fall (j : ℕ) (rj : r ≤ j) : E X j + j ≤ E X r+r := by
      induction j,rj using Nat.le_induction with
      | base => exact le_rfl
      | succ j rj ih => have := neg j rj h; omega
    obtain ⟨j,l1,l2⟩ := acceleration X o.jump (r+(E X r).natAbs)
    have a := fall j (by omega)
    have b : 0 < E X j := by unfold E D; norm_num [Nat.add_assoc]; omega
    omega
  have s : z r = 0 := le_antisymm (by
    rw [← w (r+m) (by omega)]; exact pos _ (by omega)) t
  refine ⟨r,fun i ri => ?_⟩
  induction i,ri using Nat.le_induction with
  | base => rfl
  | succ i ri ih =>
    have e := eq i
    rw [w i ri,s,Int.cast_zero,eq_div_iff (rp i).ne',zero_mul] at e
    have a : (0:ℤ) = E X (i+1)-E X i := by exact_mod_cast e
    omega

omit hb lim in
theorem cubic (inc : ∀ᶠ i in atTop, E X i < E X (i+1)) :
    ∀ᶠ i : ℕ in atTop, (i:ℝ)^3 ≤ 96*q*scaledPrefix b i := by
  obtain ⟨m,w⟩ := eventually_atTop.1 inc
  obtain ⟨j,mj,v⟩ := acceleration X o.jump m
  have ep (i : ℕ) (ji : j ≤ i) : 0 ≤ E X i := by
    induction i,ji using Nat.le_induction with
    | base => unfold E D; norm_num [Nat.add_assoc]; omega
    | succ i ji ih => exact ih.trans (w i (by omega)).le
  obtain ⟨s,js,u⟩ := o.jump 0 j
  have bound (k : ℕ) : (k:ℤ) ≤ E X (s+k) ∧ (k:ℤ)*(k-1) ≤ 2*D X (s+k) ∧
      (k:ℤ)*(k-1)*(k-2) ≤ 6*X (s+k) := by
    induction k with
    | zero =>
      have d : 0 ≤ D X s := by unfold D; omega
      simp only [Nat.cast_zero,Nat.add_zero,zero_mul]
      exact ⟨ep s js,by omega,by omega⟩
    | succ k ih =>
      rw [← Nat.add_assoc]
      have a := w (s+k) (by omega)
      have e : D X (s+k+1) = D X (s+k) + E X (s+k) := by unfold E; ring
      have d : (X (s+k+1):ℤ) = X (s+k)+D X (s+k) := by unfold D; ring
      push_cast
      exact ⟨by omega, by linarith, by linarith⟩
  filter_upwards [eventually_ge_atTop (2*s+6),o.zero.eventually
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with i hi r
  let k := i-s
  have h := (bound k).2.2
  rw [show s+k = i by unfold k; omega] at h
  have a : (i:ℤ) ≤ 2*((k:ℤ)-2) := by unfold k; omega
  have c : (3:ℤ) ≤ k := by unfold k; omega
  have d : (i:ℤ)^3 ≤ 48*X i := by
    nlinarith [pow_le_pow_left₀ (Int.natCast_nonneg i) a 3]
  have z : (i:ℝ)^3 ≤ 48*X i := by exact_mod_cast d
  rw [o.approx] at z
  have ip : (6:ℝ) ≤ i := by exact_mod_cast (show 6 ≤ i by omega)
  linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6) ip 3]

omit o in
theorem necessary (rat : ¬ Irrational (∑' i, (1:ℝ) / b i))
    (slow : Tendsto (drop b) atTop (𝓝 0)) :
    ∃ k : ℕ, 0 < k ∧
      ((∃ a : ℕ, 0 < a ∧ Tendsto (size b) atTop (𝓝 ((a:ℝ)/(2*k))) ∧
        ∀ᶠ i in atTop, 0 < InputSign263.test b i ∧ repetition b i ≤ a) ∨
       (∀ᶠ i : ℕ in atTop, (i:ℝ)^3 ≤ 96*k*scaledPrefix b i)) := by
  obtain ⟨k,Y,g,r,h⟩ := data b hb lim rat
  obtain ⟨z,e,t⟩ := monotone h hb lim slow
  refine ⟨k,by exact_mod_cast h.qp,?_⟩
  rcases split h e (weightPos hb) t with ⟨m,w⟩ | inc
  · obtain ⟨n,p⟩ := OriginPath263.seed h hb lim
    have a := OriginGrowth263.positive h w
    have eq : ((E Y m).toNat:ℤ) = E Y m := Int.toNat_of_nonneg a.le
    refine Or.inl ⟨(E Y m).toNat,by omega,?_,?_⟩
    · have v : ((E Y m).toNat:ℝ) = (E Y m:ℝ) := by exact_mod_cast eq
      rw [v]
      exact OriginGrowth263.limit h w
    filter_upwards [OriginBranches263.eventualSign h p w,eventually_ge_atTop m] with i v l
    have d := (divides h i).1
    rw [w i l] at d
    have u := Int.le_of_dvd a d
    exact ⟨v,(h.rep i).trans (by exact_mod_cast (show g i ≤ (E Y m).toNat by omega))⟩
  · exact Or.inr (cubic h inc)

omit o in
theorem irrational (slow : Tendsto (drop b) atTop (𝓝 0))
    (osc : ∃ᶠ i in atTop, InputSign263.test b i < 0)
    (low : ∀ ε : ℝ, 0 < ε → ∃ᶠ i : ℕ in atTop, scaledPrefix b i < ε*(i:ℝ)^3) :
    Irrational (∑' i, (1:ℝ) / b i) := by
  by_contra rat
  obtain ⟨k,kp,h⟩ := necessary hb lim rat slow
  rcases h with ⟨_,_,_,pos⟩|large
  · exact osc (pos.mono fun _ u => not_lt.mpr u.1.le)
  · apply low (1/(96*k)) (by positivity)
    filter_upwards [large] with i l
    apply not_lt.mpr
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith

#print axioms monotone
#print axioms split
#print axioms cubic
#print axioms necessary
#print axioms irrational
end OriginCubic263
