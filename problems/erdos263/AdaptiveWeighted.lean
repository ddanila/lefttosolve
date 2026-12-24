import OriginWeighted

/-! A different integer weight may be selected at each edge. -/
namespace AdaptiveWeighted263
open Filter Topology Finset ReducedSeries263 Orbit263 OriginSignal263
open OriginWeighted263 (mix)
open OriginScale263 (ordered dividesLater)
open CubicTail263 (scale)

/-- At every step the last term is bounded below by a strictly positive
weighted average of the preceding three. No uniform weight bound is needed. -/
theorem three {h : ℕ → ℤ}
    (avg : ∀ᶠ i in atTop, ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      a*h i+b*h (i+1)+c*h (i+2) ≤ (a+b+c)*h (i+3)) :
    (∀ᶠ i in atTop, h i = h (i+1)) ∨ Tendsto h atTop atTop := by
  let f (i : ℕ) := min (h i) (min (h (i+1)) (h (i+2)))
  have cmp (i : ℕ) : f i ≤ h i ∧ f i ≤ h (i+1) ∧ f i ≤ h (i+2) := by
    unfold f
    omega
  have prop : ∀ᶠ i in atTop, f i ≤ h (i+3) ∧
      (f i < h (i+2) → f i < h (i+3)) := by
    filter_upwards [avg] with i t
    obtain ⟨a,b,c,x,y,z,e⟩ := t
    obtain ⟨u,v,w⟩ := cmp i
    have l := mul_le_mul_of_nonneg_left u x.le
    have r := mul_le_mul_of_nonneg_left v y.le
    have p : 0 < a+b+c := by omega
    constructor
    · apply le_of_mul_le_mul_left _ p
      linarith [mul_le_mul_of_nonneg_left w z.le]
    · intro lt
      apply lt_of_mul_lt_mul_left _ p.le
      linarith [mul_lt_mul_of_pos_left lt z]
  have mon : ∀ᶠ i in atTop, f i ≤ f (i+1) := by
    filter_upwards [prop] with i t
    change f i ≤ min (h (i+1)) (min (h (i+2)) (h (i+3)))
    exact le_min (cmp i).2.1 (le_min (cmp i).2.2 t.1)
  by_cases bd : ∃ B : ℤ, ∀ᶠ i in atTop, f i ≤ B
  · obtain ⟨B,hB⟩ := bd
    obtain ⟨m,hm⟩ := PlateauTail263.freeze (mon.and hB)
    obtain ⟨n,hn⟩ := eventually_atTop.1 prop
    have freeze (i : ℕ) (mi : m ≤ i) (ni : n ≤ i) : h (i+2) = f m := by
      have u := (cmp i).2.2
      rw [hm i mi] at u
      apply le_antisymm _ u
      by_contra! h
      have a := (hn i ni).2 (by rw [hm i mi]; exact h)
      rw [hm i mi] at a
      have b := (hn (i+1) (by omega)).2 (by rw [hm _ (by omega)]; exact a)
      rw [hm _ (by omega)] at b
      have d : f m < f (i+2) := lt_min h (lt_min a b)
      rw [hm (i+2) (by omega)] at d
      exact lt_irrefl _ d
    left
    filter_upwards [eventually_ge_atTop (m+n+2)] with j l
    obtain ⟨i,rfl⟩ : ∃ i, j = i+2 := ⟨j-2,by omega⟩
    exact (freeze i (by omega) (by omega)).trans (freeze (i+1) (by omega) (by omega)).symm
  right
  obtain ⟨m,hm⟩ := eventually_atTop.1 mon
  apply tendsto_atTop.2
  intro B
  have fr : ∃ᶠ i in atTop, B < f i :=
    fun w => bd ⟨_,w.mono fun _ a => le_of_not_gt a⟩
  obtain ⟨j,mj,init⟩ := frequently_atTop.1 fr m
  filter_upwards [eventually_ge_atTop j] with i ji
  apply le_trans _ (cmp i).1
  induction i,ji using Nat.le_induction with
  | base => exact init.le
  | succ i ji ih => exact ih.trans (hm i (by omega))

open OriginScale263 (span window telescope commute)

def diff (f : ℕ → ℤ) (l : ℕ) : ℕ → ℕ → ℤ
  | 0 => f
  | r+1 => span (diff f l r) l

def boxes (f : ℕ → ℤ) (l : ℕ) : ℕ → ℕ → ℤ
  | 0 => f
  | r+1 => window (boxes f l r) l

theorem scales (f : ℕ → ℤ) (l r : ℕ) :
    diff f l r = boxes (diff f 1 r) l r := by
  have comm (g : ℕ → ℤ) (n : ℕ) : span (boxes g l n) l = boxes (span g l) l n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [boxes,boxes,← ih]
      exact funext (commute _ _)
  have add (g : ℕ → ℤ) (n : ℕ) : boxes g l (n+1) = boxes (window g l) l n := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (fun h => window h l) ih
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [diff,ih,comm,diff,add,show window (span (diff f 1 r) 1) l =
      span (diff f 1 r) l from funext (telescope _ _)]

#print axioms three
#print axioms scales

theorem step {x y z a : ℤ} (ha : 2 ≤ a) (edge : x+a*y ≤ y+a*z) :
    min x y ≤ min y z ∧ (min x y = min y z → y ≤ x) := by
  have t : min x y ≤ z := by
    by_contra! h
    nlinarith [min_le_left x y, mul_nonneg (show 0 ≤ a-1 by omega)
      (sub_nonneg.mpr (min_le_right x y))]
  refine ⟨le_min (min_le_right _ _) t,?_⟩
  intro eq
  by_contra! h
  have u : z = x := by omega
  nlinarith [mul_pos (show 0 < a-1 by omega) (sub_pos.mpr h)]

theorem dichotomy {h A : ℕ → ℤ}
    (mon : ∀ᶠ i in atTop, 2 ≤ A i ∧ mix (A i) h i ≤ mix (A i) h (i+1)) :
    (∀ᶠ i in atTop, h i = h (i+1)) ∨ Tendsto h atTop atTop := by
  let f (i : ℕ) := min (h i) (h (i+1))
  have s : ∀ᶠ i in atTop, f i ≤ f (i+1) ∧ (f i = f (i+1) → h (i+1) ≤ h i) :=
    mon.mono fun _ t => step t.1 t.2
  by_cases bd : ∃ B : ℤ, ∀ᶠ i in atTop, f i ≤ B
  · obtain ⟨B,hB⟩ := bd
    obtain ⟨m,hm⟩ := PlateauTail263.freeze ((s.mono fun _ t => t.1).and hB)
    have r : ∀ᶠ i in atTop, h (i+1) = f m := by
      filter_upwards [s,eventually_ge_atTop m] with i t mi
      have u := t.2 ((hm i mi).trans (hm (i+1) (by omega)).symm)
      exact (min_eq_right u).symm.trans (hm i mi)
    left
    obtain ⟨j,hj⟩ := eventually_atTop.1 r
    filter_upwards [eventually_ge_atTop (j+1)] with i hi
    obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
    exact (hj k (by omega)).trans (hj (k+1) (by omega)).symm
  right
  obtain ⟨m,hm⟩ := eventually_atTop.1 s
  apply tendsto_atTop.2
  intro B
  have fr : ∃ᶠ i in atTop, B < f i :=
    fun w => bd ⟨_,w.mono fun _ a => le_of_not_gt a⟩
  obtain ⟨j,mj,init⟩ := frequently_atTop.1 fr m
  filter_upwards [eventually_ge_atTop j] with i ji
  apply le_trans _ (min_le_left (h i) (h (i+1)))
  change B ≤ f i
  induction i,ji using Nat.le_induction with
  | base => exact init.le
  | succ i ji ih => exact ih.trans (hm i (by omega)).1

noncomputable def drop (w : ℕ → ℤ) (b : ℕ → ℕ) (i : ℕ) :=
  OriginWeighted263.drop (w i) b i

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    {w : ℕ → ℤ} (hw : ∀ i, 2 ≤ w i)

include o hb lim hw

theorem compare :
    ∀ᶠ i in atTop, (mix (w i) (change X) i:ℝ)-mix (w i) (change X) (i+1) <
      q*(OriginWeighted263.W (w i) b i-OriginWeighted263.W (w i) b (i+1)) := by
  filter_upwards [ordered o hb lim,(tendsto_add_atTop_nat 1).eventually
    (ordered o hb lim)] with i h t
  unfold mix OriginWeighted263.W
  push_cast
  have l : (0:ℝ) ≤ (w i:ℝ) := by exact_mod_cast (show 0 ≤ w i by have := hw i; omega)
  linarith [(h (i+1) (by omega)).1,
    mul_le_mul_of_nonneg_left (t (i+2) (by omega)).1.le l]

theorem variation :
    ∀ᶠ m in atTop, ∀ k : ℕ,
    (∑ j ∈ range k, max 0 (((mix (w (m+j)) (change X) (m+j):ℝ)-mix (w (m+j)) (change X) (m+j+1))/
      repetition b (m+j))) ≤ q * ∑ j ∈ range k, drop w b (m+j) := by
  obtain ⟨r,t⟩ := eventually_atTop.1 (compare o hb lim hw)
  filter_upwards [eventually_ge_atTop r] with m rm
  intro k
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  unfold drop OriginWeighted263.drop
  rw [mul_max_of_nonneg _ _ o.qp.le,mul_zero,← mul_div_assoc]
  exact max_le_max le_rfl (div_le_div_of_nonneg_right
    (t (m+j) (by omega)).le (weightPos hb _).le)

theorem alternatives (slow : Tendsto (drop w b) atTop (𝓝 0)) :
    (∀ᶠ i in atTop, change X i = change X (i+1) ∧ signal b (i+1) < signal b i) ∨
    (Tendsto (change X) atTop atTop ∧ Tendsto (scale b) atTop atTop ∧
      Tendsto (signal b) atTop atTop) := by
  have mon : ∀ᶠ i in atTop, mix (w i) (change X) i ≤ mix (w i) (change X) (i+1) := by
    have small := slow.const_mul (q:ℝ)
    rw [mul_zero] at small
    filter_upwards [compare o hb lim hw,small.eventually
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with i t u
    by_contra bad
    have dvd (j : ℕ) (hj : i ≤ j) : (G i:ℤ) ∣ mix (w i) (change X) j :=
      dvd_add (dividesLater o i j hj) (dvd_mul_of_dvd_right
        (dividesLater o i (j+1) (by omega)) _)
    have v := Int.le_of_dvd (sub_pos.mpr (lt_of_not_ge bad))
      (dvd_sub (dvd i le_rfl) (dvd (i+1) (by omega)))
    have g : (G i:ℝ) ≤ (mix (w i) (change X) i:ℝ)-mix (w i) (change X) (i+1) := by exact_mod_cast v
    apply (not_lt.mpr u.le)
    unfold drop OriginWeighted263.drop
    rw [mul_max_of_nonneg _ _ o.qp.le,← mul_div_assoc]
    apply lt_max_of_lt_right
    rw [lt_div_iff₀ (weightPos hb i),one_mul]
    exact (o.rep i).trans_lt (g.trans_lt t)
  rcases dichotomy (A := w) (mon.mono fun i t => ⟨hw i,t⟩) with h|h
  · left
    filter_upwards [h,ordered o hb lim] with i eq t
    have l := (t (i+1) (by omega)).1
    rw [eq,sub_self] at l
    exact ⟨eq,sub_pos.mp (pos_of_mul_pos_right l o.qp.le)⟩
  · refine Or.inr ⟨h,OriginScale263.escape o (l := 1) (by decide) h,?_⟩
    apply tendsto_atTop.2
    intro B
    obtain ⟨N,hN⟩ := exists_int_gt ((q:ℝ)*B)
    filter_upwards [h.eventually (eventually_ge_atTop N),
      OriginFloor263.floor o hb lim] with i a t
    have bnd : (N:ℝ) ≤ change X i := by exact_mod_cast a
    exact le_of_mul_le_mul_left ((hN.trans_le bnd).trans t.1).le o.qp

theorem rigid (slow : Tendsto (drop w b) atTop (𝓝 0))
    (low : ¬ Tendsto (scale b) atTop atTop) :
    ∀ᶠ i in atTop, change X i = change X (i+1) ∧ signal b (i+1) < signal b i := by
  exact (alternatives o hb lim hw slow).resolve_right (fun v => low v.2.1)

omit o in
theorem returns (slow : Tendsto (drop w b) atTop (𝓝 0))
    (back : ¬ Tendsto (signal b) atTop atTop)
    (rise : ∃ᶠ i in atTop, signal b i ≤ signal b (i+1)) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨k,Y,g,r,h⟩ := data b hb lim rat
  have t := (alternatives h hb lim hw slow).resolve_right (fun v => back v.2.2)
  exact rise (t.mono fun _ v => not_le.mpr v.2)

omit o in
theorem irrational (slow : Tendsto (drop w b) atTop (𝓝 0))
    (low : ¬ Tendsto (scale b) atTop atTop)
    (rise : ∃ᶠ i in atTop, signal b i ≤ signal b (i+1)) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨k,Y,g,r,h⟩ := data b hb lim rat
  exact rise ((rigid h hb lim hw slow low).mono fun _ v => not_le.mpr v.2)

#print axioms step
#print axioms dichotomy
#print axioms compare
#print axioms variation
#print axioms alternatives
#print axioms rigid
#print axioms returns
#print axioms irrational
end AdaptiveWeighted263
