import CubicTail

/-! A multiscale identity and fixed-lag growth without one-step monotonicity. -/
namespace OriginScale263
open Filter Topology Finset ReducedSeries263 Orbit263 OriginSignal263
open Plateau263 (D E)
open CubicTail263 (scale)

def span (f : ℕ → ℤ) (l i : ℕ) := f (i+l)-f i
def window (f : ℕ → ℤ) (l i : ℕ) := ∑ j ∈ range l, f (i+j)

theorem telescope (f : ℕ → ℤ) (l i : ℕ) :
    window (span f 1) l i = span f l i := by
  induction l with
  | zero => simp [span,window]
  | succ l ih =>
    unfold window at *
    rw [sum_range_succ,ih]
    unfold span
    rw [← Nat.add_assoc]
    ring

theorem commute (f : ℕ → ℤ) (l i : ℕ) :
    span (fun j => window f l j) l i = window (span f l) l i := by
  unfold span window
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [Nat.add_right_comm i l j]

theorem multi (X : ℕ → ℕ) (l i : ℕ) :
    (X (i+3*l):ℤ)-3*X (i+2*l)+3*X (i+l)-X i =
      window (fun j => window (fun k => window (change X) l k) l j) l i := by
  have a : window (change X) l = span (E X) l := funext (telescope (E X) l)
  have c : window (E X) l = span (D X) l := funext (telescope (D X) l)
  have d : window (D X) l = span (fun j => (X j:ℤ)) l :=
    funext (telescope (fun j => (X j:ℤ)) l)
  rw [a,← show span (window (E X) l) l = window (span (E X) l) l from
    funext (commute (E X) l),c]
  have r (f : ℕ → ℤ) : window (span f l) l = span (window f l) l :=
    (funext (commute f l)).symm
  rw [r,r,d]
  unfold span
  rw [show i+l+l+l = i+3*l by omega,show i+l+l = i+2*l by omega]
  ring

theorem fourth (X : ℕ → ℕ) (l i : ℕ) :
    (X (i+4*l):ℤ)-4*X (i+3*l)+6*X (i+2*l)-4*X (i+l)+X i =
      window (fun j => window (fun k => window (fun r =>
        window (span (change X) 1) l r) l k) l j) l i := by
  have t : window (span (change X) 1) l = span (change X) l :=
    funext (telescope (change X) l)
  have r (f : ℕ → ℤ) : window (span f l) l = span (window f l) l :=
    (funext (commute f l)).symm
  rw [t,r,r,r]
  unfold span
  have a := multi X l i
  have b := multi X l (i+l)
  rw [show i+l+3*l = i+4*l by omega,show i+l+2*l = i+3*l by omega,
    show i+l+l = i+2*l by omega] at b
  linarith

theorem slope {f : ℕ → ℤ} {l : ℕ} (lp : 0 < l)
    (top : Tendsto (span f l) atTop atTop) (a : ℕ) :
    ∀ᶠ i in atTop, (a:ℤ)*i ≤ f i := by
  obtain ⟨m,w⟩ := eventually_atTop.1
    (top.eventually (eventually_ge_atTop (((a:ℤ)+1)*l)))
  let g (i : ℕ) := f i-((a:ℤ)+1)*i
  let s := range (m+l)
  have ne : s.Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  let B := s.inf' ne g
  have bound (i : ℕ) : B ≤ g i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases h : i < m+l
      · exact inf'_le g (mem_range.mpr h)
      have v := ih (i-l) (by omega)
      have z := w (i-l) (by omega)
      unfold span at z
      rw [Nat.sub_add_cancel (by omega)] at z
      unfold g at *
      rw [Nat.cast_sub (by omega)] at v
      linarith
  filter_upwards [eventually_ge_atTop B.natAbs] with i hi
  have := bound i
  unfold g at this
  have u : -(i:ℤ) ≤ B := by omega
  linarith

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))

include o in
theorem escape {l : ℕ} (lp : 0 < l) (top : Tendsto (span (E X) l) atTop atTop) :
    Tendsto (scale b) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  obtain ⟨a,ha⟩ := exists_nat_gt (48*(q:ℝ)*B+48)
  obtain ⟨j,w⟩ := eventually_atTop.1 (slope lp top a)
  obtain ⟨s,js,u⟩ := o.jump 0 j
  have bound (k : ℕ) : (a:ℤ)*k ≤ E X (s+k) ∧ (a:ℤ)*k*(k-1) ≤ 2*D X (s+k) ∧
      (a:ℤ)*k*(k-1)*(k-2) ≤ 6*X (s+k) := by
    induction k with
    | zero =>
      have d : 0 ≤ D X s := by unfold D; omega
      simp only [Nat.cast_zero,Nat.add_zero,mul_zero,zero_mul]
      exact ⟨le_trans (by positivity) (w s js),by omega,by omega⟩
    | succ k ih =>
      rw [← Nat.add_assoc]
      have h := le_trans (mul_le_mul_of_nonneg_left
        (show ((k+1:ℕ):ℤ) ≤ ↑(s+k+1) by omega) (Int.natCast_nonneg a)) (w (s+k+1) (by omega))
      have e : D X (s+k+1) = D X (s+k) + E X (s+k) := by unfold E; ring
      have d : (X (s+k+1):ℤ) = X (s+k)+D X (s+k) := by unfold D; ring
      push_cast at h ⊢
      exact ⟨by linarith, by linarith, by linarith⟩
  filter_upwards [eventually_ge_atTop (2*s+6),o.zero.eventually
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with i hi r
  let k := i-s
  have h := (bound k).2.2
  rw [show s+k = i by unfold k; omega] at h
  have c : (3:ℤ) ≤ k := by unfold k; omega
  have t : (i:ℤ)^3 ≤ 8*k*(k-1)*(k-2) := by
    have l : (i:ℤ) ≤ 2*((k:ℤ)-2) := by unfold k; omega
    nlinarith [pow_le_pow_left₀ (Int.natCast_nonneg i) l 3]
  have d : (a:ℤ)*i^3 ≤ 48*X i := by linarith [mul_le_mul_of_nonneg_left t (Int.natCast_nonneg a)]
  have z : (a:ℝ)*i^3 ≤ 48*X i := by exact_mod_cast d
  rw [o.approx] at z
  have ip : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  have qp := o.qp
  unfold scale
  apply (le_div_iff₀ (by positivity)).2
  apply le_of_mul_le_mul_left _ qp
  linarith [mul_lt_mul_of_pos_right ha (show (0:ℝ)<(i:ℝ)^3 by positivity),
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) ip 3]

noncomputable def drop (b : ℕ → ℕ) (l i : ℕ) :=
  max 0 ((signal b i-signal b (i+l))/repetition b i)

include o hb lim

theorem ordered :
    ∀ᶠ i in atTop, ∀ j > i,
      (change X i:ℝ)-change X j < q*(signal b i-signal b j) ∧
      q*(signal b i-signal b j) < (change X i:ℝ)-change X j+1 := by
  let f (i : ℕ) := (q:ℝ)*signal b i-change X i
  have small : ∀ᶠ i in atTop, 8*R (i+1) ≤ R i := by
    filter_upwards [OriginFloor263.shrink o hb lim] with i l
    rw [OriginFloor263.remainder o hb lim,OriginFloor263.remainder o hb lim]
    exact l
  have down : ∀ᶠ i in atTop, f (i+1) < f i := by
    filter_upwards [small,(tendsto_add_atTop_nat 1).eventually small,
      (tendsto_add_atTop_nat 2).eventually small] with i l h k
    change 8*R (i+2) ≤ R (i+1) at h
    change 8*R (i+3) ≤ R (i+2) at k
    unfold f
    rw [identity hb,identity hb]
    unfold change E D second
    simp only [Int.cast_sub,Int.cast_natCast,o.approx]
    linarith [o.rp (i+4),o.rp (i+3)]
  obtain ⟨m,t⟩ := eventually_atTop.1 (down.and (OriginFloor263.floor o hb lim))
  filter_upwards [eventually_ge_atTop m] with i mi
  intro j ij
  have d : f j < f i := by
    induction j,ij using Nat.le_induction with
    | base => exact (t i mi).1
    | succ j ij ih => exact ((t j (by omega)).1).trans ih
  unfold f at d
  constructor <;> linarith [(t i mi).2.2.1,(t j (by omega)).2.1]

omit hb lim in
theorem dividesLater (i j : ℕ) (l : i ≤ j) : (G i:ℤ) ∣ change X j := by
  have t (k : ℕ) (h : i ≤ k) : (G i:ℤ) ∣ (X k:ℤ) := by exact_mod_cast o.dv i k h
  unfold change E D
  repeat' first | apply dvd_sub | exact t _ (by omega)

theorem variation (l : ℕ) (lp : 0 < l) :
    ∀ᶠ m in atTop, ∀ k : ℕ,
    (∑ j ∈ range k, max 0 (((change X (m+j):ℝ)-change X (m+j+l))/repetition b (m+j))) ≤
      q * ∑ j ∈ range k, drop b l (m+j) := by
  obtain ⟨r,t⟩ := eventually_atTop.1 (ordered o hb lim)
  filter_upwards [eventually_ge_atTop r] with m rm
  intro k
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  have h := (t (m+j) (by omega) (m+j+l) (by omega)).1
  unfold drop
  rw [mul_max_of_nonneg _ _ o.qp.le,mul_zero,← mul_div_assoc]
  exact max_le_max le_rfl (div_le_div_of_nonneg_right h.le (weightPos hb _).le)

theorem gap (l : ℕ) (lp : 0 < l) :
    ∀ᶠ i in atTop, (change X i ≤ change X (i+l) ∨ 1 < q*drop b l i) ∧
      (signal b i ≤ signal b (i+l) → change X i < change X (i+l)) := by
  filter_upwards [ordered o hb lim] with i t
  have h := (t (i+l) (by omega)).1
  constructor
  · by_cases s : change X i ≤ change X (i+l)
    · exact Or.inl s
    right
    have d := dvd_sub (dividesLater o i i le_rfl) (dividesLater o i (i+l) (by omega))
    have v := Int.le_of_dvd (sub_pos.mpr (lt_of_not_ge s)) d
    have u : (G i:ℝ) ≤ (change X i:ℝ)-change X (i+l) := by exact_mod_cast v
    unfold drop
    rw [mul_max_of_nonneg _ _ o.qp.le,← mul_div_assoc]
    apply lt_max_of_lt_right
    rw [lt_div_iff₀ (weightPos hb i),one_mul]
    exact (o.rep i).trans_lt (u.trans_lt h)
  · intro l
    have d := h.trans_le (mul_nonpos_of_nonneg_of_nonpos o.qp.le (sub_nonpos.mpr l))
    exact_mod_cast sub_neg.mp d

theorem rigid {l : ℕ} (lp : 0 < l) (slow : Tendsto (drop b l) atTop (𝓝 0))
    (low : ¬ Tendsto (scale b) atTop atTop) :
    ∀ᶠ i in atTop, change X i = change X (i+l) ∧ signal b (i+l) < signal b i := by
  let f := span (E X) l
  have eq (i : ℕ) : f (i+1)-f i = change X (i+l)-change X i := by
    unfold f span change
    rw [Nat.add_right_comm i 1 l]
    ring
  have mon : ∀ᶠ i in atTop, f i ≤ f (i+1) := by
    have small := (slow.const_mul (q:ℝ))
    rw [mul_zero] at small
    filter_upwards [gap o hb lim l lp,small.eventually
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with i t u
    have := t.1.resolve_right (not_lt.mpr u.le)
    have := eq i
    omega
  have bd : ∃ B : ℤ, ∀ᶠ i in atTop, f i ≤ B := by
    by_contra no
    apply low
    apply escape o lp
    obtain ⟨m,h⟩ := eventually_atTop.1 mon
    apply tendsto_atTop.2
    intro B
    have fr : ∃ᶠ i in atTop, B < f i :=
      fun w => no ⟨B,w.mono fun _ a => le_of_not_gt a⟩
    obtain ⟨j,mj,a⟩ := frequently_atTop.1 fr m
    filter_upwards [eventually_ge_atTop j] with i ji
    change B ≤ f i
    induction i,ji using Nat.le_induction with
    | base => exact a.le
    | succ i ji ih => exact ih.trans (h i (by omega))
  obtain ⟨B,u⟩ := bd
  obtain ⟨m,w⟩ := PlateauTail263.freeze (mon.and u)
  filter_upwards [eventually_ge_atTop m,gap o hb lim l lp] with i mi g
  have d := eq i
  rw [w i mi,w (i+1) (by omega)] at d
  exact ⟨by omega,lt_of_not_ge fun a => by have := g.2 a; omega⟩

omit o in
theorem irrational {l : ℕ} (lp : 0 < l) (slow : Tendsto (drop b l) atTop (𝓝 0))
    (low : ¬ Tendsto (scale b) atTop atTop)
    (rise : ∃ᶠ i in atTop, signal b i ≤ signal b (i+l)) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨k,Y,g,r,h⟩ := data b hb lim rat
  exact rise ((rigid h hb lim lp slow low).mono fun _ v => not_le.mpr v.2)

open OriginGrid263 (value)

theorem normalized :
    ∃ z : ℕ → ℤ, (∀ i, (z i:ℝ) = (change X i:ℝ)/repetition b i) ∧
    ∀ᶠ m in atTop, ∀ k : ℕ,
      let cost := ∑ j ∈ range k, max 0 ((z (m+j):ℝ)-z (m+j+1))
      let budget := (q:ℝ) * ∑ j ∈ range k, OriginCubic263.drop b (m+j)
      cost ≤ budget ∧ budget ≤ cost + (q*value b m-z m) -
        (q*value b (m+k)-z (m+k)) := by
  choose z hz using OriginGrid263.lattice o hb lim
  refine ⟨z,fun i => (hz i).symm,?_⟩
  let e (i : ℕ) := (q:ℝ)*value b i-z i
  have down : ∀ᶠ i in atTop, e (i+1) < e i := by
    filter_upwards [ordered o hb lim,(tendsto_add_atTop_nat 1).eventually
      (OriginFloor263.floor o hb lim)] with i h t
    have a := (h (i+1) (by omega)).1
    have p : repetition b i ≤ repetition b (i+1) := by
      rw [(CubicTail263.weight hb i).1,(CubicTail263.weight hb (i+1)).1]
      exact_mod_cast (CubicTail263.weight hb i).2.2
    unfold e value
    rw [← hz,← hz i,← mul_div_assoc,← mul_div_assoc,← sub_div,← sub_div]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_left (sub_nonneg.mpr t.1.le)
      (weightPos hb i) p) (div_lt_div_of_pos_right (by linarith) (weightPos hb i))
  obtain ⟨r,h⟩ := eventually_atTop.1 down
  filter_upwards [eventually_ge_atTop r] with m rm
  intro k
  dsimp only
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ,mul_add]
    unfold OriginCubic263.drop at ih ⊢
    rw [mul_max_of_nonneg _ _ o.qp.le,mul_zero,mul_sub]
    have a := h (m+k) (by omega)
    unfold e at a
    rw [← Nat.add_assoc]
    constructor
    · exact add_le_add ih.1 (max_le_max le_rfl (by linarith))
    · have h₁ := le_max_left (0:ℝ) ((z (m+k):ℝ)-z (m+k+1))
      have h₂ := le_max_right (0:ℝ) ((z (m+k):ℝ)-z (m+k+1))
      rw [add_max]
      apply max_le <;> linarith [ih.2]

#print axioms telescope
#print axioms fourth
#print axioms normalized
#print axioms commute
#print axioms multi
#print axioms slope
#print axioms escape
#print axioms ordered
#print axioms dividesLater
#print axioms variation
#print axioms gap
#print axioms rigid
#print axioms irrational
end OriginScale263
