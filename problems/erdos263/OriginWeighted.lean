import OriginScale

/-! A contracting weighted third difference at one fixed origin. -/
namespace OriginWeighted263
open Filter Topology Finset ReducedSeries263 Orbit263 OriginSignal263
open OriginScale263 (ordered dividesLater)
open CubicTail263 (scale)

def mix (a : ℤ) (h : ℕ → ℤ) (i : ℕ) := h i + a*h (i+1)

variable {a : ℤ} (ha : 2 ≤ a)
include ha

theorem contract {h : ℕ → ℤ} {m : ℕ} (fixed : ∀ i ≥ m, mix a h i = mix a h m) :
    ∀ i ≥ m, h i = h (i+1) := by
  intro i hi
  by_contra bad
  have large (k : ℕ) : k+1 ≤ (h i-h (i+1)).natAbs ∨ h i = h (i+1) := by
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      have t := (fixed i hi).trans (fixed (i+1) (by omega)).symm
      unfold mix at t
      have q : h i-h (i+1) = -a*(h (i+1)-h (i+1+1)) := by linear_combination t
      have neq : h (i+1) ≠ h (i+1+1) := by
        intro e
        rw [e,sub_self,mul_zero] at q
        omega
      have ih' := (ih (i+1) (by omega) neq).resolve_right neq
      rw [q,Int.natAbs_mul,Int.natAbs_neg]
      have g := Nat.mul_le_mul_right (h (i+1)-h (i+1+1)).natAbs
        (show 2 ≤ a.natAbs by omega)
      omega
  specialize large (h i-h (i+1)).natAbs
  omega

theorem dichotomy {h : ℕ → ℤ} (mon : ∀ᶠ i in atTop, mix a h i ≤ mix a h (i+1)) :
    (∀ᶠ i in atTop, h i = h (i+1)) ∨ Tendsto h atTop atTop := by
  by_cases bd : ∃ B : ℤ, ∀ᶠ i in atTop, mix a h i ≤ B
  · obtain ⟨B,hB⟩ := bd
    obtain ⟨m,hm⟩ := PlateauTail263.freeze (mon.and hB)
    exact Or.inl (eventually_atTop.2 ⟨m,contract ha hm⟩)
  right
  obtain ⟨m,hm⟩ := eventually_atTop.1 mon
  let L := min (h m) (h (m+1))
  have floor (i : ℕ) (hi : m ≤ i) : L ≤ h i ∧ L ≤ h (i+1) := by
    induction i,hi using Nat.le_induction with
    | base => exact ⟨min_le_left _ _,min_le_right _ _⟩
    | succ i hi ih =>
      have step := hm i hi
      unfold mix at step
      refine ⟨ih.2,?_⟩
      nlinarith [ih.1,mul_nonneg (show 0 ≤ a-1 by omega) (sub_nonneg.mpr ih.2)]
  apply tendsto_atTop.2
  intro B
  have fr : ∃ᶠ i in atTop, max 0 (a^2*B-L) < mix a h i :=
    fun w => bd ⟨_,w.mono fun _ a => le_of_not_gt a⟩
  obtain ⟨j,mj,init⟩ := frequently_atTop.1 fr m
  have u (i : ℕ) (ji : j ≤ i) : max 0 (a^2*B-L) < mix a h i := by
    induction i,ji using Nat.le_induction with
    | base => exact init
    | succ i ji ih => exact ih.trans_le (hm i (by omega))
  filter_upwards [eventually_ge_atTop (j+2)] with i hi
  obtain ⟨r,rfl⟩ : ∃ r, i = r+2 := ⟨i-2,by omega⟩
  have d := hm r (by omega)
  have e := u r (by omega)
  have f := floor r (by omega)
  have ep := (le_max_left _ _).trans_lt e
  have eb := (le_max_right _ _).trans_lt e
  have first := mul_nonneg (show 0 ≤ a-2 by omega) ep.le
  have second := mul_le_mul_of_nonneg_left d (show 0 ≤ a by omega)
  unfold mix at first second eb
  change B ≤ h (r+1+1)
  apply le_of_mul_le_mul_left _ (show 0 < a^2 by nlinarith)
  linarith [f.1]

noncomputable def W (a : ℤ) (b : ℕ → ℕ) (i : ℕ) := signal b i + a*signal b (i+1)
noncomputable def drop (a : ℤ) (b : ℕ → ℕ) (i : ℕ) :=
  max 0 ((W a b i-W a b (i+1))/repetition b i)

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))

include o hb lim

theorem compare :
    ∀ᶠ i in atTop, (mix a (change X) i:ℝ)-mix a (change X) (i+1) <
      q*(W a b i-W a b (i+1)) := by
  filter_upwards [ordered o hb lim,(tendsto_add_atTop_nat 1).eventually
    (ordered o hb lim)] with i h t
  unfold mix W
  push_cast
  have l : (0:ℝ) ≤ a := by exact_mod_cast (show 0 ≤ a by omega)
  linarith [(h (i+1) (by omega)).1,
    mul_le_mul_of_nonneg_left (t (i+2) (by omega)).1.le l]

theorem variation :
    ∀ᶠ m in atTop, ∀ k : ℕ,
    (∑ j ∈ range k, max 0 (((mix a (change X) (m+j):ℝ)-mix a (change X) (m+j+1))/
      repetition b (m+j))) ≤ q * ∑ j ∈ range k, drop a b (m+j) := by
  obtain ⟨r,t⟩ := eventually_atTop.1 (compare ha o hb lim)
  filter_upwards [eventually_ge_atTop r] with m rm
  intro k
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  unfold drop
  rw [mul_max_of_nonneg _ _ o.qp.le,mul_zero,← mul_div_assoc]
  exact max_le_max le_rfl (div_le_div_of_nonneg_right
    (t (m+j) (by omega)).le (weightPos hb _).le)

theorem alternatives (slow : Tendsto (drop a b) atTop (𝓝 0)) :
    (∀ᶠ i in atTop, change X i = change X (i+1) ∧ signal b (i+1) < signal b i) ∨
    (Tendsto (change X) atTop atTop ∧ Tendsto (scale b) atTop atTop ∧
      Tendsto (signal b) atTop atTop) := by
  have mon : ∀ᶠ i in atTop, mix a (change X) i ≤ mix a (change X) (i+1) := by
    have small := slow.const_mul (q:ℝ)
    rw [mul_zero] at small
    filter_upwards [compare ha o hb lim,small.eventually
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with i t u
    by_contra bad
    have dvd (j : ℕ) (hj : i ≤ j) : (G i:ℤ) ∣ mix a (change X) j :=
      dvd_add (dividesLater o i j hj) (dvd_mul_of_dvd_right
        (dividesLater o i (j+1) (by omega)) _)
    have v := Int.le_of_dvd (sub_pos.mpr (lt_of_not_ge bad))
      (dvd_sub (dvd i le_rfl) (dvd (i+1) (by omega)))
    have g : (G i:ℝ) ≤ (mix a (change X) i:ℝ)-mix a (change X) (i+1) := by exact_mod_cast v
    apply (not_lt.mpr u.le)
    unfold drop
    rw [mul_max_of_nonneg _ _ o.qp.le,← mul_div_assoc]
    apply lt_max_of_lt_right
    rw [lt_div_iff₀ (weightPos hb i),one_mul]
    exact (o.rep i).trans_lt (g.trans_lt t)
  rcases dichotomy ha mon with h|h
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

theorem rigid (slow : Tendsto (drop a b) atTop (𝓝 0))
    (low : ¬ Tendsto (scale b) atTop atTop) :
    ∀ᶠ i in atTop, change X i = change X (i+1) ∧ signal b (i+1) < signal b i := by
  exact (alternatives ha o hb lim slow).resolve_right (fun v => low v.2.1)

omit o in
theorem returns (slow : Tendsto (drop a b) atTop (𝓝 0))
    (back : ¬ Tendsto (signal b) atTop atTop)
    (rise : ∃ᶠ i in atTop, signal b i ≤ signal b (i+1)) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨k,Y,g,r,h⟩ := data b hb lim rat
  have t := (alternatives ha h hb lim slow).resolve_right (fun v => back v.2.2)
  exact rise (t.mono fun _ v => not_le.mpr v.2)

omit o in
theorem irrational (slow : Tendsto (drop a b) atTop (𝓝 0))
    (low : ¬ Tendsto (scale b) atTop atTop)
    (rise : ∃ᶠ i in atTop, signal b i ≤ signal b (i+1)) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨k,Y,g,r,h⟩ := data b hb lim rat
  exact rise ((rigid ha h hb lim slow low).mono fun _ v => not_le.mpr v.2)

#print axioms contract
#print axioms dichotomy
#print axioms compare
#print axioms variation
#print axioms alternatives
#print axioms returns
#print axioms rigid
#print axioms irrational
end OriginWeighted263
