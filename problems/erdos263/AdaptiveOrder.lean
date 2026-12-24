import AdaptiveWeighted

/-! Small upward steps force polynomial tails, at any fixed order. -/
namespace AdaptiveOrder263
open Filter Topology ReducedSeries263 Orbit263 OriginSignal263
open AdaptiveWeighted263 (diff dichotomy)
open OriginScale263 (span)

theorem negative {f : ℕ → ℤ} (h : ∀ᶠ i in atTop, span f 1 i < 0) :
    ∀ᶠ i in atTop, f i < 0 := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  have fall (j : ℕ) (mj : m ≤ j) : f j + j ≤ f m + m := by
    induction j,mj using Nat.le_induction with
    | base => exact le_rfl
    | succ i mi ih =>
      have t := hm i mi
      unfold span at t
      omega
  filter_upwards [eventually_ge_atTop (m+(f m).natAbs+1)] with i hi
  have := fall i (by omega)
  omega

theorem descend (f : ℕ → ℤ) (r : ℕ) (h : ∀ᶠ i in atTop, diff f 1 r i < 0) :
    ∀ᶠ i in atTop, f i < 0 := by
  induction r with
  | zero => exact h
  | succ r ih => exact ih (negative h)

noncomputable def delta (v : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => v
  | r+1 => fun i => delta v r (i+1)-delta v r i

theorem errors (f : ℕ → ℤ) (v : ℕ → ℝ) (q : ℕ)
    (e : Tendsto (fun i => (f i:ℝ)-q*v i) atTop (𝓝 0)) (r : ℕ) :
    Tendsto (fun i => (diff f 1 r i:ℝ)-q*delta v r i) atTop (𝓝 0) := by
  induction r with
  | zero => exact e
  | succ r ih =>
    have t := (ih.comp (tendsto_add_atTop_nat 1)).sub ih
    rw [sub_zero] at t
    apply t.congr'
    filter_upwards with i
    simp only [Function.comp_apply,diff,delta,span,Int.cast_sub]
    ring

noncomputable def rise (b : ℕ → ℕ) (w : ℕ → ℤ) (r i : ℕ) :=
  max 0 ((delta (signal b) (r+1) i + w i * delta (signal b) (r+1) (i+1))/repetition b i)

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))

include o in
theorem divides (r i j : ℕ) (ij : i ≤ j) : (G i:ℤ) ∣ diff (change X) 1 r j := by
  induction r generalizing j with
  | zero => exact OriginScale263.dividesLater o i j ij
  | succ r ih => exact dvd_sub (ih (j+1) (by omega)) (ih j ij)

include o hb in
theorem polynomial {w : ℕ → ℤ} {B : ℤ} (hw : ∀ i, 2 ≤ w i ∧ w i ≤ B)
    (r : ℕ) (slow : Tendsto (rise b w r) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, diff (change X) 1 (r+1) i = 0 := by
  let h := diff (change X) 1 r
  let y := diff (change X) 1 (r+1)
  let v := delta (signal b) (r+1)
  have ep : (0:ℝ) < B+1 := by exact_mod_cast (show (0:ℤ) < B+1 by have := hw 0; omega)
  let ε : ℝ := 1/(4*(B+1:ℝ))
  have pos : 0 < ε := by unfold ε; positivity
  have err : ∀ᶠ i in atTop, (y i:ℝ)-q*v i < ε :=
    (errors _ _ _ (error o hb) (r+1)).eventually (gt_mem_nhds pos)
  have small := slow.const_mul (q:ℝ)
  rw [mul_zero] at small
  have mon : ∀ᶠ i in atTop, 2 ≤ w i ∧
      OriginWeighted263.mix (w i) (fun j => -h j) i ≤
      OriginWeighted263.mix (w i) (fun j => -h j) (i+1) := by
    filter_upwards [err,(tendsto_add_atTop_nat 1).eventually err,
      small.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with i a c u
    refine ⟨(hw i).1,?_⟩
    have d := dvd_add (divides o (r+1) i i le_rfl)
      (dvd_mul_of_dvd_left (divides o (r+1) i (i+1) (by omega)) (w i))
    have z : y i+y (i+1)*w i ≤ 0 := by
      by_contra! p
      have g : (G i:ℝ) ≤ (y i:ℝ)+y (i+1)*w i := by exact_mod_cast Int.le_of_dvd p d
      have wc : (0:ℝ) ≤ w i := by exact_mod_cast (show (0:ℤ) ≤ w i by have := hw i; omega)
      have wb : (w i:ℝ) ≤ B := by exact_mod_cast (hw i).2
      have ex : ε*(B+1:ℝ) = 1/4 := by unfold ε; field_simp
      have e : (q:ℝ)*(v i+w i*v (i+1)) < (1/2)*repetition b i := by
        apply (div_lt_iff₀ (weightPos hb i)).mp
        rw [mul_div_assoc]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right _ _) o.qp.le) u
      change (y (i+1):ℝ)-q*v (i+1) < ε at c
      linarith [mul_le_mul_of_nonneg_left c.le wc,mul_le_mul_of_nonneg_left wb pos.le,
        o.rep i,OriginGrid263.one hb i]
    change h (i+1)-h i+(h (i+1+1)-h (i+1))*w i ≤ 0 at z
    unfold OriginWeighted263.mix
    linarith
  rcases dichotomy mon with f|top
  · filter_upwards [f] with i m
    change h (i+1)-h i = 0
    omega
  · have neg : ∀ᶠ i in atTop, h i < 0 := by
      filter_upwards [top.eventually (eventually_ge_atTop 1)] with i l
      change (1:ℤ) ≤ -h i at l
      omega
    have t := descend (change X) r neg
    have z := descend (fun i => (X i:ℤ)) 3 t
    obtain ⟨i,hi⟩ := z.exists
    exact (not_lt.mpr (Int.natCast_nonneg _) hi).elim

include o hb in
theorem grid {w : ℕ → ℤ} {B : ℤ} (hw : ∀ i, 2 ≤ w i ∧ w i ≤ B)
    (r : ℕ) (slow : Tendsto (rise b w r) atTop (𝓝 0)) :
    ∃ z : ℤ, Tendsto (delta (signal b) r) atTop (𝓝 ((z:ℝ)/q)) := by
  let h := diff (change X) 1 r
  obtain ⟨m,hm⟩ := eventually_atTop.1 (polynomial o hb hw r slow)
  have fixed : ∀ᶠ i in atTop, h i = h m := by
    filter_upwards [eventually_ge_atTop m] with i l
    induction i,l using Nat.le_induction with
    | base => rfl
    | succ i l ih =>
      have t := hm i l
      change h (i+1)-h i = 0 at t
      omega
  refine ⟨h m,?_⟩
  have t := ((errors _ _ _ (error o hb) r).const_sub (h m:ℝ)).div_const (q:ℝ)
  rw [sub_zero] at t
  apply t.congr'
  filter_upwards [fixed] with i e
  change ((h m:ℝ)-((h i:ℝ)-q*delta (signal b) r i))/q = _
  rw [e,sub_sub_cancel,mul_div_cancel_left₀ _ o.qp.ne']

include hb lim in
theorem irrational {w : ℕ → ℤ} {B : ℤ} (hw : ∀ i, 2 ≤ w i ∧ w i ≤ B)
    (r : ℕ) (slow : Tendsto (rise b w r) atTop (𝓝 0))
    (no : ∀ a : ℝ, ¬ Tendsto (delta (signal b) r) atTop (𝓝 a)) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨k,Y,g,t,h⟩ := data b hb lim rat
  obtain ⟨z,l⟩ := grid h hb hw r slow
  exact no _ l

#print axioms negative
#print axioms descend
#print axioms errors
#print axioms divides
#print axioms polynomial
#print axioms grid
#print axioms irrational
end AdaptiveOrder263
