import PairSieve
import PairRise

/-! Any nonzero chain in the eventual small boxes must have nonrecurrent partial sums. -/
namespace PairDrift263
open Filter Finset Topology Joint263 PrefixScale263 ReducedSeries263 PrefixTrap263 ErrorPair263

variable {b : ℕ → ℕ} (hb : ∀ i, 0 < b i)
  (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1))
include hb lim

theorem parallel {e f : ℕ → ℤ} (he : ∀ᶠ i in atTop, fits b 1 e i)
    (hf : ∀ᶠ i in atTop, fits b 1 f i) :
    ∀ᶠ i in atTop, e i*f (i+1) = e (i+1)*f i := by
  filter_upwards [he,hf,PairSieve263.thin hb lim 2] with i h j thin
  have cp : (cancel b i:ℤ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_mul_pos_right (show 0 < cancel b i * D b (i+1) by
      rw [(update hb i).1]; exact Nat.mul_pos (hb i) (reduced hb i).1)).ne'
  obtain ⟨a,c⟩ := PairSieve263.radius (hb i) h.2.2.2
  obtain ⟨r,s⟩ := PairSieve263.radius (hb i) j.2.2.2
  have bound : 2*((D b i / b i:ℕ):ℤ)^2 < D b i := by exact_mod_cast thin
  have eq := collinear h.2.2.1 j.2.2.1 (by
    apply lt_of_le_of_lt (abs_sub _ _) _
    rw [abs_mul (e i),abs_mul _ (f i)]
    apply lt_of_le_of_lt (add_le_add (mul_le_mul a s (abs_nonneg _) (by positivity))
      (mul_le_mul c r (abs_nonneg _) (by positivity))) _
    rwa [← two_mul,← pow_two])
  apply mul_left_cancel₀ cp
  linear_combination eq

omit hb lim in
theorem proportional {e f : ℕ → ℤ} {N : ℕ}
    (h : ∀ i ≥ N, e i ≠ 0 ∧ e i*f (i+1) = e (i+1)*f i) (i : ℕ) (hi : N ≤ i) :
    e N*f i = e i*f N := by
  induction i,hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    apply mul_left_cancel₀ (h i hi).1
    linear_combination e N*(h i hi).2 + e (i+1)*ih

theorem irrational (f : ℕ → ℤ) (hf : ∀ᶠ i in atTop, fits b 1 f i)
    (C : ℤ) (returns : ∃ᶠ i in atTop, ∑ j ∈ range i, f j = C) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨u,v,g,U,o⟩ := Joint263.necessary b hb lim rat
  let e := err b (v 0)
  let J := guess b (v 0)
  have both := displacement hb lim o
  have he : ∀ᶠ i in atTop, fits b 1 e i := by
    filter_upwards [both,(tendsto_add_atTop_nat 1).eventually both,pair hb lim o,tinyPair hb lim o 1]
      with i a c m s
    exact ⟨a.1,c.1,m.1,s⟩
  have ev : ∀ᶠ i in atTop, (e i ≠ 0 ∧ e i*f (i+1) = e (i+1)*f i) ∧
      f i ≠ 0 ∧ (J (i+1):ℤ)-J i ≤ e i := by
    filter_upwards [he,hf,parallel hb lim he hf,PairRise263.gain hb lim o] with i a c p t
    refine ⟨⟨a.1,p⟩,c.1,?_⟩
    unfold e
    rw [t]
    have cp := Nat.pos_of_mul_pos_right (show 0 < cancel b i * D b (i+1) by
      rw [(update hb i).1]; exact Nat.mul_pos (hb i) (reduced hb i).1)
    exact sub_le_sub (by exact_mod_cast Nat.le_mul_of_pos_left (J (i+1)) cp) le_rfl
  obtain ⟨M,hM⟩ := eventually_atTop.1 ev
  obtain ⟨N,hN,low⟩ := (returns.and_eventually (eventually_ge_atTop M)).exists
  have step (i : ℕ) (hi : N ≤ i) := hM i (low.trans hi)
  have prop := proportional (e := e) (f := f) (N := N) (fun i hi => (step i hi).1)
  have facts (i : ℕ) (hi : N ≤ i) :
      e N*((∑ j ∈ range i, f j)-C) = ((∑ j ∈ range i, e j)-(∑ j ∈ range N, e j))*f N ∧
      (J i:ℤ)-J N ≤ (∑ j ∈ range i, e j)-(∑ j ∈ range N, e j) := by
    induction i,hi using Nat.le_induction with
    | base => simp [hN]
    | succ i hi ih =>
      rw [sum_range_succ,sum_range_succ]
      constructor
      · linear_combination ih.1 + prop i hi
      linarith [ih.2,(step i hi).2.2]
  apply returns
  filter_upwards [eventually_ge_atTop N,
    (PairRise263.escape hb lim o).eventually (eventually_gt_atTop (J N))] with i hi big
  intro eq
  obtain ⟨t,s⟩ := facts i hi
  rw [eq,sub_self,mul_zero] at t
  have zero := (mul_eq_zero.mp t.symm).resolve_right (step N le_rfl).2.1
  change J N < J i at big
  omega

#print axioms parallel
#print axioms proportional
#print axioms irrational
end PairDrift263
