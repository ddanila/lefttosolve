import StrideArithmetic

/-! A necessary period of the actual denominators at every large retained prime. -/
namespace StridePeriod263
open OriginCancellation263 (stride modulus transport)
open Filter Topology Finset ReducedSeries263 Orbit263 OriginSignal263 OriginGrid263
open AdaptiveWeighted263 OriginScale263 MovingOrder263 StrideSwitch263

theorem period (X : ℕ → ℕ) {s r m : ℕ}
    (tail : ∀ i ≥ m, diff (fun t => (X t:ℤ)) s r i = 0)
    (p : ℕ) [Fact p.Prime] (a : ℕ) (large : r ≤ p^a) (i : ℕ) (mi : m ≤ i) :
    (X i:ZMod p) = (X (i+p^a*s):ZMod p) := by
  let g := fun t => (X t:ℤ)
  have zero (n : ℕ) (l : r ≤ n) : ∀ j ≥ m, diff g s n j = 0 := by
    induction n,l using Nat.le_induction with
    | base => exact tail
    | succ n _ ih =>
      intro j hj
      rw [diff,span,ih _ (by omega),ih j hj,sub_zero]
  have z (n j : ℕ) : mixed g (List.replicate n s) j = (-1:ℤ)^n * diff g s n j := by
    induction n generalizing j with
    | zero => simp [mixed,diff]
    | succ n ih =>
      rw [List.replicate_succ,mixed,diff,span,ih,ih,pow_succ]
      ring
  have t := CriticalPrime263.collapse p a s i g
  rw [z,zero _ large i mi,mul_zero,Int.cast_zero] at t
  simpa [g] using sub_eq_zero.mp t.symm

def Periodic (b : ℕ → ℕ) (s : ℕ) : Prop :=
  ∃ M, ∀ i ≥ M, ∀ p : ℕ, ∀ [Fact p.Prime], M < p → p ∣ P b i →
    ∀ a : ℕ, 1 ≤ a → (b i:ZMod p) = (b (i+p^a*s):ZMod p) ∧
      (stride b i (i+p^a*s):ZMod p) = 1

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))

include o hb lim

theorem required {s : ℕ} (sp : 0 < s) (h : Tail X s) : Periodic b s := by
  obtain ⟨r,m,t⟩ := h
  refine ⟨m+r+X m,?_⟩
  intro i hi p hp pl dv a ap
  have big : p ≤ p^a := by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos ap
  have u := period X t p a (by omega) i (by omega)
  have v := period X t p a (by omega) (i+1) (by omega)
  have nz : (X i:ZMod p) ≠ 0 := by
    intro hit
    have d := CubicPrime263.persist o hb lim dv hit
    have back (j : ℕ) (mj : m ≤ j) : p ∣ X j := by
      generalize e : i-j = n
      induction n using Nat.strong_induction_on generalizing j with
      | h n ih =>
        by_cases ij : i ≤ j
        · exact (ZMod.natCast_eq_zero_iff _ _).mp (d j ij)
        apply StrideArithmetic263.back X s r j p sp
        · intro k l
          exact ih (i-k) (by omega) k (by omega) rfl
        · rw [t j mj]
          exact dvd_zero _
    exact (Nat.le_of_dvd (OriginPath263.pos o hb m) (back m le_rfl)).not_gt (by omega)
  have rel (j : ℕ) (l : i ≤ j) : (b j:ZMod p)*X j = X (j+1) := by
    have d : p ∣ P b j := dv.trans (prod_dvd_prod_of_subset _ _ b (range_mono l))
    have e := OriginFloor263.origin o j
    rw [OriginFloor263.exactOrigin o hb lim] at e
    change (b j:ℤ)*X j-X (j+1) = q*(P b j:ℤ) at e
    have f := congrArg (Int.cast : ℤ → ZMod p) e
    push_cast at f
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr d,mul_zero] at f
    exact sub_eq_zero.mp f
  constructor
  · apply mul_right_cancel₀ nz
    rw [rel i le_rfl,u,rel _ (by omega),v,show i+1+p^a*s = i+p^a*s+1 by omega]
  · have d : (p:ℤ) ∣ modulus b q i := by
      unfold modulus
      rw [← Nat.cast_prod]
      exact dvd_mul_of_dvd_right (by exact_mod_cast dv) _
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (d.trans (transport o hb lim i (i+p^a*s) (by omega)))
    push_cast at z
    apply mul_right_cancel₀ nz
    rw [one_mul,sub_eq_zero.mp z]
    exact u.symm

omit o in
theorem irrational (sw : Covered b) (bad : ¬ Periodic b 2 ∧ ¬ Periodic b 3) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨k,Y,g,t,h⟩ := data b hb lim rat
  rcases eitherTail h hb lim sw with x|x
  · exact bad.1 (required h hb lim (by decide) x)
  · exact bad.2 (required h hb lim (by decide) x)

omit o in
theorem coprime (sw : Covered b) (two : Returns b 2) (three : Returns b 3)
    (bad : ¬ Periodic b 1) : Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨k,Y,g,t,h⟩ := data b hb lim rat
  exact bad (required h hb lim (by decide) (polynomial h hb lim sw two three))

#print axioms period
#print axioms required
#print axioms irrational
#print axioms coprime
end StridePeriod263
