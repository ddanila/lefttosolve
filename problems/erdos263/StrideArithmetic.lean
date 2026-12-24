import StrideSwitch
import CubicPrime

/-! Local arithmetic obstructions need less coverage than propagation of a recurrence. -/
namespace StrideArithmetic263
open Filter Topology Finset ReducedSeries263 Orbit263 OriginSignal263 OriginGrid263
open AdaptiveWeighted263 OriginScale263 MovingOrder263 StrideOperators263 StrideSwitch263

def SparseCover (b : ℕ → ℕ) : Prop :=
  ∀ k, ∀ᶠ j in atTop, ∃ n, 22*n ≤ j ∧ j ≤ 31*n+35 ∧ (Good b k n 2 ∨ Good b k n 3)

theorem sparse {b : ℕ → ℕ} (sw : Covered b) : SparseCover b := by
  intro k
  obtain ⟨N,h⟩ := eventually_atTop.1 (sw k)
  filter_upwards [eventually_ge_atTop (22*N)] with j hj
  obtain ⟨m,l,r,u⟩ := h (j/22) (by omega)
  exact ⟨m,by omega,by omega,u⟩

theorem back (X : ℕ → ℕ) (s r j p : ℕ) (sp : 0 < s)
    (late : ∀ t > j, p ∣ X t)
    (z : (p:ℤ) ∣ diff (fun t => (X t:ℤ)) s r j) : p ∣ X j := by
  have d (k t : ℕ) (l : j < t) : (p:ℤ) ∣ diff (fun t => (X t:ℤ)) s k t := by
    induction k generalizing t with
    | zero => rw [diff]; exact_mod_cast late t l
    | succ k ih => rw [diff,span]; exact dvd_sub (ih _ (by omega)) (ih _ l)
  induction r with
  | zero => rw [diff] at z; exact_mod_cast z
  | succ r ih =>
    rw [diff,span] at z
    apply ih
    simpa using dvd_sub (d r (j+s) (by omega)) z

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))

include o hb lim

theorem necessary : ∀ᶠ n in atTop, ∀ j, 22*n ≤ j → j ≤ 31*n+35 →
    (Good b (2*q) n 2 ∨ Good b (2*q) n 3) →
    ∀ p : ℕ, (∀ t > j, p ∣ X t) → p ∣ X j := by
  filter_upwards [localZero o hb lim] with n z
  intro j lo hi u p late
  rcases u with h|h
  · apply back X 2 (2*n) j p (by decide) late
    rw [z 2 (Or.inl rfl) h j lo (by omega)]
    exact dvd_zero _
  · apply back X 3 (2*n) j p (by decide) late
    rw [z 3 (Or.inr rfl) h j lo (by omega)]
    exact dvd_zero _

theorem joint : ∀ᶠ n in atTop, ∀ j, 22*n ≤ j → j ≤ 31*n+35 →
    ∀ p : ℕ, p ∣ P b j → ¬ p ∣ X j → p ∣ X (j+1) →
    ¬ Good b (2*q) n 2 ∧ ¬ Good b (2*q) n 3 := by
  filter_upwards [necessary o hb lim] with n h
  intro j lo hi p dv unit hit
  apply not_or.mp
  intro u
  apply unit (h j lo hi u p ?_)
  intro t l
  exact (ZMod.natCast_eq_zero_iff _ _).mp (CubicPrime263.persist o hb lim (n := j+1)
    (dv.trans (prod_dvd_prod_of_subset _ _ b (range_mono (Nat.le_succ _))))
    ((ZMod.natCast_eq_zero_iff _ _).mpr hit) t l)

theorem bounded (sw : SparseCover b) : ∃ B : ℝ, ∀ i, repetition b i ≤ B := by
  obtain ⟨N,h⟩ := eventually_atTop.1 (necessary o hb lim)
  obtain ⟨M,w⟩ := eventually_atTop.1 (sw (2*q))
  let a := M+31*N+36
  have all (i j : ℕ) (l : a ≤ j) : G i ∣ X j := by
    generalize e : i-j = d
    induction d using Nat.strong_induction_on generalizing j with
    | h d ih =>
      by_cases ji : i ≤ j
      · exact o.dv i j ji
      obtain ⟨n,u,v,c⟩ := w j (by unfold a at l; omega)
      apply h n (by unfold a at l; omega) j u v c
      intro t lt
      exact ih (i-t) (by omega) t (by omega) rfl
  refine ⟨X a,fun i => (o.rep i).trans ?_⟩
  exact_mod_cast Nat.le_of_dvd (OriginPath263.pos o hb a) (all i a le_rfl)

omit o in
theorem repeats (sw : SparseCover b) (growth : ∀ B : ℝ, ∃ i, B < repetition b i) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨k,Y,g,t,h⟩ := data b hb lim rat
  obtain ⟨B,hB⟩ := bounded h hb lim sw
  obtain ⟨i,l⟩ := growth B
  exact l.not_ge (hB i)

#print axioms sparse
#print axioms back
#print axioms necessary
#print axioms joint
#print axioms bounded
#print axioms repeats
end StrideArithmetic263
