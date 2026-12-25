import FiniteOscillation

/-! Local prime tests for a common oscillation window, before any tail recurrence. -/
namespace FiniteArithmetic263
open FiniteOscillation263 FiniteScales263
open OriginCancellation263 (stride modulus transport)
open Filter Topology Finset ReducedSeries263 Orbit263 OriginSignal263 OriginGrid263
open AdaptiveWeighted263 OriginScale263 MovingOrder263 StrideSwitch263

theorem localPeriod (X : ℕ → ℕ) {s r i : ℕ} (p : ℕ) [Fact p.Prime] (a : ℕ)
    (large : r ≤ p^a) (zeroes : ∀ j, i ≤ j → j ≤ i+(p^a-r)*s →
      diff (fun t => (X t:ℤ)) s r j = 0) :
    (X i:ZMod p) = (X (i+p^a*s):ZMod p) := by
  let g := fun t => (X t:ℤ)
  have zero (n : ℕ) (l : r ≤ n) (u : n ≤ p^a) :
      ∀ j ≥ i, j ≤ i+(p^a-n)*s → diff g s n j = 0 := by
    induction n,l using Nat.le_induction with
    | base => exact zeroes
    | succ n _ ih =>
      intro j hj lim
      have e : (p^a-n)*s = (p^a-(n+1))*s+s := by
        rw [show p^a-n=p^a-(n+1)+1 by omega,add_mul,one_mul]
      rw [diff,span,ih (by omega) _ (by omega) (by omega),
        ih (by omega) j hj (by omega),sub_zero]
  have z (n j : ℕ) : mixed g (List.replicate n s) j = (-1:ℤ)^n * diff g s n j := by
    induction n generalizing j with
    | zero => simp [mixed,diff]
    | succ n ih =>
      rw [List.replicate_succ,mixed,diff,span,ih,ih,pow_succ]
      ring
  have t := CriticalPrime263.collapse p a s i g
  rw [z,zero _ large le_rfl i le_rfl (by omega),mul_zero,Int.cast_zero] at t
  simpa [g] using sub_eq_zero.mp t.symm

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))

include o hb lim

theorem productTest {s i W n : ℕ} (p : ℕ) [Fact p.Prime] (a : ℕ)
    (large : 2*n ≤ p^a) (lo : 8*(W*n) ≤ i) (hi : i+(p^a-2*n)*s ≤ 12*(W*n)+10*W)
    (dv : p ∣ P b i) (unit : ¬ p ∣ X i)
    (flat : Flat (fun t => (X t:ℤ)) W n s) :
    (stride b i (i+p^a*s):ZMod p) = 1 := by
  have nz : (X i:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp unit
  have u := localPeriod X (i := i) (s := s) p a large
    (fun j l h => flat j (lo.trans l) (h.trans hi))
  have d : (p:ℤ) ∣ modulus b q i := by
    unfold modulus
    rw [← Nat.cast_prod]
    exact dvd_mul_of_dvd_right (by exact_mod_cast dv) _
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (d.trans (transport o hb lim i (i+p^a*s) (by omega)))
  push_cast at z
  apply mul_right_cancel₀ nz
  rw [one_mul,sub_eq_zero.mp z]
  exact u.symm

theorem shared (W : ℕ) : ∀ᶠ n in atTop, ∀ j, 8*(W*n) ≤ j → j ≤ 12*(W*n)+10*W →
    ∀ p : ℕ, p ∣ P b j → ¬ p ∣ X j → p ∣ X (j+1) →
    ∀ s, 0 < s → s ≤ W → ∃ i, i+s*(7*n)=j ∧ n ≤ i ∧
      i+s*(14*n) ≤ 22*(W*n)+10*W ∧ Rich (fun t => (X (i+s*t):ℤ)) n := by
  filter_upwards [window o hb lim W] with n h
  intro j lo hi p dv unit hit s sp sw
  apply h s sp sw j lo hi
  intro z
  apply unit (StrideArithmetic263.back X s (2*n) j p sp ?_ (by rw [z]; exact dvd_zero _))
  intro t l
  exact (ZMod.natCast_eq_zero_iff _ _).mp (CubicPrime263.persist o hb lim (n := j+1)
    (dv.trans (prod_dvd_prod_of_subset _ _ b (range_mono (Nat.le_succ _))))
    ((ZMod.natCast_eq_zero_iff _ _).mpr hit) t l)

#print axioms localPeriod
#print axioms productTest
#print axioms shared
end FiniteArithmetic263
