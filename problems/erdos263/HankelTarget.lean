import SignedSeed

/-! Terminal windows with a nonzero, arithmetically separated determinant. -/
namespace HankelTarget263
open Filter Topology HankelRank263 HankelOrbit263 Triples263 Frontier263
  ReducedSeries263 Seed263

def mass (Y : ℕ → ℕ) (i : ℕ) :=
  Nat.gcd (Y i) (Y (i+1))*Nat.gcd (Y (i+1)) (Y (i+2))*Nat.gcd (Y (i+2)) (Y (i+3))

private theorem triple {a b c x y z : ℕ} (u : a ∣ x) (v : b ∣ y) (w : c ∣ z) :
    ((a*b*c : ℕ):ℤ) ∣ (x:ℤ)*y*z := by
  exact_mod_cast mul_dvd_mul (mul_dvd_mul u v) w

theorem separation {Y b : ℕ → ℕ} {i : ℕ}
    (p : ∀ j, i ≤ j → j ≤ i+2 → pair (b j) (b (j+1)) (Y j) (Y (j+1)) (Y (j+2)))
    (nz : det (lift Y) i ≠ 0) :
    (mass Y i:ℝ) ≤ |det (lift Y) i| := by
  let x : ℤ := Y i
  let y : ℤ := Y (i+1)
  let z : ℤ := Y (i+2)
  let w : ℤ := Y (i+3)
  let t : ℤ := Y (i+4)
  let D := x*z*t-x*w*w-y*y*t+y*w*z+z*y*w-z*z*z
  have a := SignedSeed263.row (p i le_rfl (by omega))
  have b' := SignedSeed263.row (p (i+1) (by omega) (by omega))
  have c := SignedSeed263.row (p (i+2) (by omega) le_rfl)
  have div : (mass Y i:ℤ) ∣ D := by
    have l := Nat.gcd_dvd_left
    have r := Nat.gcd_dvd_right
    exact dvd_sub (dvd_add (dvd_add (dvd_sub (dvd_sub
      (triple (l _ _) (r _ _) c) (triple (l _ _) b' (r _ _)))
      (triple (r _ _) (l _ _) c)) (triple (r _ _) b' (l _ _)))
      (triple a (l _ _) (r _ _))) (triple a (r _ _) (l _ _))
  have cast : det (lift Y) i = (D:ℝ) := by
    unfold det lift D x y z w t
    push_cast
    ring
  rw [cast] at nz ⊢
  have dn : D ≠ 0 := by exact_mod_cast nz
  have h := Nat.le_of_dvd (Int.natAbs_pos.mpr dn) (Int.natAbs_dvd_natAbs.mpr div)
  simpa using (show (↑(mass Y i):ℝ) ≤ ↑D.natAbs by exact_mod_cast h)

def certified (n d L k : ℕ) := ∃ b Y : ℕ → ℕ, (∀ i, 0 < b i) ∧ window b Y n k ∧
  (∀ i ≥ n+L, i ≤ n+k → FiniteTarget263.close b i d) ∧ 3 ≤ k ∧
  let i := n+k-3
  det (lift Y) i ≠ 0 ∧ (mass Y i:ℝ) ≤ |det (lift Y) i|

def empty (n : ℕ) := ∃ d : ℕ, ∀ L : ℕ, ∀ᶠ k in atTop, ¬ certified n d L k

theorem equivalent (n : ℕ) : FiniteTarget263.empty n ↔ empty n := by
  constructor
  · rintro ⟨d,test⟩
    refine ⟨d,fun L => ?_⟩
    filter_upwards [test L] with k no
    rintro ⟨b,Y,hb,w,c,_⟩
    exact no _ (WindowGlue263.mem w) ⟨b,Y,hb,w,rfl,c⟩
  rintro ⟨d,test⟩
  apply (FiniteTarget263.finite n).mpr
  intro b Y hb p lim
  obtain ⟨L,hL⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.mp lim (1/((d:ℝ)+1)) (by positivity))
  obtain ⟨K,hK⟩ := eventually_atTop.1 (test L)
  obtain ⟨i,hi,ne⟩ := frequently_atTop.1 (HankelOrbit263.seed p hb lim) (n+K)
  let k := i+3-n
  apply hK k (by omega)
  refine ⟨b,Y,hb,p k,fun j l _ => hL j (by omega),by omega,?_⟩
  dsimp only
  rw [show n+k-3 = i by omega]
  exact ⟨ne,separation (b := b) (fun j l r => (p k).1.2 j (by omega) (by omega)) ne⟩

theorem target :
    (∀ b : ℕ → ℕ, (∀ i, 0 < b i) → Tendsto (fun i => A i / b i) atTop (𝓝 1) →
      Irrational (∑' i, (1:ℝ) / b i)) ↔ ∀ N : ℕ, ∃ n ≥ N, empty n := by
  simpa only [equivalent] using FiniteTarget263.target

#print axioms separation
#print axioms equivalent
#print axioms target
end HankelTarget263
