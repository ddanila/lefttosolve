import DefectGrowth

/-! Signed local squaring defects and changes of consecutive ratios. -/
namespace Curvature263
open Filter Topology Seed263 ReducedSeries263 DefectLimit263 DefectTower263 FixedPower263
open HankelOrbit263

noncomputable def delta (Y : ℕ → ℕ) (i : ℕ) := rise Y (i+1) - rise Y i

def F (Y : ℕ → ℕ) (i : ℕ) : ℤ :=
  (Y i:ℤ)^2*(2*(Y (i+1):ℤ)*Y (i+3)-(Y (i+2):ℤ)^2) -
    (2*(Y i:ℤ)*Y (i+2)-(Y (i+1):ℤ)^2)^2

noncomputable def charge (Y : ℕ → ℕ) (i : ℕ) :=
  2*rise Y (i+1)*(delta Y (i+1)-delta Y i) - delta Y i^2

theorem identity (Y : ℕ → ℕ) (i : ℕ)
    (a : 0 < Y i) (b : 0 < Y (i+1)) (c : 0 < Y (i+2)) :
    (F Y i:ℝ) = (Y i:ℝ)^2*(Y (i+1):ℝ)^2*charge Y i := by
  unfold F charge delta rise
  push_cast
  field_simp
  ring

theorem telescope (Y : ℕ → ℕ) (i : ℕ) :
    charge Y i + delta Y (i+1)^2 + 2*delta Y i^2 =
    (rise Y (i+2)^2-rise Y (i+1)^2) - (rise Y (i+1)^2-rise Y i^2) := by
  unfold charge delta
  ring

theorem third (x d e h : ℤ) :
    let y := x+d
    let z := x+2*d+e
    let w := x+3*d+3*e+h
    x^2*(2*y*w-z^2)-(2*x*z-y^2)^2 =
      2*x^2*y*h-6*x^2*d*e-5*x^2*e^2+4*x*d^3+4*x*e*d^2-d^4 := by
  dsimp
  ring

variable {b Y : ℕ → ℕ} {n : ℕ} (p : path b Y n)
include p

theorem link {i : ℕ} (l : n ≤ i) (a : 2 ≤ i) :
    T b Y i 1 0 = 16*F Y i := by
  rw [T,T,T,E,E,defect p l a 1,defect p l a 0]
  simp only [add_sub_cancel_left,weight,Nat.add_zero, F]
  push_cast
  ring

theorem nonzero {i : ℕ} (l : n ≤ i) (a : 2 ≤ i) : F Y i ≠ 0 := by
  have t := lower p l a 1 0
  have x := ((p (i+1)).1.2 i l (by omega)).1
  have g : 0 < HalfHistory263.content Y i := Nat.gcd_pos_of_pos_left _ x
  intro e
  rw [link p l a,e,mul_zero,Int.natAbs_zero] at t
  have q : 0 < B Y i 0 := by
    simp only [B,weight,Nat.add_zero]
    positivity
  exact (not_le_of_gt (pow_pos q _)) t

theorem jumps (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (d : ℝ) : ∃ᶠ i in atTop, lift Y i + d < lift Y (i+1) := by
  obtain ⟨u,v,g,U,o⟩ := Joint263.necessary b hb lim (Seed263.rational p hb lim)
  obtain ⟨M,ok⟩ := eventually_atTop.1 (pairs o hb lim)
  let N := max n M
  let c := lift Y N/lift (X g u) N
  have yp : 0 < Y N := ((p (N+1)).1.2 N (le_max_left _ _) (by omega)).1
  have pos (i : ℕ) : 0 < lift (X g u) i := by unfold lift; exact_mod_cast xp o i
  have cp : 0 < c := div_pos (by unfold lift; exact_mod_cast yp) (pos N)
  have scale (i : ℕ) (l : N ≤ i) : lift Y i = c*lift (X g u) i := by
    induction i,l using Nat.le_induction with
    | base => exact (div_mul_cancel₀ _ (pos N).ne').symm
    | succ i le ih =>
      have e := Triples263.unique _ _ _ _ _ _ _ _ ((p (i+1)).1.2 i ((le_max_left _ _).trans le) (by omega))
        (ok i ((le_max_right _ _).trans le))
      have w : lift Y i * lift (X g u) (i+1) = lift (X g u) i * lift Y (i+1) := by
        unfold lift
        exact_mod_cast e
      rw [ih] at w
      apply mul_left_cancel₀ (pos i).ne'
      linear_combination -w
  apply frequently_atTop.2
  intro m
  obtain ⟨i,hi,t⟩ := frequently_atTop.1 (jump o (d/c)) (max m N)
  refine ⟨i,by omega,?_⟩
  rw [scale i (by omega),scale (i+1) (by omega)]
  have w := (div_lt_iff₀ cp).mp (show d/c < lift (X g u) (i+1) - lift (X g u) i by linarith)
  linarith

#print axioms identity
#print axioms telescope
#print axioms third
#print axioms link
#print axioms nonzero
#print axioms jumps
end Curvature263
