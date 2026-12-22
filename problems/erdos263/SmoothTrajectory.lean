import SmoothBlock
import EventLimit

/-! Applying the two-prime covers to decoded numerators and arbitrary
exact trajectories with frequent visits to the covered curvatures. -/
namespace SmoothTrajectory263
open SmoothBlock263 EventRank263 EventLimit263 Filter Topology HistoryDecode263
  ReducedSeries263

def covered (h : ℤ) := ∃ q a b : ℕ, (q = 3 ∨ q = 5 ∨ q = 7) ∧ h = ↑(2^a*q^b : ℕ)

theorem irrational {b : ℕ → ℕ} (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1))
    {l : ℕ} (cov : covered l) (B C : ℤ)
    (eq : ∀ᶠ i in atTop, 2*(num b i:ℤ) = P l B C i) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  obtain ⟨q,a,k,hq,hl⟩ := cov
  have e : l = 2^a*q^k := by exact_mod_cast hl
  subst l
  by_contra rat
  obtain ⟨u,v,g,U,o⟩ := Joint263.necessary b hb lim rat
  have ep : ∀ᶠ i in atTop, 2*(u i:ℤ) = P (2^a*q^k) B C i := by
    filter_upwards [decoded hb lim o,eq] with i hi r
    rwa [← hi.1]
  have up : ∀ᶠ i in atTop, u i ≤ u (i+1) := by
    filter_upwards [ep,(tendsto_add_atTop_nat 1).eventually ep,eventually_ge_atTop B.natAbs]
      with i left right large
    have pos : 1 ≤ ((↑(2^a*q^k:ℕ)):ℤ) := by
      have qp : 0 < q := by omega
      exact_mod_cast (show 0 < 2^a*q^k by positivity)
    unfold P at left right
    rw [Nat.cast_add,Nat.cast_one] at right
    have t : -(i:ℤ) ≤ B := by omega
    nlinarith
  obtain ⟨n,ok⟩ := eventually_atTop.1
    (ep.and (ModularReturn263.stable o (up.mono (by intro i h; omega))))
  obtain ⟨L,ban⟩ := SmoothBlock263.finite hq a k B C
  apply ban b n
  intro i hi _
  obtain ⟨_,x,y⟩ := o.move i
  have z := (o.move (i+1)).2.1
  rw [(ok i hi).2,one_mul] at x y
  rw [(ok (i+1) (by omega)).2,one_mul] at z
  rw [← (ok i hi).1,← (ok (i+1) (by omega)).1,← (ok (i+2) (by omega)).1]
  have w : b i^2*u i + u (i+2) = (b i+b (i+1))*u (i+1) := by
    rw [sq,mul_assoc,x,mul_add,y,add_mul,add_comm (v (i+1)),add_assoc,← z]
  have r : (b i:ℤ)^2*u i + u (i+2) = ((b i:ℤ)+b (i+1))*u (i+1) := by exact_mod_cast w
  linear_combination 2*r

set_option maxHeartbeats 600000 in
theorem frequent {x : ℕ → ℤ} (pos : ∀ i, 0 < x i)
    (esc : Tendsto (fun i => (x i:ℝ)) atTop atTop)
    (ratio : Tendsto (fun i => (x (i+1):ℝ)/x i) atTop (𝓝 1))
    (nz : ∀ᶠ i in atTop, M x i ≠ 0)
    (b : ℕ → ℕ) (step : ∀ᶠ i in atTop,
      (b i:ℤ)^2*x i+x (i+2) = ((b i:ℤ)+b (i+1))*x (i+1))
    (hit : ∃ᶠ i in atTop, covered (x (i+2)-2*x (i+1)+x i)) :
    ∃ᶠ i in atTop, d x (i+1) ≠ d x i := by
  intro no
  simp only [not_not] at no
  obtain ⟨N,ok⟩ := eventually_atTop.1 (nz.and (step.and no))
  obtain ⟨n,hn,q,a,k,hq,h⟩ := frequently_atTop.1 hit N
  let y (i : ℕ) := x (n+i)
  have st : Tendsto (fun i : ℕ => n+i) atTop atTop := by
    simpa only [add_comm n] using tendsto_add_atTop_nat n
  obtain ⟨B,C,p⟩ := quadraticTail (x := y) (fun i => pos _) (esc.comp st)
    (by simpa only [y,Function.comp_def,add_assoc] using ratio.comp st)
    (fun i => by simpa only [M,y,add_assoc] using (ok (n+(i+1)) (by omega)).1)
    (fun i => by simpa only [d,y,add_assoc] using (ok (n+i) (by omega)).2.2)
  have cur : curvature y = ↑(2^a*q^k:ℕ) := by simpa [curvature,y] using h
  rw [cur] at p
  obtain ⟨L,ban⟩ := SmoothBlock263.finite hq a k B C
  apply ban (fun i => b (n+i)) 0
  intro i _ _
  unfold P
  rw [← p,← p,← p]
  unfold y
  simp only [← add_assoc n]
  linear_combination 2*(ok (n+i) (by omega)).2.1

#print axioms irrational
#print axioms frequent
end SmoothTrajectory263
