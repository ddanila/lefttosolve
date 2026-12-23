import CoverEval
import EventLimit

/-! Algebraic components of the genus-two argument. The global curve sieve
and p-adic height comparison are external to these Lean statements. -/
namespace GenusReduction263
open Filter Topology EventRank263 EventLimit263 CoverEval263

def cubic (u : ℚ) := u^3-48*u+16

theorem minus {v w t : ℚ} (nz : w ≠ 0)
    (a : v*w = -1-4*t) (b : v^2+(1+t^2)*w^2 = 2+t^2+16*t) :
    (((16+w^4-w^2)*t+(4-8*w^2))/w)^2 = cubic (1-w^2) := by
  unfold cubic
  rw [div_pow,div_eq_iff (pow_ne_zero _ nz)]
  linear_combination (16+w^4-w^2)*(w^2*b - (v*w-1-4*t)*a)

theorem plus {v w t : ℚ} (nz : v ≠ 0)
    (a : v*w = -1+8*t) (b : (1-t^2)*v^2+w^2 = 2-t^2-8*t) :
    (((64+v^2-v^4)*t+(4*v^2-8))/v)^2 = cubic (v^2-1) := by
  unfold cubic
  rw [div_pow,div_eq_iff (pow_ne_zero _ nz)]
  linear_combination (64+v^2-v^4)*(v^2*b - (v*w-1+8*t)*a)

theorem reciprocal {a b c d r y : ℚ} (nz : r ≠ 0)
    (h : y^2 = a*r^6+b*r^4+c*r^2+d) :
    (d*y/r^3)^2 = (d/r^2)^3+c*(d/r^2)^2+b*d*(d/r^2)+a*d^2 := by
  field_simp
  linear_combination d^2*h

def fails (p num den t j : ℕ) : Prop :=
  den%p ≠ 0 ∧ (num+4*(t+j)^2*(p-1)*den)%p = 0 ∧
  reject p ((1+p-(num*den^(p-2))%p)%p) t j = true

theorem samples :
    fails 11 5 4 5 5 ∧
    fails 11 10 63 5 5 ∧
    fails 19 64 63 18 4 ∧
    fails 11 676 675 5 5 ∧
    fails 19 37249 36225 1 6 := by unfold fails; decide +kernel

theorem changes {x : ℕ → ℤ} (pos : ∀ i, 0 < x i)
    (esc : Tendsto (fun i => (x i:ℝ)) atTop atTop)
    (ratio : Tendsto (fun i => (x (i+1):ℝ)/x i) atTop (𝓝 1))
    (nz : ∀ᶠ i in atTop, M x i ≠ 0)
    (ban : ∀ n : ℕ, ∀ A B C : ℤ, ¬ ∀ i : ℕ, 2*x (n+i) = A*i^2+B*i+C) :
    ∃ᶠ i in atTop, d x (i+1) ≠ d x i := by
  intro no
  simp only [not_not] at no
  obtain ⟨n,ok⟩ := eventually_atTop.1 (nz.and no)
  let y (i : ℕ) := x (n+i)
  have st : Tendsto (fun i : ℕ => n+i) atTop atTop := by
    simpa only [add_comm n] using tendsto_add_atTop_nat n
  obtain ⟨B,C,p⟩ := quadraticTail (x := y) (fun i => pos _) (esc.comp st)
    (by simpa only [y,Function.comp_def,add_assoc] using ratio.comp st)
    (fun i => by simpa only [M,y,add_assoc] using (ok (n+(i+1)) (by omega)).1)
    (fun i => by simpa only [d,y,add_assoc] using (ok (n+i) (by omega)).2)
  exact ban n _ B C p

#print axioms minus
#print axioms plus
#print axioms reciprocal
#print axioms samples
#print axioms changes
end GenusReduction263
