import EventRank
import DyadicCover

/-! A constant determinant tail at ratio one is exactly quadratic.
The theorem may be applied after shifting the start of the tail. -/
namespace EventLimit263
open EventRank263 Filter Topology DyadicCover263

lemma shape {x : ℕ → ℝ} (pos : ∀ i, 0 < x i)
    (esc : Tendsto x atTop atTop)
    (ratio : Tendsto (fun i => x (i+1)/x i) atTop (𝓝 1))
    (a b c : ℝ) (nz : c ≠ 0)
    (rec : ∀ i, c*(x (i+3)-x i) = a*x (i+1)+b*x (i+2)) :
    ∀ i, x (i+2)-2*x (i+1)+x i = x 2-2*x 1+x 0 := by
  have two := (ratio.comp (tendsto_add_atTop_nat 1)).mul ratio
  have three := (ratio.comp (tendsto_add_atTop_nat 2)).mul two
  have eq : c*(1*(1*1)-1) = a*1+b*(1*1) := by
    apply tendsto_nhds_unique ((three.sub_const 1).const_mul c)
    refine ((ratio.const_mul a).add (two.const_mul b)).congr' ?_
    filter_upwards with i
    simp only [Function.comp_apply]
    have := (pos i).ne'
    have := (pos (i+1)).ne'
    have := (pos (i+2)).ne'
    field_simp
    linear_combination -rec i
  have ab : a = -b := by linarith
  let D := c*x 2+(c-b)*x 1+c*x 0
  have fixed (i : ℕ) : c*x (i+2)+(c-b)*x (i+1)+c*x i = D := by
    induction i with
    | zero => rfl
    | succ i ih => linear_combination rec i + ih + x (i+1)*ab
  have q : c*(1*1)+(c-b)*1+c = 0 := by
    apply tendsto_nhds_unique (((two.const_mul c).add
      (ratio.const_mul (c-b))).add_const c)
    refine (tendsto_const_nhds.div_atTop esc (a := D)).congr' ?_
    filter_upwards with i
    simp only [Function.comp_apply]
    rw [← fixed i]
    have := (pos i).ne'
    have := (pos (i+1)).ne'
    field_simp
  intro i
  apply mul_left_cancel₀ nz
  unfold D at fixed
  linear_combination fixed i - (x (i+1)-x 1)*q

variable {x : ℕ → ℤ}

def curvature (x : ℕ → ℤ) := x 2-2*x 1+x 0

theorem quadraticTail (pos : ∀ i, 0 < x i)
    (esc : Tendsto (fun i => (x i:ℝ)) atTop atTop)
    (ratio : Tendsto (fun i => (x (i+1):ℝ)/x i) atTop (𝓝 1))
    (nz : ∀ i, M x (i+1) ≠ 0)
    (const : ∀ i, d x (i+1) = d x i) :
    ∃ B C : ℤ, ∀ i : ℕ, 2*x i = curvature x*i^2+B*i+C := by
  let a := F x 0*x 3 - F x 1*x 2
  let b := x 1*F x 1 - x 2*F x 0
  have r (i : ℕ) : (M x 1:ℝ)*((x (i+3):ℝ)-x i) = (a:ℝ)*x (i+1)+(b:ℝ)*x (i+2) := by
    unfold a b
    have e := rigid (L := i) (fun j _ => nz j) (fun j _ => const j) i (by omega)
    unfold F at *
    exact_mod_cast e
  have diff (i : ℕ) : x (i+2)-2*x (i+1)+x i = curvature x := by
    unfold curvature
    exact_mod_cast shape (x := fun j => (x j:ℝ)) (fun j => by exact_mod_cast pos j)
      esc ratio _ _ _ (by exact_mod_cast nz 0) r i
  refine ⟨2*(x 1-x 0)-curvature x,2*x 0,?_⟩
  intro i
  induction i using Nat.twoStepInduction with
  | zero => simp
  | one => simp; ring
  | more i ih jh =>
    push_cast at *
    linear_combination 2*diff i + 2*jh - ih

theorem changes (pos : ∀ i, 0 < x i)
    (esc : Tendsto (fun i => (x i:ℝ)) atTop atTop)
    (ratio : Tendsto (fun i => (x (i+1):ℝ)/x i) atTop (𝓝 1))
    (nz : ∀ i, M x (i+1) ≠ 0)
    (b : ℕ → ℕ) (step : ∀ i, (b i:ℤ)^2*x i+x (i+2) = ((b i:ℤ)+b (i+1))*x (i+1))
    (l : ℕ) (dy : curvature x = 2^l) :
    ∃ i, d x (i+1) ≠ d x i := by
  by_contra! same
  obtain ⟨B,C,h⟩ := quadraticTail pos esc ratio nz same
  rw [dy] at h
  obtain ⟨L,ban⟩ := finite l B C
  apply ban b 0
  intro i _ _
  unfold P
  rw [← h,← h,← h]
  linear_combination 2*step i

#print axioms shape
#print axioms quadraticTail
#print axioms changes
end EventLimit263
