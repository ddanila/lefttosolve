import FiniteTarget

/-! Local order two on a whole tail forces bounded jumps at ratio one. -/
namespace HankelRank263
open Filter Topology

def minor (x : ℕ → ℝ) (i : ℕ) := x i*x (i+2)-x (i+1)^2

def det (x : ℕ → ℝ) (i : ℕ) :=
  x i*(x (i+2)*x (i+4)-x (i+3)^2) -
  x (i+1)*(x (i+1)*x (i+4)-x (i+2)*x (i+3)) +
  x (i+2)*(x (i+1)*x (i+3)-x (i+2)^2)

theorem condense (x : ℕ → ℝ) (i : ℕ) :
    minor x i*minor x (i+2)-minor x (i+1)^2 = x (i+2)*det x i := by
  unfold minor det
  ring

private theorem extend {x y z w t a b : ℝ} (nz : x*z-y^2 ≠ 0)
    (u : z = a*y+b*x) (v : w = a*z+b*y)
    (zero : x*(z*t-w^2)-y*(y*t-z*w)+z*(y*w-z^2) = 0) : t = a*w+b*z := by
  apply mul_left_cancel₀ nz
  linear_combination zero - (y*w-z^2)*u - (y*z-x*w)*v

theorem recurrence {x : ℕ → ℝ} (pos : ∀ i, 0 < x i)
    (flat : ∀ᶠ i in atTop, det x i = 0) :
    ∃ a b : ℝ, ∀ᶠ i in atTop, x (i+2) = a*x (i+1)+b*x i := by
  obtain ⟨N,ok⟩ := eventually_atTop.1 flat
  by_cases some : ∃ m ≥ N, minor x m = 0
  · obtain ⟨m,hm,zero⟩ := some
    have all (i : ℕ) (mi : m ≤ i) : minor x i = 0 := by
      induction i,mi using Nat.le_induction with
      | base => exact zero
      | succ i le ih =>
        have e := condense x i
        rw [ok i (hm.trans le),ih] at e
        nlinarith
    let a := x (m+1)/x m
    have ratio (i : ℕ) (mi : m ≤ i) : x (i+1) = a*x i := by
      induction i,mi using Nat.le_induction with
      | base => exact (div_mul_cancel₀ _ (pos m).ne').symm
      | succ i le ih =>
        have e := all i le
        unfold minor at e
        apply mul_left_cancel₀ (pos i).ne'
        linear_combination e + x (i+1)*ih
    refine ⟨a,0,?_⟩
    filter_upwards [eventually_ge_atTop m] with i hi
    simpa using ratio (i+1) (by omega)
  push Not at some
  let a := (x N*x (N+3)-x (N+1)*x (N+2))/minor x N
  let b := (x (N+2)^2-x (N+1)*x (N+3))/minor x N
  let R (i : ℕ) := x (i+2) = a*x (i+1)+b*x i
  have pair (i : ℕ) (l : N ≤ i) : R i ∧ R (i+1) := by
    induction i,l using Nat.le_induction with
    | base =>
      have nz := some N le_rfl
      constructor <;> unfold R a b <;> field_simp <;> unfold minor <;> ring
    | succ i le ih =>
      exact ⟨ih.2,extend (some i le) ih.1 ih.2 (ok i le)⟩
  exact ⟨a,b,eventually_atTop.2 ⟨N,fun i hi => (pair i hi).1⟩⟩

theorem linear {x : ℕ → ℝ} (pos : ∀ i, 0 < x i)
    (ratio : Tendsto (fun i => x (i+1)/x i) atTop (𝓝 1))
    (escape : Tendsto x atTop atTop) (flat : ∀ᶠ i in atTop, det x i = 0) :
    ∃ d : ℝ, ∀ᶠ i in atTop, x (i+1) = x i + d := by
  obtain ⟨a,b,eq⟩ := recurrence pos flat
  have l := (ratio.comp (tendsto_add_atTop_nat 1)).mul ratio
  have r := (ratio.const_mul a).add_const b
  have same : 1*1 = a*1+b := by
    apply tendsto_nhds_unique l
    refine r.congr' ?_
    filter_upwards [eq] with i hi
    simp only [Function.comp_apply]
    rw [hi]
    have := (pos i).ne'
    have := (pos (i+1)).ne'
    field_simp
  obtain ⟨N,ok⟩ := eventually_atTop.1 eq
  let d := x (N+1)+b*x N
  have fixed (i : ℕ) (le : N ≤ i) : x (i+1)+b*x i = d := by
    induction i,le using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      linear_combination ok i hi + ih - x (i+1)*same
  have t : Tendsto (fun i => x (i+1)/x i+b) atTop (𝓝 0) := by
    refine (tendsto_const_nhds.div_atTop escape (a := d)).congr' ?_
    filter_upwards [eventually_ge_atTop N] with i hi
    rw [← fixed i hi,add_div,mul_div_cancel_right₀ _ (pos i).ne']
  have s := tendsto_nhds_unique (ratio.add_const b) t
  refine ⟨d,?_⟩
  filter_upwards [eventually_ge_atTop N] with i hi
  linear_combination fixed i hi - x i*s

theorem frequent {x : ℕ → ℝ} (pos : ∀ i, 0 < x i)
    (ratio : Tendsto (fun i => x (i+1)/x i) atTop (𝓝 1))
    (escape : Tendsto x atTop atTop)
    (jump : ∀ d : ℝ, ∃ᶠ i in atTop, x i + d < x (i+1)) :
    ∃ᶠ i in atTop, det x i ≠ 0 := by
  intro no
  simp only [not_not] at no
  obtain ⟨d,h⟩ := linear pos ratio escape no
  exact (jump d) (h.mono fun _ eq => eq.not_gt)

#print axioms condense
#print axioms recurrence
#print axioms linear
#print axioms frequent
end HankelRank263
