import DiameterNetwork

namespace Erdos99Local.Signed
open Finset Network
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (a b : E → V) (w : E → ℝ)

def directed (i j : V) := ∑ e, if a e = i then (if b e = j then w e else 0) else 0

def matrix (i j : V) := directed a b w i j + directed a b w j i

theorem directed_sum (g : V → V → ℝ) :
    ∑ i, ∑ j, directed a b w i j * g i j = ∑ e, w e * g (a e) (b e) := by
  simp only [directed,sum_mul]
  simp_rw [show ∀ i, ∑ j, ∑ e, (if a e = i then (if b e = j then w e else 0) else 0) * g i j =
      ∑ e, ∑ j, (if a e = i then (if b e = j then w e else 0) else 0) * g i j from
      fun _ => sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_eq_single_of_mem (a e) (mem_univ _)]
  · simp
  intro i _ ne
  simp [Ne.symm ne]

theorem matrix_form (f g : V → ℝ) :
    form (matrix a b w) f g = ∑ e, w e * ((f (a e) - f (b e)) * (g (a e) - g (b e))) := by
  let h := fun i j => (f i-f j)*(g i-g j)
  have rev : ∑ i, ∑ j, directed a b w j i * h i j = ∑ e, w e * h (a e) (b e) := by
    rw [sum_comm,← directed_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold h; ring
  have sm (i j) : matrix a b w i j = matrix a b w j i := add_comm _ _
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [green _ sm]
  change _ = 2 * ∑ e, w e * h (a e) (b e)
  simp only [mul_assoc]
  change ∑ i, ∑ j, (directed a b w i j + directed a b w j i) * h i j = _
  simp only [add_mul,sum_add_distrib]
  rw [rev,directed_sum,two_mul]

omit [Fintype V] in
theorem matrix_pos (pos : ∀ e, 0 ≤ w e) (i j) : 0 ≤ matrix a b w i j := by
  have nn (u v) : 0 ≤ directed a b w u v := by
    apply sum_nonneg
    intro e _
    split_ifs <;> first | exact pos _ | exact le_rfl
  exact add_nonneg (nn i j) (nn j i)

omit [Fintype V] in
theorem support (p : V → ℂ) (d : ℝ)
    (len : ∀ e, w e ≠ 0 → dist (p (a e)) (p (b e)) = d) (i j)
    (h : 0 < matrix a b w i j) : dist (p i) (p j) = d := by
  have vanish (x y) (ne : dist (p x) (p y) ≠ d) : directed a b w x y = 0 := by
    apply sum_eq_zero
    intro e _
    split_ifs with h k
    · exact by_contra fun nz => ne (by rw [← h,← k]; exact len e nz)
    · rfl
    · rfl
  by_contra ne
  rw [matrix,vanish i j ne,vanish j i (by rw [dist_comm]; exact ne)] at h
  linarith

def signed (s : E → ℝ) (f g : V → ℝ) :=
  ∑ e, w e * (s e * ((f (a e)-f (b e))*(g (a e)-g (b e))))

theorem scalar (p : V → ℂ) (D : ℝ) (big : 2 ≤ D)
    (sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (upper : ∀ i j, dist (p i) (p j) ≤ D)
    (matchD : ∀ i j k, dist (p i) (p j) = D → dist (p i) (p k) = D → j = k)
    (active : ∀ e, dist (p (a e)) (p (b e)) = 1 ∨ dist (p (a e)) (p (b e)) = D)
    (pos : ∀ e, 0 ≤ w e)
    (s : E → ℝ) (hs : ∀ e, s e = if dist (p (a e)) (p (b e)) = 1 then 1 else -1)
    (eq : ∀ c : ℂ → ℝ, (c = Complex.re ∨ c = Complex.im) →
       ∀ g, signed a b w s g (c ∘ p) = 0) (f : V → ℝ) :
    0 ≤ signed a b w s f f := by
  let W := fun d e => if dist (p (a e)) (p (b e)) = d then w e else 0
  let M := fun d => matrix a b (W d)
  have len (d) (i j) : 0 < M d i j → dist (p i) (p j) = d := by
    apply support
    intro e ne
    by_contra h
    exact ne (if_neg h)
  have sm (d) (i j) : M d i j = M d j i := add_comm _ _
  have nn (d) : ∀ i j, 0 ≤ M d i j :=
    matrix_pos a b _ (fun e => by unfold W; split <;> simp [pos])
  have splitForm (u v) : signed a b w s u v = form (M 1) u v - form (M D) u v := by
    unfold M signed
    rw [matrix_form,matrix_form,← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    rw [hs]
    unfold W
    rcases active e with h|h
    · simp [h,show (1:ℝ) ≠ D by linarith]
    · simp [h,show D ≠ 1 by linarith]
  rw [splitForm]
  apply sub_nonneg.mpr
  apply Diameter.bound _ _ p sep (len 1) (sm 1) (nn 1) (sm D) (nn D)
    D (by linarith) upper (len D) (fun i j k h g => matchD i j k (len D i j h) (len D i k g))
  intro c hc g
  exact sub_eq_zero.mp ((splitForm g _).symm.trans (eq c hc g))

open scoped RealInnerProductSpace
theorem inner_complex (x y : ℂ) : ⟪x,y⟫ = x.re*y.re + x.im*y.im := by
  have h := norm_add_sq_real x y
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,Complex.add_re,Complex.add_im] at h
  nlinarith
end
end Erdos99Local.Signed
