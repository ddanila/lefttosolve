import Interior
open MeasureTheory Set Real Filter
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace Mixed
open Tilt Plane ExactMidpoint OMA.S_mo_449366_c2

/-!
Both named coordinates work on an entire interval in the counterexample.
In particular, the strict mixed-exponent instances alone refute the
original formal disjunction.
-/

variable {m : ℕ} {x : ℝ}

/-- The reciprocal is 1-Lipschitz on the range of exponents. -/
theorem inverse {q p : ℝ} (hq : 1 ≤ q) (hp : 1 ≤ p) :
    |1/q - 1/p| ≤ |q-p| := by
  have ha : 0 < q := by linarith
  have hb : 0 < p := by linarith
  rw [show 1/q-1/p = (p-q)/(q*p) by field_simp, abs_div, abs_of_pos (mul_pos ha hb),
    abs_sub_comm p q]
  exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hq hp)

/-- The input works on an open set of genuine mixed exponents, for both
the raw and reciprocal coordinates. The exponent at the middle derivative
is larger than the other two. -/
theorem open_range (hx : 1 ≤ x) (hm : 1 < m) :
    ∃ (f : E → ℝ) (δ : ℝ), ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ 0 < δ ∧
      ∀ q p r, x < q → x < r → q < p → r < p → p < x+δ →
      ∀ j, 0 < j → j < m → Strong f j m q p r ∧
        ¬ Fits f j m q p r id ∧ ¬ Fits f j m q p r (fun t => 1/t) := by
  obtain ⟨f,δ,hf,hs,hd,h⟩ := neighborhood hx hm
  refine ⟨f,δ,hf,hs,hd,?_⟩
  intro q p r hq hr hqp hrp hp j hj hjm
  have Q1 : 1 ≤ q := hx.trans hq.le
  have P1 : 1 ≤ p := Q1.trans hqp.le
  have R1 : 1 ≤ r := hx.trans hr.le
  have U : |q-p| < δ := by rw [abs_sub_lt_iff]; constructor <;> linarith
  have V : |p-r| < δ := by rw [abs_sub_lt_iff]; constructor <;> linarith
  have H (u v : ℝ) (hu : |u| < δ) (hv : |v| < δ) :=
    h q p r u v (by rw [abs_sub_lt_iff]; constructor <;> linarith)
      (by rw [abs_sub_lt_iff]; constructor <;> linarith)
      (by rw [abs_sub_lt_iff]; constructor <;> linarith) hu hv j hj hjm
  have hg := H _ _ ((inverse Q1 P1).trans_lt U) ((inverse P1 R1).trans_lt V)
  exact ⟨mixed hf hs hj hjm (by linarith) (by linarith) hqp hrp hg,
    reject id (H _ _ U V), reject (fun t => 1/t) hg⟩

/-- Apply the exact quantified site statement to the mixed-exponent
counterexamples, with any strictly ordered triple supplied by interior. -/
theorem no_profile (a : ℝ → ℝ) : ¬ JensenProfile a := by
  classical
  intro ha
  obtain ⟨f,hf,_,H⟩ := interior (le_refl (1:ℝ)) (by decide : 1 < 2)
  obtain ⟨q,p,r,hq,hqr,hrp,_,hh⟩ := H {a} 1 (by norm_num)
  obtain ⟨⟨q0,p1,r2,z0,z1,z2,θ,⟨hθ,h1,he⟩,_⟩,hn⟩ := hh 1 (by decide) (by decide)
  have he' := ha E volume f 1 2 q p r θ
  dsimp only at he'
  rw [dim] at he'
  simp only [Nat.cast_ofNat] at he'
  exact hn a (Finset.mem_singleton_self _) (he' (by norm_num) hf (by decide)
    (by decide) hq.le (by linarith) (by linarith) hθ.le h1 he q0 p1 r2 z0 z1 z2)

/-- The original choice of two coordinate systems. -/
theorem neither : ¬ (JensenProfile id ∨ JensenProfile (fun t => 1/t)) :=
  not_or.mpr ⟨no_profile _,no_profile _⟩

end Mixed
