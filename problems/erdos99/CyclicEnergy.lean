import PolygonEnergy

namespace Erdos99Local.Cyclic
open Finset Erdos99Local.Polygon
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (N J : Equiv.Perm I) (w : I → ℝ) (K : I → I → ℝ)

/-- Twice the signed boundary matrix. N steps forward by one edge
and J exchanges diametrically paired terminals. -/
def resistance (i j : I) : ℝ :=
  ((if i = j then 1 else 0) - (if N.symm i = j then 1 else 0)) / w i +
  ((if i = j then 1 else 0) - (if N i = j then 1 else 0)) / w (N i)

def stress (i j : I) := resistance N w i j - (K i j + K (J i) (J j))

omit [Fintype I] in
theorem resistance_symm (i j : I) : resistance N w i j = resistance N w j i := by
  by_cases e : i = j
  · rw [e]
  have rev : N.symm i = j ↔ N j = i := by rw [N.symm_apply_eq,eq_comm]
  have fwd : N.symm j = i ↔ N i = j := by rw [N.symm_apply_eq,eq_comm]
  simp only [resistance,if_neg e, if_neg (Ne.symm e), rev, fwd]
  by_cases h : N j = i <;> by_cases k : N i = j <;> simp [h,k]
  ring

theorem action (z : I → ℝ) (i : I) :
    load (resistance N w) z i =
    (z i - z (N.symm i)) / w i - (z (N i) - z i) / w (N i) := by
  simp [load,resistance,add_mul,div_mul_eq_mul_div,sub_mul,sum_add_distrib,
    ← sum_div,sum_sub_distrib]
  ring

theorem signed_action (z : I → ℝ) (odd : ∀ i, z (J i) = -z i) (i : I) :
    load (stress N J w K) z i =
      load (resistance N w) z i - (load K z i - load K z (J i)) := by
  have shift : ∑ j, K (J i) (J j) * z j = -load K z (J i) := by
    unfold load
    rw [← Equiv.sum_comp J (fun j => K (J i) j * z j)]
    simp_rw [odd,mul_neg,sum_neg_distrib,neg_neg]
  simp only [load,stress,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
  rw [shift,sub_eq_add_neg (∑ j, K i j * z j)]
  rfl

theorem null_coordinate (z p : I → ℝ) (odd : ∀ i, z (J i) = -z i)
    (commute : ∀ i, J (N i) = N (J i))
    (inc : ∀ i, z i - z (N.symm i) = w i * (p i - p (J i)))
    (pos : ∀ i, 0 < w i) (eq : ∀ i, load K z i = p i - p (N i)) :
    ∀ i, load (stress N J w K) z i = 0 := by
  intro i
  rw [signed_action N J w K z odd,action,eq,eq,inc,
    show z (N i) - z i = w (N i) * (p (N i) - p (J (N i))) by
      simpa using inc (N i),commute,mul_div_cancel_left₀ _ (pos i).ne',
    mul_div_cancel_left₀ _ (pos (N i)).ne']
  ring

theorem null_constant (rows : ∀ i, ∑ j, K i j = 0) : ∀ i, ∑ j, stress N J w K i j = 0 := by
  intro i
  have hz := action N w (fun _ => 1) i
  simp [load] at hz
  simp only [stress,sum_sub_distrib,sum_add_distrib,hz,rows]
  rw [Equiv.sum_comp J (K (J i)),rows]
  ring

theorem resistance_energy (z : I → ℝ) :
    energy (resistance N w) z z = ∑ i, (z i - z (N.symm i))^2 / w i := by
  let f := fun i => (z i - z (N.symm i)) / w i
  have shift : ∑ i, z i * ((z (N i) - z i) / w (N i)) =
      ∑ i, z (N.symm i) * f i := by
    rw [← Equiv.sum_comp N (fun i => z (N.symm i) * f i)]
    simp [f]
  simp only [energy,action,mul_sub,sum_sub_distrib]
  rw [shift,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold f
  ring

theorem bound (z : I → ℝ) (odd : ∀ i, z (J i) = -z i)
    (psd : 0 ≤ energy (stress N J w K) z z) :
    2 * energy K z z ≤ ∑ i, (z i - z (N.symm i))^2 / w i := by
  have shift : ∑ i, z i * load K z (J i) = -energy K z z := by
    unfold energy
    rw [← Equiv.sum_comp J (fun i => z i * load K z i)]
    simp_rw [odd,neg_mul,sum_neg_distrib,neg_neg]
  rw [← resistance_energy]
  simp only [energy,signed_action N J w K z odd,mul_sub,sum_sub_distrib] at psd
  rw [shift] at psd
  unfold energy at *
  linarith

variable [LinearOrder I] [OrderBot I] [OrderTop I]

/-- Pass from equilibrium of the two placement coordinates to a
bound for all odd boundary data. Only cyclic neighbors may contribute
negative off-diagonal entries to the resistance matrix. -/
theorem transfer_bound
    (commute : ∀ i, J (N i) = N (J i))
    (cycle : ∀ a b i j, a < i → i < b → (j < a ∨ b < j) → N i ≠ j ∧ N j ≠ i)
    (pos : ∀ i, 0 < w i)
    (sym : ∀ i j, K i j = K j i)
    (rows : ∀ i, ∑ j, K i j = 0)
    (sign : ∀ i j, i ≠ j → K i j ≤ 0)
    (x y px py : I → ℝ)
    (ox : ∀ i, x (J i) = -x i) (oy : ∀ i, y (J i) = -y i)
    (ix : ∀ i, x i - x (N.symm i) = w i * (px i - px (J i)))
    (iy : ∀ i, y i - y (N.symm i) = w i * (py i - py (J i)))
    (ex : ∀ i, load K x i = px i - px (N i))
    (ey : ∀ i, load K y i = py i - py (N i))
    (strict : ∀ a i b, a < i → i < b → 0 < turn x y a i b)
    (ends : (⊥ : I) < ⊤) (different : x ⊥ ≠ x ⊤ ∨ y ⊥ ≠ y ⊤)
    (z : I → ℝ) (odd : ∀ i, z (J i) = -z i) :
    2 * energy K z z ≤ ∑ i, (z i - z (N.symm i))^2 / w i := by
  have sm (i j) : stress N J w K i j = stress N J w K j i := by
    unfold stress
    rw [resistance_symm N w i j,sym i j,sym (J i) (J j)]
  have cut : Across (stress N J w K) := by
    intro a b i j ai ib outside
    have ne : i ≠ j := by rcases outside with h|h <;> order
    obtain ⟨fwd,back⟩ := cycle a b i j ai ib outside
    have rev : N.symm i ≠ j := fun e => back (N.symm_apply_eq.mp e).symm
    have neg := add_nonpos (sign i j ne) (sign (J i) (J j) (J.injective.ne ne))
    simp [stress,resistance,ne,rev,fwd]
    linarith
  exact bound N J w K z odd (convex_stress _ sm cut x y strict ends different
    (null_constant N J w K rows) (null_coordinate N J w K x px ox commute ix pos ex)
    (null_coordinate N J w K y py oy commute iy pos ey) z)

#print axioms transfer_bound
end
end Erdos99Local.Cyclic
