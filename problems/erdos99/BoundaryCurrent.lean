import Mathlib

namespace Erdos99Local

open Finset Relation

variable {V : Type*} [Fintype V]

/-- Paths that stay in a specified side of a cut. -/
def InsidePath (w : V → V → ℝ) (U : Set V) (x y : V) : Prop :=
  x ∈ U ∧ ReflTransGen (fun a b => 0 < w a b ∧ b ∈ U) x y

omit [Fintype V] in
theorem InsidePath.last {w : V → V → ℝ} {U : Set V} {x y : V}
    (p : InsidePath w U x y) : y ∈ U := by
  obtain ⟨hx, path⟩ := p
  cases path with
  | refl => exact hx
  | tail _ h => exact h.2

/-- At every level below its value, a vertex can reach the source
without dropping to the level. This allows flat regions of the potential. -/
theorem high_path (w : V → V → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (conn : ∀ i j, ReflTransGen (fun a b => 0 < w a b) i j)
    (h : V → ℝ) (s : V)
    (sub : ∀ i, i ≠ s → ∑ j, w i j * (h i - h j) ≤ 0)
    (t : ℝ) (x : V) (hx : t < h x) :
    InsidePath w {i | t < h i} x s := by
  classical
  let U := {i | t < h i}
  let A := univ.filter (InsidePath w U x)
  have mem (i : V) : i ∈ A ↔ InsidePath w U x i := by simp [A]
  have base : x ∈ A := (mem x).mpr ⟨hx, .refl⟩
  obtain ⟨a, ha, maxa⟩ := exists_max_image A h ⟨x, base⟩
  have above : t < h a := hx.trans_le (maxa x base)
  by_contra bad
  have forward (i j : V) (hi : i ∈ A) (eq : h i = h a) (edge : 0 < w i j) :
      j ∈ A ∧ h j = h a := by
    have ne : i ≠ s := fun e => bad ((mem s).mp (e ▸ hi))
    have step (k : V) (hk : 0 < w i k) (gt : t < h k) : k ∈ A :=
      (mem k).mpr ⟨hx, ((mem i).mp hi).2.tail ⟨hk, gt⟩⟩
    have ub (k : V) (hk : 0 < w i k) : h k ≤ h a := by
      by_cases gt : t < h k
      · exact maxa k (step k hk gt)
      · linarith
    have lb : h a ≤ h j := by
      by_contra! less
      have pos : 0 < ∑ k, w i k * (h i - h k) := by
        apply sum_pos'
        · intro k _
          rcases (hw i k).eq_or_lt with he | hp
          · rw [← he, zero_mul]
          · exact mul_nonneg hp.le (sub_nonneg.mpr (eq.symm ▸ ub k hp))
        · exact ⟨j, mem_univ _, mul_pos edge (sub_pos.mpr (by linarith))⟩
      exact pos.not_ge (sub i ne)
    exact ⟨step j edge (above.trans_le lb), le_antisymm (ub j edge) lb⟩
  have reach (i : V) (p : ReflTransGen (fun a b => 0 < w a b) a i) :
      i ∈ A ∧ h i = h a := by
    induction p with
    | refl => exact ⟨ha,rfl⟩
    | tail _ he ih => exact forward _ _ ih.1 ih.2 he
  exact bad ((mem s).mp (reach s (conn a s)).1)

/-- The topological hypothesis says paths joining alternating pairs of
terminals meet. It also covers pairs that share an endpoint. -/
theorem boundary_current_sign (w : V → V → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (conn : ∀ i j, ReflTransGen (fun a b => 0 < w a b) i j)
    (h : V → ℝ) (s d x y : V)
    (source : ∀ i, i ≠ s → ∑ j, w i j * (h i - h j) ≤ 0)
    (sink : ∀ i, i ≠ d → 0 ≤ ∑ j, w i j * (h i - h j))
    (crossing : ∀ U W, InsidePath w U x s → InsidePath w W y d → ¬ Disjoint U W) :
    h x - h y ≤ 0 := by
  by_contra! bad
  let t := (h x + h y) / 2
  have pos := high_path w hw conn h s source t x (by dsimp [t]; linarith)
  have neg := high_path w hw conn (fun i => -h i) d (by
    intro i hi
    simp_rw [neg_sub_neg, ← neg_sub (h i), mul_neg, sum_neg_distrib]
    exact neg_nonpos.mpr (sink i hi)) (-t) y (by dsimp [t]; linarith)
  apply crossing _ _ pos neg
  exact Set.disjoint_left.mpr fun i hi hj =>
    (show t < h i from hi).asymm (neg_lt_neg_iff.mp hj)

/-- If the transfer energy for matched currents is bounded by the
diagonal resistance energy, the signed stress is positive semidefinite.
The test potential h solves the network equation for the current
w i * (f (a i) - f (b i)). The mixed term is its weak formulation. -/
theorem matched_energy {I : Type*} [Fintype I] (c : V → V → ℝ)
    (hc : ∀ i j, 0 ≤ c i j) (a b : I → V) (w : I → ℝ)
    (f h : V → ℝ)
    (weak : (∑ i, ∑ j, c i j * (f i - f j) * (h i - h j)) =
      ∑ i, w i * (f (a i) - f (b i)) ^ 2)
    (transfer : (∑ i, ∑ j, c i j * (h i - h j) ^ 2) ≤
      ∑ i, w i * (f (a i) - f (b i)) ^ 2) :
    (∑ i, w i * (f (a i) - f (b i)) ^ 2) ≤
      ∑ i, ∑ j, c i j * (f i - f j) ^ 2 := by
  have sq : 0 ≤ ∑ i, ∑ j, (c i j * (f i - f j) ^ 2 +
      c i j * (h i - h j) ^ 2 - 2 * (c i j * (f i - f j) * (h i - h j))) := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    nlinarith [mul_nonneg (hc i j) (sq_nonneg ((f i - f j) - (h i - h j)))]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at sq
  linarith

/-- Symmetrization preserves the boundary energy for an odd potential
on the boundary. The half-turn J is expressed by a permutation. -/
theorem odd_transfer (K : V → V → ℝ) (J : Equiv.Perm V)
    (z : V → ℝ) (odd : ∀ i, z (J i) = -z i) :
    (∑ i, ∑ j, z i * ((K i j + K (J i) (J j)) / 2) * z j) =
      ∑ i, ∑ j, z i * K i j * z j := by
  have reindex : (∑ i, ∑ j, z i * K (J i) (J j) * z j) =
      ∑ i, ∑ j, z i * K i j * z j := by
    calc
      _ = ∑ i, ∑ j, z (J i) * K (J i) (J j) * z (J j) := by
        simp_rw [odd]
        simp
      _ = ∑ i, ∑ j, z i * K i j * z j := by
        calc
          _ = ∑ i, ∑ j, z (J i) * K (J i) j * z j := by
            exact sum_congr rfl fun i _ => Equiv.sum_comp J (fun j => z (J i) * K (J i) j * z j)
          _ = _ := Equiv.sum_comp J (fun i => ∑ j, z i * K i j * z j)
  calc
    _ = ∑ i, ∑ j, (z i * K i j * z j + z i * K (J i) (J j) * z j) / 2 := by
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ = _ := by
      simp only [← sum_div, sum_add_distrib, reindex]
      ring

#print axioms boundary_current_sign
#print axioms matched_energy
#print axioms odd_transfer
end Erdos99Local
