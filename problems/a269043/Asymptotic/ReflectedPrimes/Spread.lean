module

public import ReflectedPrimes.Spacing

@[expose] public section

open Filter Asymptotics Finset
open Real (log exp sqrt)
open scoped Topology
noncomputable section
namespace Reflected

/-! Each step of the reflected theta sum replaces a single logarithm.
This is the reason for using the theta function at both ends. -/

variable {n L R : ℕ}

def model (n k : ℕ) := theta (n+k) + theta (n-k)

namespace Window

theorem step (h : Window n L R) (k : ℕ) (a : L ≤ k) (b : k < 2*L) :
    1 ≤ 64 * R * (model n (k+1) - model n k) ∧
    R * (model n (k+1) - model n k) ≤ 72 := by
  have hn := h.span
  have hl := h.pos
  have one (i : ℕ) : Ico i (i+1) = {i} := by
    ext j
    simp only [mem_Ico, mem_singleton]
    omega
  have first := theta_inc (a := n+k) (b := n+(k+1)) (by omega) (by omega)
  rw [← Nat.add_assoc, one, sum_singleton] at first
  have last := theta_inc (a := n-(k+1)) (b := n-k) (by omega) (by omega)
  have cut : n-k = n-(k+1)+1 := by omega
  rw [cut, one, sum_singleton, ← cut] at last
  have id : model n (k+1) - model n k = log (p (n+k+1)) - log (p (n-k)) := by
    unfold model
    rw [← Nat.add_assoc]
    linarith
  rw [id]
  exact h.log_gap (by omega) (by omega) (by omega) (by omega)

theorem slope (h : Window n L R) {k l : ℕ} (a : L ≤ k) (b : l ≤ 2*L)
    (kl : k ≤ l) :
    (l:ℝ) - k ≤ 64 * R * (model n l - model n k) ∧
    R * (model n l - model n k) ≤ 72 * ((l:ℝ) - k) := by
  induction l, kl using Nat.le_induction with
  | base => simp
  | succ l hl ih =>
    obtain ⟨hl1,hl2⟩ := h.step l (by omega) (by omega)
    obtain ⟨hl3,hl4⟩ := ih (by omega)
    push_cast
    constructor <;> linarith

theorem approx (h : Window n L R) {k : ℕ} (hk : k ≤ 2*L) :
    |model n k - (reflected n k : ℝ)| * R^2 ≤ 2 * L := by
  have hn := h.span
  have a := h.err (i := n+k) (by omega) (by omega)
  have b := h.err (i := n-k) (by omega) (by omega)
  have eq : model n k - (reflected n k : ℝ) =
      (theta (n+k) - p (n+k)) + (theta (n-k) - p (n-k)) := by
    simp only [model, reflected, p, Nat.cast_add]
    ring
  rw [eq]
  apply le_trans (mul_le_mul_of_nonneg_right (abs_add_le ..) (sq_nonneg _))
  rw [add_mul]
  linarith

theorem spread (h : Window n L R) {k l : ℕ}
    (hk : k ∈ Ico L (2*L)) (hl : l ∈ Ico L (2*L)) :
    (reflected n l : ℝ) * R ≤ reflected n k * (R:ℝ) + 73 * L := by
  obtain ⟨ak,bk⟩ := mem_Ico.mp hk
  obtain ⟨al,bl⟩ := mem_Ico.mp hl
  have hR := h.sizeR
  have rp : 0 < (R:ℝ) := by linarith
  have sk := (h.slope le_rfl bk.le ak).1
  have sl := (h.slope le_rfl bl.le al).2
  have kv : (L:ℝ) ≤ k := by exact_mod_cast ak
  have lv : (l:ℝ) ≤ 2*L := by exact_mod_cast bl.le
  have me : (R:ℝ) * (model n l - model n k) ≤ 72 * L := by linarith
  have ek := h.approx bk.le
  have el := h.approx bl.le
  have kerr := mul_le_mul_of_nonneg_right (le_abs_self (model n k - reflected n k)) (sq_nonneg (R:ℝ))
  have lerr := mul_le_mul_of_nonneg_right (neg_le_abs (model n l - reflected n l)) (sq_nonneg (R:ℝ))
  apply le_of_mul_le_mul_left _ rp
  linarith [mul_le_mul_of_nonneg_right me rp.le, mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg L)]

theorem separation (h : Window n L R) {k l : ℕ} (hk : k ∈ Ico L (2*L))
    (hl : l ∈ Ico L (2*L)) (he : reflected n k = reflected n l) :
    l * R ≤ k * R + 256 * L := by
  obtain ⟨ak,bk⟩ := mem_Ico.mp hk
  obtain ⟨al,bl⟩ := mem_Ico.mp hl
  rcases le_total l k with le|le
  · exact (Nat.mul_le_mul_right _ le).trans (by omega)
  have sk := (h.slope ak bl.le le).1
  have ek := h.approx bk.le
  rw [he] at ek
  have el := h.approx bl.le
  have kerr := mul_le_mul_of_nonneg_right (neg_le_abs (model n k - reflected n l)) (sq_nonneg (R:ℝ))
  have lerr := mul_le_mul_of_nonneg_right (le_abs_self (model n l - reflected n l)) (sq_nonneg (R:ℝ))
  have : (l:ℝ) * R ≤ k * (R:ℝ) + 256 * L := by
    linarith [mul_le_mul_of_nonneg_right sk (Nat.cast_nonneg R)]
  exact_mod_cast this

end Window
end Reflected
