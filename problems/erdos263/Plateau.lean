import CurveInput
import DyadicCover

/-! A moving quadratic invariant. Intervals count second differences. -/
namespace Plateau263
open Seed263

def D (X : ℕ → ℕ) (i : ℕ) := (X (i+1):ℤ)-X i
def E (X : ℕ → ℕ) (i : ℕ) := D X (i+1)-D X i
def J (X : ℕ → ℕ) (i : ℕ) := D X i^2-E X i*D X i-2*E X i*X i

theorem change (X : ℕ → ℕ) (i : ℕ) :
    J X (i+1) - J X i = -(E X (i+1)-E X i)*((X (i+1):ℤ)+X (i+2)) := by
  unfold J E D
  ring

theorem decrease (X : ℕ → ℕ) (i : ℕ) (h : E X i ≤ E X (i+1)) :
    J X (i+1) ≤ J X i := by
  apply sub_nonpos.mp
  rw [change]
  exact mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)

theorem run {X : ℕ → ℕ} {m L : ℕ} (h : ∀ j < L, E X (m+j) = E X m)
    (j : ℕ) (l : j < L) :
    J X (m+j) = J X m ∧ D X (m+j) = D X m + (j:ℤ)*E X m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc]
    obtain ⟨a,b⟩ := ih (by omega)
    have c := change X (m+j)
    rw [h j (by omega),show E X (m+j+1) = E X m from h (j+1) l] at c
    have d := h j (by omega)
    change D X (m+j+1) - D X (m+j) = E X m at d
    push_cast
    constructor <;> linarith

variable {b X : ℕ → ℕ} {n m : ℕ} (s : path b X n)
include s

theorem primeBound {p : ℕ} [Fact p.Prime] (lo : n ≤ m)
    (unit : (2:ZMod p)*E X m ≠ 0) (root : (J X m:ZMod p) = 0)
    (flat : ∀ j < p, E X (m+j) = E X m) : False := by
  have u := right_ne_zero_of_mul unit
  let k := (-(D X m:ZMod p)/E X m).val
  have l : k < p := ZMod.val_lt _
  obtain ⟨a,c⟩ := run flat k l
  have d : (D X (m+k):ZMod p) = 0 := by
    rw [c]
    push_cast
    unfold k
    rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ u,add_neg_cancel]
  let i := m+k
  have z : (J X i:ZMod p) = 0 := by rw [show J X i = J X m from a,root]
  unfold J at z
  push_cast at z
  rw [show (D X i:ZMod p) = 0 from d,show E X i = E X m from flat k l] at z
  have x : (X i:ZMod p) = 0 := by
    apply (mul_eq_zero.mp (show (2:ZMod p)*E X m*X i = 0 by simpa using z)).resolve_left unit
  have v : (D X i:ZMod p) = 0 := d
  unfold D at v
  push_cast at v
  have y : (X (i+1):ZMod p) = 0 := by simpa [x] using v
  have q := ((s (i+1)).1.2 i (by unfold i; omega) (by omega)).2.2.2.2.2
  have w := congrArg (Nat.cast : ℕ → ZMod p) q
  push_cast at w
  have t : (X (i+2):ZMod p) = 0 := by simpa [x,y] using w.symm
  apply u
  rw [← show E X i = E X m from flat k l]
  unfold E D
  push_cast
  simp [x,y,t]

theorem even (lo : n ≤ m) (flat : ∀ j < 4, E X (m+j) = E X m) :
    2 ∣ E X m := by
  have edge (i : ℕ) (h : n ≤ i) :
      2 ∣ X i → 2 ∣ X (i+1) → 2 ∣ X (i+2) := by
    intro x y
    have q := ((s (i+1)).1.2 i h (by omega)).2.2.2.2.2
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right x _)).mp
      (q ▸ dvd_mul_of_dvd_right y _)
  have a := flat 1 (by decide)
  have c := flat 2 (by decide)
  have d := flat 3 (by decide)
  have p := edge m lo
  have q := edge (m+1) (by omega)
  have r := edge (m+2) (by omega)
  have t := edge (m+3) (by omega)
  unfold E D at *
  norm_num [Nat.add_assoc] at a c d p q r t ⊢
  omega

#print axioms change
#print axioms decrease
#print axioms run
#print axioms primeBound
#print axioms even
end Plateau263
