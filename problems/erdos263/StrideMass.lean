import MovingRigidity

/-! Positive and negative weighted mass forced by one nonzero central difference. -/
namespace StrideMass263
open Finset AdaptiveWeighted263 OriginScale263 MovingRigidity263

def plus (h : ℕ → ℤ) (n i : ℕ) := boxes (fun j => max (h j) 0) 8 (2*n) i
def minus (h : ℕ → ℤ) (n i : ℕ) := boxes (fun j => max (-h j) 0) 8 (2*n) i

theorem balance (h : ℕ → ℤ) (n i : ℕ) :
    plus h n i - minus h n i = boxes h 8 (2*n) i := by
  unfold plus minus
  generalize 2*n = k
  induction k generalizing i with
  | zero => simp only [boxes]; omega
  | succ k ih =>
    simp only [boxes,window,← sum_sub_distrib]
    exact sum_congr rfl fun j _ => ih _

theorem mass (g : ℕ → ℤ) (n i : ℕ) {M : ℤ}
    (small : ∀ j, i ≤ j → j ≤ i+16*n → |g j| ≤ M) :
    let h := diff g 1 (2*n)
    let p := plus h n i
    let q := minus h n i
    |p-q| ≤ 4^n*M ∧
    8^n*|h (i+7*n)| ≤ min p q + 4^n*M := by
  intro h p q
  have b : |p-q| ≤ 4^n*M := by
    unfold p q h
    rw [balance,← scales]
    have t := upper g (2*n) i (M := M) (fun j u v => small j u (by omega))
    rw [pow_mul] at t
    exact t
  have a : 8^n*max (h (i+7*n)) 0 ≤ p := center _ _ _ (by intros; exact le_max_right _ _)
  have c : 8^n*max (-h (i+7*n)) 0 ≤ q := center _ _ _ (by intros; exact le_max_right _ _)
  refine ⟨b,?_⟩
  have e := abs_le.mp b
  have d := (abs_nonneg _).trans b
  rcases le_total 0 (h (i+7*n)) with l|l
  · rw [abs_of_nonneg l]
    rw [max_eq_left l] at a
    omega
  · rw [abs_of_nonpos l]
    rw [max_eq_left (by omega : 0 ≤ -h (i+7*n))] at c
    omega

#print axioms balance
#print axioms mass
end StrideMass263
