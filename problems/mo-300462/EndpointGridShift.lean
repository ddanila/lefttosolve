import EndpointContraction
import BimoduleTotalDifferential

namespace MO300462

theorem right_grid_shift_iff (p q : ResolutionGrid) :
    (0 < q.1.val ∧ p = gridRightPrevious q) ↔
      (p.1.val < 4 ∧ gridRightNext p = q) :=
  (show ∀ p q : ResolutionGrid, (0 < q.1.val ∧ p = gridRightPrevious q) ↔
    (p.1.val < 4 ∧ gridRightNext p = q) by decide) p q

theorem left_grid_shift_iff (p q : ResolutionGrid) :
    (0 < q.2.val ∧ p = gridLeftPrevious q) ↔
      (p.2.val < 4 ∧ gridLeftNext p = q) :=
  (show ∀ p q : ResolutionGrid, (0 < q.2.val ∧ p = gridLeftPrevious q) ↔
    (p.2.val < 4 ∧ gridLeftNext p = q) by decide) p q

theorem previousIndex_eq_sub_one (p : ResolutionIndex) (h : 0 < p.val) :
    previousIndex p h = p - 1 := by
  apply Fin.ext
  exact (Fin.val_sub_one_of_ne_zero (show p ≠ 0 from fun e => by rw [e] at h; omega)).symm

theorem rightTarget_val (n : ℕ) (p : Bidegree (n + 1)) (h : 0 < p.val.1.val) :
    (rightTarget n p h).val = gridRightPrevious p.val := by
  change (previousIndex p.val.1 h, p.val.2) = (p.val.1 - 1, p.val.2)
  rw [previousIndex_eq_sub_one]

theorem leftTarget_val (n : ℕ) (p : Bidegree (n + 1)) (h : 0 < p.val.2.val) :
    (leftTarget n p h).val = gridLeftPrevious p.val := by
  change (p.val.1, previousIndex p.val.2 h) = (p.val.1, p.val.2 - 1)
  rw [previousIndex_eq_sub_one]

theorem rightNext_degree (p : ResolutionGrid) (h : p.1.val < 4) :
    (gridRightNext p).1.val + (gridRightNext p).2.val = p.1.val + p.2.val + 1 := by
  change (p.1 + 1).val + p.2.val = p.1.val + p.2.val + 1
  rw [Fin.val_add_eq_of_add_lt (by change p.1.val + 1 < 5; omega)]
  change p.1.val + 1 + p.2.val = _
  omega

theorem leftNext_degree (p : ResolutionGrid) (h : p.2.val < 4) :
    (gridLeftNext p).1.val + (gridLeftNext p).2.val = p.1.val + p.2.val + 1 := by
  change p.1.val + (p.2 + 1).val = p.1.val + p.2.val + 1
  rw [Fin.val_add_eq_of_add_lt (by change p.2.val + 1 < 5; omega)]
  change p.1.val + (p.2.val + 1) = _
  omega

end MO300462
