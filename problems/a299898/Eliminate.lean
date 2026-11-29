import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Fin

namespace A299898

/-- The row represents `constant + ∑ i, coefficient i * x i ≥ 0`. -/
structure Row where
  constant : ℤ
  coefficient : Fin 3 → ℤ

def Row.value (r : Row) (x : Fin 3 → ℤ) : ℤ :=
  r.constant + ∑ i, r.coefficient i * x i

def Row.combine (p q : Row) (a b : ℤ) : Row :=
  ⟨a*p.constant + b*q.constant, fun i => a*p.coefficient i + b*q.coefficient i⟩

theorem Row.value_combine (p q : Row) (a b : ℤ) (x : Fin 3 → ℤ) :
    (p.combine q a b).value x = a * p.value x + b * q.value x := by
  simp only [value, combine, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  ring

/-- Keep rows independent of coordinate i and cancel i between opposite rows. -/
def eliminate (i : Fin 3) (rows : List Row) : List Row :=
  rows.filter (fun r => r.coefficient i == 0) ++
    (rows.filter (fun r => 0 < r.coefficient i)).flatMap fun p =>
      (rows.filter (fun r => r.coefficient i < 0)).map fun q =>
        p.combine q (-q.coefficient i) (p.coefficient i)

theorem eliminate_sound (i : Fin 3) (rows : List Row) (x : Fin 3 → ℤ)
    (feasible : ∀ r ∈ rows, 0 ≤ r.value x) :
    ∀ r ∈ eliminate i rows, 0 ≤ r.value x := by
  intro r hr
  simp only [eliminate, List.mem_append, List.mem_filter, List.mem_flatMap,
    List.mem_map, decide_eq_true_eq, beq_iff_eq] at hr
  rcases hr with ⟨hr, _⟩ | ⟨p, ⟨hp, pos⟩, q, ⟨hq, neg⟩, rfl⟩
  · exact feasible r hr
  · rw [Row.value_combine]
    exact add_nonneg (mul_nonneg (by omega) (feasible p hp))
      (mul_nonneg pos.le (feasible q hq))

def Row.contradictory (r : Row) : Bool :=
  decide (r.constant < 0) && (List.finRange 3).all fun i => r.coefficient i == 0

def refutes (rows : List Row) : Bool :=
  (eliminate 2 (eliminate 1 (eliminate 0 rows))).any Row.contradictory

theorem refutes_sound (rows : List Row) (checked : refutes rows = true)
    (x : Fin 3 → ℤ) : ¬ ∀ r ∈ rows, 0 ≤ r.value x := by
  intro feasible
  have valid := eliminate_sound 2 _ x (eliminate_sound 1 _ x (eliminate_sound 0 _ x feasible))
  obtain ⟨r, hr, bad⟩ := List.any_eq_true.mp checked
  simp [Row.contradictory, List.all_eq_true] at bad
  have hz : ∀ i, r.coefficient i = 0 := by
    intro i
    exact bad.2 i
  have neg : r.constant < 0 := bad.1
  have nonneg := valid r hr
  simp [Row.value, hz] at nonneg
  omega

def coordinate (i : Fin 3) : Row :=
  ⟨0, fun j => if i = j then 1 else 0⟩

@[simp] theorem coordinate_value (i : Fin 3) (x : Fin 3 → ℤ) :
    (coordinate i).value x = x i := by
  simp [coordinate, Row.value, ite_mul]

def Row.subFrom (r : Row) (c : ℤ) : Row :=
  ⟨c-r.constant, fun i => -r.coefficient i⟩

@[simp] theorem Row.value_subFrom (r : Row) (c : ℤ) (x : Fin 3 → ℤ) :
    (r.subFrom c).value x = c - r.value x := by
  simp only [subFrom, value, neg_mul, Finset.sum_neg_distrib]
  ring

def boundedViolationRows (upper lower : Fin 3 → Row) (i : Fin 3) (shared : Option (Fin 3)) : List Row :=
  (List.finRange 3).map coordinate ++ (List.finRange 3).map upper ++
    [⟨-4, (coordinate i).coefficient⟩] ++
    (shared.map fun j => (lower j).subFrom 1).toList

def violationRows (target : Fin 3 → Row) := boundedViolationRows target target

theorem bounded_large_coordinate_shared
    (target upperRows lowerRows : Fin 3 → Row) (i : Fin 3) (shared : Option (Fin 3))
    (certificate : refutes (boundedViolationRows upperRows lowerRows i shared) = true)
    (x : Fin 3 → ℤ) (sourceNonneg : ∀ k, 0 ≤ x k)
    (targetNonneg : ∀ k, 0 ≤ (target k).value x)
    (hi : ∀ k, (target k).value x ≤ (upperRows k).value x)
    (lo : ∀ k, (lowerRows k).value x ≤ (target k).value x)
    (large : 4 ≤ x i) :
    ∃ j, shared = some j ∧ 2 ≤ (target j).value x := by
  by_contra failed
  apply refutes_sound _ certificate x
  have upper : ∀ j, shared = some j → (target j).value x ≤ 1 := by
    intro j eq
    by_contra bad
    exact failed ⟨j, eq, by omega⟩
  intro r hr
  simp only [boundedViolationRows, List.mem_append, List.mem_map, List.mem_finRange,
    true_and, List.mem_singleton] at hr
  rcases hr with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | rfl) | last
  · simpa using sourceNonneg j
  · exact (targetNonneg j).trans (hi j)
  · have eq := coordinate_value i x
    simp only [coordinate, Row.value, zero_add] at eq
    change 0 ≤ -4 + ∑ j, (if i = j then 1 else 0) * x j
    omega
  · cases eq : shared with
    | none => simp [eq] at last
    | some j =>
      simp [eq] at last
      subst r
      simpa using sub_nonneg.mpr ((lo j).trans (upper j eq))

theorem large_coordinate_shared
    (target : Fin 3 → Row) (i : Fin 3) (shared : Option (Fin 3))
    (certificate : refutes (violationRows target i shared) = true)
    (x : Fin 3 → ℤ) (sourceNonneg : ∀ k, 0 ≤ x k)
    (targetNonneg : ∀ k, 0 ≤ (target k).value x) (large : 4 ≤ x i) :
    ∃ j, shared = some j ∧ 2 ≤ (target j).value x :=
  bounded_large_coordinate_shared target target target i shared certificate x
    sourceNonneg targetNonneg (fun _ => le_rfl) (fun _ => le_rfl) large

#print axioms large_coordinate_shared
#print axioms refutes_sound

end A299898
